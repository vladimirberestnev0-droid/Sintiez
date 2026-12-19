import json, re
from pathlib import Path
from collections import defaultdict
import numpy as np
import scipy.sparse as sp
from sklearn.ensemble import RandomForestClassifier
from sklearn.model_selection import StratifiedKFold, cross_val_score

GRAPH_PATH = Path(r"C:\Users\WB\Desktop\Sintiez\experiments\results\exp09_unified_theorem_graph.json")
OUT_PATH = Path(r"C:\Users\WB\Desktop\Sintiez\experiments\results\exp_new03_topology_honesty_audit.json")

print(f"[1/4] Загрузка объединённого графа: {GRAPH_PATH}...")
raw = json.loads(GRAPH_PATH.read_text(encoding="utf-8"))
raw_nodes = raw.get("nodes") or raw.get("vertices") or []
raw_edges = raw.get("edges") or raw.get("links") or []

node_ids, id_to_idx, repo_labels, node_names = [], {}, [], []
rows, cols = [], []

def classify_repo(text: str) -> int:
    t = text.lower()
    if "buckmaster" in t:
        return 1
    if "navierstokesandeuler" in t or "openai" in t:
        return 2
    if "millennium" in t:
        return 3
    return 0

if len(raw_nodes) > 0:
    for i, n in enumerate(raw_nodes):
        nid = n.get("id", n.get("name", i)) if isinstance(n, dict) else n
        label_str = f"{nid} {n.get('repo', '')} {n.get('file', '')}" if isinstance(n, dict) else str(n)
        id_to_idx[nid] = i
        node_ids.append(nid)
        node_names.append(str(nid))
        repo_labels.append(classify_repo(label_str))
    N = len(node_ids)
    for e in raw_edges:
        u_raw = e.get("source", e.get("from")) if isinstance(e, dict) else e[0]
        v_raw = e.get("target", e.get("to")) if isinstance(e, dict) else e[1]
        u = u_raw if isinstance(u_raw, int) and 0 <= u_raw < N else id_to_idx.get(u_raw)
        v = v_raw if isinstance(v_raw, int) and 0 <= v_raw < N else id_to_idx.get(v_raw)
        if u is not None and v is not None and u != v:
            rows.append(u)
            cols.append(v)
else:
    print("      [INFO] Строим полный граф напрямую из 5 Lean-репозиториев...")
    ROOTS = {
        "NavierStokesMathlib": Path(r"C:\Users\WB\Desktop\Sintiez\lean_proofs\NavierStokesMathlib\NavierStokesMathlib"),
        "NavierStokesAndEuler": Path(r"C:\Users\WB\Desktop\Sintiez\lean_proofs\NavierStokesAndEuler"),
        "buckmaster-navier-stokes": Path(r"C:\Users\WB\Desktop\Sintiez\lean_proofs\buckmaster-navier-stokes\lean"),
        "LeanMillenniumPrizeProblems": Path(r"C:\Users\WB\Desktop\Sintiez\lean_proofs\LeanMillenniumPrizeProblems\Problems\NavierStokes"),
        "SintiezBridges": Path(r"C:\Users\WB\Desktop\Sintiez\experiments\lean_bridges"),
    }
    DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(theorem|lemma|def|structure|abbrev)\s+([A-Za-z0-9_'.]+)")
    TOKEN_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_'.]*\b")
    bodies = {}
    short_to_indices = defaultdict(list)

    for repo, root in ROOTS.items():
        if not root.exists():
            continue
        for f in sorted(root.rglob("*.lean")):
            if ".lake" in f.parts:
                continue
            cur_key, cur_buf = None, []
            for line in f.read_text(encoding="utf-8", errors="ignore").splitlines():
                m = DECL_RE.match(line)
                if m:
                    if cur_key:
                        bodies[cur_key] = "\n".join(cur_buf)
                    short_name = m.group(2)
                    full_key = f"{repo}::{short_name}"
                    if full_key not in id_to_idx:
                        idx = len(node_names)
                        id_to_idx[full_key] = idx
                        node_names.append(full_key)
                        repo_labels.append(classify_repo(f"{repo} {f.name} {short_name}"))
                        short_to_indices[short_name].append((repo, idx))
                    cur_key, cur_buf = full_key, [line]
                elif cur_key:
                    cur_buf.append(line)
            if cur_key:
                bodies[cur_key] = "\n".join(cur_buf)

    N = len(node_names)
    for src_key, body in bodies.items():
        src_repo, src_short = src_key.split("::", 1)
        u = id_to_idx[src_key]
        for tok in set(TOKEN_RE.findall(body)) - {src_short}:
            candidates = short_to_indices.get(tok)
            if not candidates:
                continue
            same_repo = [idx for r, idx in candidates if r == src_repo]
            targets = same_repo if (same_repo and src_repo != "SintiezBridges") else [idx for _, idx in candidates]
            for v in targets:
                if u != v:
                    rows.append(u)
                    cols.append(v)

adj_dir = sp.csr_matrix((np.ones(len(rows), dtype=np.float32), (rows, cols)), shape=(N, N))
adj_sym = ((adj_dir + adj_dir.T) > 0).astype(np.float32).tocsr()
degrees = np.asarray(adj_sym.sum(axis=1)).ravel()
print(f"      Узлов: {N} | Ориентированных рёбер: {adj_dir.nnz} | Неориентированных связей: {adj_sym.nnz // 2}")
print("[2/4] Извлечение безразмерных топологических отпечатков (2-hop эго-графы)...")

def extract_ego_fingerprint(center_idx: int, max_sub_nodes: int = 80, k_eigs: int = 6) -> np.ndarray:
    nbrs1 = adj_sym.indices[adj_sym.indptr[center_idx]:adj_sym.indptr[center_idx + 1]]
    if len(nbrs1) == 0:
        return np.zeros(k_eigs + 3, dtype=np.float32)

    nodes_set = {center_idx}
    for u in nbrs1[:30]:
        nodes_set.add(int(u))
        nbrs2 = adj_sym.indices[adj_sym.indptr[u]:adj_sym.indptr[u + 1]]
        for v in nbrs2[:15]:
            nodes_set.add(int(v))
            if len(nodes_set) >= max_sub_nodes:
                break
        if len(nodes_set) >= max_sub_nodes:
            break

    sub_nodes = sorted(nodes_set)
    m = len(sub_nodes)
    if m < 3:
        return np.zeros(k_eigs + 3, dtype=np.float32)

    sub_adj = adj_sym[sub_nodes, :][:, sub_nodes].toarray().astype(np.float64)
    sub_deg = sub_adj.sum(axis=1)
    d_inv_sqrt = np.where(sub_deg > 0, 1.0 / np.sqrt(sub_deg), 0.0)
    L_norm = np.eye(m) - (d_inv_sqrt[:, None] * sub_adj) * d_inv_sqrt[None, :]

    raw_evals = np.linalg.eigvalsh(L_norm)
    evals = raw_evals[:k_eigs] if len(raw_evals) >= k_eigs else np.pad(raw_evals, (0, k_eigs - len(raw_evals)))

    density = float(sub_adj.sum()) / max(1, m * (m - 1))
    tri_diag = np.diag(sub_adj @ sub_adj @ sub_adj) / 2.0
    local_clust = np.where(sub_deg > 1, 2.0 * tri_diag / (sub_deg * (sub_deg - 1)), 0.0)
    center_clust = float(local_clust[sub_nodes.index(center_idx)])
    mean_clust = float(np.mean(local_clust))

    return np.concatenate([evals.astype(np.float32), np.array([density, center_clust, mean_clust], dtype=np.float32)])

repo_arr = np.array(repo_labels)
reg_candidates = np.where((repo_arr == 0) & (degrees >= 3))[0]
blowup_candidates = np.where(((repo_arr == 1) | (repo_arr == 2)) & (degrees >= 3))[0]

rng = np.random.default_rng(42)
n_sample = min(400, len(reg_candidates), len(blowup_candidates))
honesty_accuracy = None

if n_sample >= 20:
    idx_reg = rng.choice(reg_candidates, size=n_sample, replace=False)
    idx_blow = rng.choice(blowup_candidates, size=n_sample, replace=False)
    X_spec = np.vstack([
        np.array([extract_ego_fingerprint(i) for i in idx_reg]),
        np.array([extract_ego_fingerprint(i) for i in idx_blow]),
    ])
    y_spec = np.array([0] * n_sample + [1] * n_sample)

    clf = RandomForestClassifier(n_estimators=100, random_state=42, n_jobs=-1)
    cv = StratifiedKFold(n_splits=5, shuffle=True, random_state=42)
    scores = cross_val_score(clf, X_spec, y_spec, cv=cv, scoring="accuracy")
    honesty_accuracy = round(float(np.mean(scores)), 4)
    print(f"      Точность разделения 'Взрыв vs Регулярность' по форме эго-графа: {honesty_accuracy * 100:.2f}%")
else:
    print(f"      [WARN] Недостаточно узлов: reg={len(reg_candidates)}, blowup={len(blowup_candidates)}.")

print("[3/4] Подсчёт уникальных структурных классов (фильтр 'Бритва Оккама')...")
in_deg = np.asarray(adj_dir.sum(axis=0)).ravel().astype(int)
out_deg = np.asarray(adj_dir.sum(axis=1)).ravel().astype(int)
triangles_per_node = (adj_sym @ adj_sym @ adj_sym).diagonal() / 2.0
clust = np.where(degrees > 1, 2.0 * triangles_per_node / (degrees * (degrees - 1)), 0.0)
signatures = set(zip(in_deg.tolist(), out_deg.tolist(), np.round(clust, 2).tolist()))
compression_ratio = round(N / max(1, len(signatures)), 2)
print(f"      Из {N} узлов выделено {len(signatures)} уникальных структурных профилей (сжатие {compression_ratio}x).")

print("[4/4] Поиск топ-10 недостающих мостов между теориями взрыва и регулярности...")
inv_log_deg = np.where((degrees > 1) & (degrees <= 60), 1.0 / np.log(degrees), 0.0)
aa_matrix = (adj_sym @ sp.diags(inv_log_deg) @ adj_sym).tocsr()

bridge_candidates = []
n_target = min(1500, len(reg_candidates))
target_reg = rng.choice(reg_candidates, size=n_target, replace=False) if n_target > 0 else []
blowup_set = set(blowup_candidates.tolist())

for u in target_reg:
    row_start, row_end = aa_matrix.indptr[u], aa_matrix.indptr[u + 1]
    nbrs_u = set(adj_sym.indices[adj_sym.indptr[u]:adj_sym.indptr[u + 1]])
    for ptr in range(row_start, row_end):
        v = int(aa_matrix.indices[ptr])
        if v in blowup_set and v not in nbrs_u and v != u:
            score = float(aa_matrix.data[ptr])
            if score > 0.5:
                bridge_candidates.append((score, int(u), v))

bridge_candidates.sort(reverse=True)
top_bridges, seen_pairs = [], set()
for score, u, v in bridge_candidates:
    pair = (min(u, v), max(u, v))
    if pair in seen_pairs:
        continue
    seen_pairs.add(pair)
    top_bridges.append({
        "regularity_node": node_names[u],
        "blowup_node": node_names[v],
        "adamic_adar_score": round(score, 4),
    })
    if len(top_bridges) >= 10:
        break

report = {
    "graph_stats": {
        "total_nodes": N,
        "directed_edges": int(adj_dir.nnz),
        "unique_structural_classes": len(signatures),
        "structural_compression_ratio": compression_ratio,
    },
    "anonymized_topology_classification_accuracy": honesty_accuracy,
    "top_10_missing_bridge_candidates": top_bridges,
}
OUT_PATH.write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")

print("\n=== ТОП-10 КАНДИДАТОВ НА НОВЫЕ ФОРМАЛЬНЫЕ МОСТЫ В LEAN 4 ===")
for idx, b in enumerate(top_bridges, 1):
    print(f"  {idx:2d}. [score={b['adamic_adar_score']:.3f}]  {b['regularity_node']}  <--->  {b['blowup_node']}")
print(f"\n[OK] Полный аудит сохранён: {OUT_PATH}")
