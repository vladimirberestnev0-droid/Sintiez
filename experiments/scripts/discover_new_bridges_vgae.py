import json
import re
from collections import defaultdict
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.preprocessing import normalize as sk_normalize

BASE = Path(r"C:\Users\WB\Desktop\Sintiez")
ROOTS = {
    "NavierStokesMathlib": (BASE / r"lean_proofs\NavierStokesMathlib\NavierStokesMathlib", 0),
    "NavierStokesAndEuler": (BASE / r"lean_proofs\NavierStokesAndEuler", 1),
    "buckmaster-navier-stokes": (BASE / r"lean_proofs\buckmaster-navier-stokes\lean", 2),
    "LeanMillenniumPrizeProblems": (BASE / r"lean_proofs\LeanMillenniumPrizeProblems\Problems\NavierStokes", 3),
    "SintiezBridges34": (BASE / r"experiments\lean_bridges", 4),
}

OUT_REPORT = BASE / r"experiments\results\exp_new08_vgae_bridge_candidates.json"

NS_START = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'.]+)")
NS_END = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_'.]+))?\s*$")
DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|scoped|local)\s+)*(theorem|lemma|def|structure|abbrev|instance)\s+([A-Za-z0-9_'.]+)"
)
TOK_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']{3,}\b")
INLINE_BLOCK_COMMENT = re.compile(r"/-.*?-/")

STOP_TOKENS = {
    "theorem", "lemma", "def", "structure", "abbrev", "instance", "where", "import", "namespace",
    "open", "section", "variable", "variables", "noncomputable", "private", "protected",
    "have", "show", "from", "calc", "linarith", "nlinarith", "positivity", "ring",
    "field_simp", "norm_num", "norm_cast", "simp", "simpa", "rw", "rwa", "exact",
    "apply", "intro", "intros", "refine", "cases", "rcases", "obtain", "induction",
    "funext", "congr", "by_cases", "exists", "Prop", "Type", "Sort", "Real", "Nat",
    "Int", "Bool", "True", "False", "Measure", "Integrable", "IntegrableOn", "IntervalIntegrable",
    "AEMeasurable", "Finset", "ENNReal", "Metric", "MeasureTheory", "Filter", "Topology",
    "Set", "Function", "HasDerivAt", "hasDerivAt_id", "hasDerivAt_const", "integral_eq_sub_of_hasDerivAt",
    "intervalIntegral", "volume", "uIcc", "Icc", "univ", "rpow", "sqrt", "exp", "log",
    "zero_lt_one", "zero_le_one", "le_of_lt", "ne_of_gt", "sq_nonneg", "abs_nonneg",
    "mul_nonneg", "div_pos", "mul_pos", "pow_pos", "pow_nonneg", "add_zero", "zero_add",
    "mul_one", "one_mul", "sub_self", "le_rfl", "dsimp", "unfold", "change", "ext",
    "fin_cases", "split_ifs", "push_cast", "exact_mod_cast", "omega", "tauto", "abel",
    "print", "axioms", "eval", "check", "then", "else", "match", "with", "return",
    "some", "none", "left", "right", "true", "false", "this", "that", "self", "main",
    "only", "using", "generalize", "clear", "subst", "sorry", "trivial", "assumption",
    "contradiction", "exfalso", "single"
}


def strip_comments(lines: list[str]) -> list[str]:
    """Корректно удаляет однострочные и многострочные комментарии /- ... -/, сохраняя код вне блоков."""
    cleaned = []
    block_depth = 0
    for raw in lines:
        line = INLINE_BLOCK_COMMENT.sub(" ", raw)
        out_chars = []
        i = 0
        n = len(line)
        while i < n:
            if line[i : i + 2] == "--" and block_depth == 0:
                break
            if line[i : i + 2] == "/-":
                block_depth += 1
                i += 2
                continue
            if line[i : i + 2] == "-/" and block_depth > 0:
                block_depth -= 1
                i += 2
                continue
            if block_depth == 0:
                out_chars.append(line[i])
            i += 1
        cleaned.append("".join(out_chars))
    return cleaned


def build_real_sintiez_graph(max_features: int = 4096):
    """Извлекает граф деклараций и зависимостей из 5 репозиториев с предвычисленным кэшем токенов."""
    nodes = []
    short_to_indices = defaultdict(list)

    for repo, (root, domain_id) in ROOTS.items():
        if not root.exists():
            continue
        for f in sorted(root.rglob("*.lean")):
            if ".lake" in f.parts:
                continue
            raw_lines = f.read_text(encoding="utf-8", errors="ignore").splitlines()
            lines = strip_comments(raw_lines)
            ns_stack = []
            current_idx = None
            current_tokens = []

            def flush():
                nonlocal current_idx, current_tokens
                if current_idx is not None:
                    nodes[current_idx]["tokens"] = current_tokens
                    nodes[current_idx]["token_set"] = set(current_tokens)
                current_idx = None
                current_tokens = []

            for line in lines:
                s = line.strip()
                if not s:
                    continue
                if s.startswith("#"):
                    flush()
                    continue

                m_ns = NS_START.match(line)
                if m_ns:
                    flush()
                    ns_stack.append(m_ns.group(1))
                    continue
                m_end = NS_END.match(line)
                if m_end and ns_stack:
                    flush()
                    target = m_end.group(1)
                    if target is None or ns_stack[-1] == target:
                        ns_stack.pop()
                    continue
                m_d = DECL_RE.match(line)
                if m_d:
                    flush()
                    kind, short_name = m_d.group(1), m_d.group(2)
                    prefix = ".".join(ns_stack)
                    full_name = f"{repo}::{prefix + '.' if prefix else ''}{short_name}"
                    idx = len(nodes)
                    nodes.append({
                        "idx": idx,
                        "name": full_name,
                        "short": short_name,
                        "kind": kind,
                        "repo": repo,
                        "domain": domain_id,
                        "file": str(f.relative_to(root)),
                        "tokens": [],
                        "token_set": set(),
                    })
                    if len(short_name) >= 5:
                        short_to_indices[short_name].append(idx)
                    current_idx = idx
                if current_idx is not None:
                    for tok in TOK_RE.findall(line):
                        if tok not in STOP_TOKENS:
                            current_tokens.append(tok)
            flush()

    src_list, dst_list = [], []
    for info in nodes:
        u = info["idx"]
        u_short = info["short"]
        seen = set()
        for tok in info["tokens"]:
            if tok == u_short or tok not in short_to_indices:
                continue
            targets = short_to_indices[tok]
            if len(targets) > 12:
                continue
            for v in targets:
                if v != u and v not in seen:
                    seen.add(v)
                    src_list.append(u)
                    dst_list.append(v)

    corpus = [" ".join(n["tokens"]) for n in nodes]
    vec = TfidfVectorizer(max_features=max_features, sublinear_tf=True, norm="l2")
    x_sparse = vec.fit_transform(corpus).tocsr()
    domains = np.array([n["domain"] for n in nodes], dtype=np.int64)
    edge_index = np.array([src_list, dst_list], dtype=np.int64)
    return nodes, x_sparse, edge_index, domains


def extract_domain_spectral_fingerprint(
    edge_index: np.ndarray, domains: np.ndarray, target_domain: int, k_eigs: int = 6
) -> dict:
    """Векторизованный спектральный отпечаток подграфа репозитория через shift-invert eigsh."""
    sub_nodes = np.flatnonzero(domains == target_domain)
    n_sub = int(len(sub_nodes))
    if n_sub < k_eigs + 4:
        return {"nodes": n_sub, "edges_internal": 0, "components": n_sub, "largest_comp": 1, "spectral_gap": 0.0, "triangles_sample4k": 0.0}

    u_all, v_all = edge_index[0], edge_index[1]
    in_dom = (domains[u_all] == target_domain) & (domains[v_all] == target_domain)
    u_local = np.searchsorted(sub_nodes, u_all[in_dom])
    v_local = np.searchsorted(sub_nodes, v_all[in_dom])

    if len(u_local) == 0:
        return {"nodes": n_sub, "edges_internal": 0, "components": n_sub, "largest_comp": 1, "spectral_gap": 0.0, "triangles_sample4k": 0.0}

    adj = sp.csr_matrix((np.ones(len(u_local), dtype=np.float32), (u_local, v_local)), shape=(n_sub, n_sub))
    adj = ((adj + adj.T) > 0).astype(np.float32)
    adj.setdiag(0.0)
    adj.eliminate_zeros()

    n_comp, labels = sp.csgraph.connected_components(adj, directed=False)
    largest_comp = int(np.max(np.bincount(labels)))

    degrees = np.asarray(adj.sum(axis=1)).ravel()
    d_inv_sqrt = np.zeros_like(degrees, dtype=np.float32)
    mask = degrees > 0
    d_inv_sqrt[mask] = 1.0 / np.sqrt(degrees[mask])
    D_inv_sqrt = sp.diags(d_inv_sqrt)
    L = sp.eye(n_sub, dtype=np.float32) - D_inv_sqrt @ adj @ D_inv_sqrt

    spectral_gap = 0.0
    if n_sub <= 3000:
        try:
            k_req = min(k_eigs + int(n_comp), n_sub - 2)
            evals = eigsh(L, k=k_req, sigma=-1e-5, which="LM", return_eigenvectors=False, tol=1e-3, maxiter=500)
            evals = np.sort(np.real(evals))
            pos_evals = evals[evals > 1e-4]
            spectral_gap = float(pos_evals[0]) if len(pos_evals) > 0 else 0.0
        except Exception:
            spectral_gap = 0.0

    cap = min(n_sub, 4000)
    adj_cap = adj[:cap, :cap]
    triangles = float((adj_cap @ adj_cap @ adj_cap).diagonal().sum()) / 6.0
    return {
        "nodes": n_sub,
        "edges_internal": int(adj.nnz // 2),
        "components": int(n_comp),
        "largest_comp": largest_comp,
        "spectral_gap": round(spectral_gap, 6),
        "triangles_sample4k": round(triangles, 1),
    }


def prune_csr_topk_per_row(mat: sp.csr_matrix, k: int = 96) -> sp.csr_matrix:
    """Оставляет не более k наибольших элементов в каждой строке CSR-матрицы для предотвращения fill-in."""
    mat = mat.tocsr()
    n_rows = mat.shape[0]
    new_data, new_indices, new_indptr = [], [], [0]
    for i in range(n_rows):
        start, end = mat.indptr[i], mat.indptr[i + 1]
        row_len = end - start
        if row_len <= k:
            new_data.append(mat.data[start:end])
            new_indices.append(mat.indices[start:end])
            new_indptr.append(new_indptr[-1] + row_len)
        else:
            row_d = mat.data[start:end]
            row_i = mat.indices[start:end]
            top_idx = np.argpartition(row_d, -k)[-k:]
            new_data.append(row_d[top_idx])
            new_indices.append(row_i[top_idx])
            new_indptr.append(new_indptr[-1] + k)
    return sp.csr_matrix(
        (
            np.concatenate(new_data) if new_data else np.array([], dtype=np.float32),
            np.concatenate(new_indices) if new_indices else np.array([], dtype=np.int32),
            np.array(new_indptr, dtype=np.int32),
        ),
        shape=mat.shape,
    )


def compute_sparse_gcn_embeddings(
    num_nodes: int, x_sparse: sp.csr_matrix, edge_index: np.ndarray, top_feats: int = 96
) -> sp.csr_matrix:
    """2-шаговое разреженное графовое сглаживание с отсечением шумовых хвостов."""
    u, v = edge_index[0], edge_index[1]
    self_loops = np.arange(num_nodes, dtype=np.int64)
    all_u = np.concatenate([u, v, self_loops])
    all_v = np.concatenate([v, u, self_loops])
    adj = sp.csr_matrix((np.ones(len(all_u), dtype=np.float32), (all_u, all_v)), shape=(num_nodes, num_nodes))
    adj = ((adj + adj.T) > 0).astype(np.float32)

    deg = np.asarray(adj.sum(axis=1)).ravel()
    d_inv_sqrt = np.zeros_like(deg, dtype=np.float32)
    mask = deg > 0
    d_inv_sqrt[mask] = 1.0 / np.sqrt(deg[mask])
    D_inv = sp.diags(d_inv_sqrt)
    adj_norm = D_inv @ adj @ D_inv

    x_smooth = adj_norm @ (adj_norm @ x_sparse)
    z_combined = prune_csr_topk_per_row(x_sparse + 0.5 * x_smooth, k=top_feats)
    z_smooth = sk_normalize(z_combined, norm="l2", axis=1)
    return z_smooth.tocsr()


def discover_inter_repo_bridges_sparse(
    z_norm: sp.csr_matrix,
    nodes: list[dict],
    existing_edges: set[tuple[int, int]],
    src_domains: list[int],
    dst_domains: list[int],
    top_k: int = 10,
    chunk_size: int = 64,
) -> list[dict]:
    """Чисто разреженный поиск межрепозиторных мостов по ненулевым элементам косинусного сходства."""
    src_idx = np.array([n["idx"] for n in nodes if n["domain"] in src_domains], dtype=np.int64)
    dst_idx = np.array([n["idx"] for n in nodes if n["domain"] in dst_domains], dtype=np.int64)

    if len(src_idx) == 0 or len(dst_idx) == 0:
        return []

    z_src = z_norm[src_idx]
    z_dst_T = z_norm[dst_idx].T.tocsc()
    candidates = []

    for start in range(0, len(src_idx), chunk_size):
        end = min(start + chunk_size, len(src_idx))
        sim_csr = (z_src[start:end] @ z_dst_T).tocsr()
        if sim_csr.nnz == 0:
            continue

        k_nz = min(top_k * 50, sim_csr.nnz)
        if sim_csr.nnz > k_nz:
            top_nz_idx = np.argpartition(sim_csr.data, -k_nz)[-k_nz:]
        else:
            top_nz_idx = np.arange(sim_csr.nnz)

        sim_coo = sim_csr.tocoo()
        for flat_nz in top_nz_idx:
            cos_val = float(sim_coo.data[flat_nz])
            if cos_val <= 0.10:
                continue
            u_global = int(src_idx[start + int(sim_coo.row[flat_nz])])
            v_global = int(dst_idx[int(sim_coo.col[flat_nz])])
            if u_global == v_global:
                continue
            if nodes[u_global]["repo"] == nodes[v_global]["repo"]:
                continue
            if (u_global, v_global) in existing_edges or (v_global, u_global) in existing_edges:
                continue
            if len(nodes[u_global]["token_set"]) < 2 or len(nodes[v_global]["token_set"]) < 2:
                continue
            shared = nodes[u_global]["token_set"].intersection(nodes[v_global]["token_set"])
            if len(shared) < 2:
                continue
            candidates.append((cos_val, u_global, v_global, sorted(shared)[:6]))

    candidates.sort(key=lambda x: x[0], reverse=True)
    seen_pairs = set()
    unique_top = []
    for cos_val, u, v, shared in candidates:
        key = tuple(sorted([nodes[u]["name"], nodes[v]["name"]]))
        if key in seen_pairs:
            continue
        seen_pairs.add(key)
        unique_top.append({
            "cosine_sim": round(cos_val, 4),
            "node_a": nodes[u]["name"],
            "file_a": nodes[u]["file"],
            "node_b": nodes[v]["name"],
            "file_b": nodes[v]["file"],
            "shared_tokens": shared,
        })
        if len(unique_top) >= top_k:
            break
    return unique_top


def main():
    max_features = 4096
    print("=== 1. ЗАГРУЗКА РЕАЛЬНОГО ГРАФА SINTIEZ (5 РЕПОЗИТОРИЕВ) ===")
    nodes, x_sparse, edge_index, domains = build_real_sintiez_graph(max_features=max_features)
    num_nodes = len(nodes)
    num_edges = int(edge_index.shape[1])
    print(f"Загружено узлов: {num_nodes} | Направленных рёбер: {num_edges}")

    print("\n=== 2. СПЕКТРАЛЬНЫЕ ОТПЕЧАТКИ ПОДГРАФОВ (SHIFT-INVERT EIGSH) ===")
    fingerprints = {}
    for repo, (_, dom_id) in ROOTS.items():
        fp = extract_domain_spectral_fingerprint(edge_index, domains, dom_id, k_eigs=6)
        fingerprints[repo] = fp
        print(
            f"  - {repo:<28}: nodes={fp['nodes']:<6} | comp={fp['components']} (max={fp['largest_comp']}) "
            f"| gap={fp['spectral_gap']:.5f} | triangles(4k)={fp['triangles_sample4k']}"
        )

    print("\n=== 3. РАЗРЕЖЕННОЕ ГРАФОВОЕ СГЛАЖИВАНИЕ (SCIPY SPARSE TF-IDF 4096, TOP-96) ===")
    z_norm = compute_sparse_gcn_embeddings(num_nodes, x_sparse, edge_index, top_feats=96)
    print(f"Построены L2-нормализованные разреженные векторы (dim={max_features}, nnz={z_norm.nnz}) для {num_nodes} узлов.")

    print("\n=== 4. ЧИСТО РАЗРЕЖЕННЫЙ ПОИСК НОВЫХ МЕЖРЕПОЗИТОРНЫХ МОСТОВ ===")
    existing_edges = set(zip(edge_index[0].tolist(), edge_index[1].tolist()))

    cand_core = discover_inter_repo_bridges_sparse(
        z_norm, nodes, existing_edges, src_domains=[0], dst_domains=[1, 2, 3], top_k=10, chunk_size=64
    )
    print("  [A] Кандидаты от ядра NavierStokesMathlib (0) к внешним репозиториям (1, 2, 3):")
    for i, c in enumerate(cand_core, 1):
        print(f"   {i:2d}. [cos={c['cosine_sim']:.4f}] {c['node_a']}  <--->  {c['node_b']}")
        print(f"       общие опоры: {', '.join(c['shared_tokens'])}")

    cand_bridges = discover_inter_repo_bridges_sparse(
        z_norm, nodes, existing_edges, src_domains=[4], dst_domains=[1, 2, 3], top_k=10, chunk_size=64
    )
    print("\n  [B] Кандидаты от SintiezBridges31 (4) к внешним репозиториям (1, 2, 3):")
    for i, c in enumerate(cand_bridges, 1):
        print(f"   {i:2d}. [cos={c['cosine_sim']:.4f}] {c['node_a']}  <--->  {c['node_b']}")
        print(f"       общие опоры: {', '.join(c['shared_tokens'])}")

    report = {
        "total_nodes": num_nodes,
        "total_edges": num_edges,
        "backend": "scipy_sparse_gcn_tfidf4096_top96",
        "spectral_fingerprints": fingerprints,
        "top_10_core_to_external_candidates": cand_core,
        "top_10_bridges_to_external_candidates": cand_bridges,
    }
    OUT_REPORT.parent.mkdir(parents=True, exist_ok=True)
    OUT_REPORT.write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"\n[OK] Отчёт сохранён в {OUT_REPORT.name}")


if __name__ == "__main__":
    main()