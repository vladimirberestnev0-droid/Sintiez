import json
import math
import re
from collections import defaultdict
from pathlib import Path

BASE = Path(r"C:\Users\WB\Desktop\Sintiez")
ROOTS = {
    "NavierStokesMathlib": BASE / r"lean_proofs\NavierStokesMathlib\NavierStokesMathlib",
    "NavierStokesAndEuler": BASE / r"lean_proofs\NavierStokesAndEuler",
    "buckmaster-navier-stokes": BASE / r"lean_proofs\buckmaster-navier-stokes\lean",
    "LeanMillenniumPrizeProblems": BASE / r"lean_proofs\LeanMillenniumPrizeProblems\Problems\NavierStokes",
    "SintiezBridges31": BASE / r"experiments\lean_bridges",
}

OUT_JSON = BASE / r"experiments\results\exp_new07_namespace_graph_31bridges.json"

NS_START = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'.]+)")
NS_END = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_'.]+))?\s*$")
DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|scoped|local)\s+)*(theorem|lemma|def|structure|abbrev|instance)\s+([A-Za-z0-9_'.]+)"
)
TOK_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']{3,}\b")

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
    "print", "axioms", "eval", "check", "Bridge", "Honest", "Proves", "What", "that", "with", "from"
}

def main():
    nodes = {}
    short_to_full = defaultdict(list)
    decls_by_repo = defaultdict(int)
    bridge_kinds = defaultdict(int)

    for repo, root in ROOTS.items():
        if not root.exists():
            continue
        for f in sorted(root.rglob("*.lean")):
            if ".lake" in f.parts:
                continue
            lines = f.read_text(encoding="utf-8", errors="ignore").splitlines()
            ns_stack = []
            current_decl = None
            current_tokens = set()
            doc_tokens = set()
            block_depth = 0
            in_module_doc = False

            def flush_decl():
                nonlocal current_decl, current_tokens
                if current_decl is not None:
                    nodes[current_decl]["tokens"] = current_tokens
                current_decl = None
                current_tokens = set()

            for line in lines:
                s = line.strip()
                if s.startswith("--"):
                    continue
                if s.startswith("#"):
                    flush_decl()
                    continue
                if "/-" in line:
                    if "/-!" in line:
                        in_module_doc = True
                    block_depth += line.count("/-")
                if in_module_doc:
                    for tok in TOK_RE.findall(line):
                        if tok not in STOP_TOKENS:
                            doc_tokens.add(tok)
                if "-/" in line:
                    block_depth = max(0, block_depth - line.count("-/"))
                    if block_depth == 0:
                        in_module_doc = False
                    continue
                if block_depth > 0:
                    continue

                m_ns = NS_START.match(line)
                if m_ns:
                    flush_decl()
                    ns_stack.append(m_ns.group(1))
                    continue
                m_end = NS_END.match(line)
                if m_end and ns_stack:
                    flush_decl()
                    target = m_end.group(1)
                    if target is None or ns_stack[-1] == target:
                        ns_stack.pop()
                    continue
                m_d = DECL_RE.match(line)
                if m_d:
                    flush_decl()
                    kind, short_name = m_d.group(1), m_d.group(2)
                    prefix = ".".join(ns_stack)
                    full_name = f"{repo}::{prefix + '.' if prefix else ''}{short_name}"
                    nodes[full_name] = {
                        "repo": repo,
                        "kind": kind,
                        "short": short_name,
                        "qual": f"{prefix + '.' if prefix else ''}{short_name}",
                        "file": str(f.relative_to(root)),
                        "tokens": set(),
                        "doc_tokens": set(doc_tokens),
                    }
                    if len(short_name) >= 5:
                        short_to_full[short_name].append(full_name)
                    decls_by_repo[repo] += 1
                    if repo == "SintiezBridges31":
                        bridge_kinds[kind] += 1
                    current_decl = full_name
                if current_decl is not None:
                    for tok in TOK_RE.findall(line):
                        if tok not in STOP_TOKENS:
                            current_tokens.add(tok)
            flush_decl()

    edges = 0
    cross_repo_edges = 0
    for src, info in nodes.items():
        src_repo = info["repo"]
        src_short = info["short"]
        for tok in info["tokens"]:
            if tok == src_short or tok not in short_to_full:
                continue
            targets = short_to_full[tok]
            if len(targets) > 12:
                continue
            for dst in targets:
                if dst == src:
                    continue
                edges += 1
                if nodes[dst]["repo"] != src_repo:
                    cross_repo_edges += 1

    token_freq = defaultdict(int)
    for info in nodes.values():
        for tok in info["tokens"]:
            token_freq[tok] += 1

    bridge_nodes = [k for k, v in nodes.items() if v["repo"] == "SintiezBridges31"]
    core_nodes = [k for k, v in nodes.items() if v["repo"] != "SintiezBridges31"]

    inv_core = defaultdict(list)
    for cn in core_nodes:
        for tok in nodes[cn]["tokens"]:
            if 1 <= token_freq[tok] <= 400:
                inv_core[tok].append(cn)

    pair_scores = defaultdict(float)
    pair_shared = defaultdict(list)
    best_per_file = {}

    for bn in bridge_nodes:
        for tok in nodes[bn]["tokens"]:
            if tok not in inv_core:
                continue
            w = 1.0 / math.log(token_freq[tok] + 1.0)
            for cn in inv_core[tok]:
                pair_scores[(bn, cn)] += w
                if len(pair_shared[(bn, cn)]) < 5 and tok not in pair_shared[(bn, cn)]:
                    pair_shared[(bn, cn)].append(tok)

        for tok in nodes[bn].get("doc_tokens", set()):
            if tok in nodes[bn]["tokens"] or tok not in inv_core:
                continue
            w = 0.25 / math.log(token_freq[tok] + 1.0)
            for cn in inv_core[tok]:
                pair_scores[(bn, cn)] += w
                if len(pair_shared[(bn, cn)]) < 5 and tok not in pair_shared[(bn, cn)]:
                    pair_shared[(bn, cn)].append(f"doc:{tok}")

    for (bn, cn), sc in pair_scores.items():
        bfile = nodes[bn]["file"]
        if bfile not in best_per_file or sc > best_per_file[bfile]["score"]:
            best_per_file[bfile] = {
                "bridge_file": bfile,
                "bridge_decl": bn,
                "target_decl": cn,
                "score": round(sc, 3),
                "shared_concepts": pair_shared[(bn, cn)],
            }

    top_links = sorted(pair_scores.items(), key=lambda x: x[1], reverse=True)[:10]
    per_file_sorted = [best_per_file[f] for f in sorted(best_per_file.keys())]

    summary = {
        "total_nodes": len(nodes),
        "total_edges": edges,
        "cross_repo_edges": cross_repo_edges,
        "decls_by_repo": dict(decls_by_repo),
        "bridge_decl_kinds": dict(bridge_kinds),
        "bridges_files_count": len(list(ROOTS["SintiezBridges31"].glob("*.lean"))),
        "connected_bridge_files": len(per_file_sorted),
        "top_10_global_links": [
            {
                "bridge_decl": bn,
                "target_decl": cn,
                "score": round(sc, 3),
                "shared_concepts": pair_shared[(bn, cn)],
            }
            for (bn, cn), sc in top_links
        ],
        "best_link_per_bridge_file": per_file_sorted,
    }

    OUT_JSON.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(
        f"[OK] Saved {OUT_JSON.name}: nodes={len(nodes)}, cross_repo_edges={cross_repo_edges}, "
        f"bridges={len(per_file_sorted)}/{summary['bridges_files_count']}, "
        f"bridge_structures={bridge_kinds.get('structure', 0)}"
    )

if __name__ == "__main__":
    main()