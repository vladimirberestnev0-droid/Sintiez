import json
import math
import subprocess
import sys
from pathlib import Path

BASE = Path(r"C:\Users\WB\Desktop\Sintiez")
SCRIPTS_DIR = BASE / "experiments" / "scripts"
RESULTS_DIR = BASE / "experiments" / "results"

SCRIPTS = [
    "audit_namespace_graph.py",
    "reproduce_cfd_spectral.py",
    "reproduce_precursors_sciml_gnn.py",
    "reproduce_physics_gw_lqc.py",
]

def check_finite_recursive(obj, path=""):
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Обнаружено нечисловое значение ({obj}) по пути {path}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            check_finite_recursive(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_finite_recursive(v, f"{path}[{i}]")

def audit_all_results():
    json_files = sorted(RESULTS_DIR.glob("*.json"))
    jsonl_files = sorted(RESULTS_DIR.glob("*.jsonl"))
    total_records = 0

    for jf in json_files:
        data = json.loads(jf.read_text(encoding="utf-8"))
        check_finite_recursive(data, jf.name)
        total_records += len(data) if isinstance(data, (dict, list)) else 1

    for jlf in jsonl_files:
        lines = [ln for ln in jlf.read_text(encoding="utf-8").splitlines() if ln.strip()]
        for idx, ln in enumerate(lines):
            rec = json.loads(ln)
            check_finite_recursive(rec, f"{jlf.name}:{idx+1}")
        total_records += len(lines)

    return len(json_files), len(jsonl_files), total_records

def main():
    print("==================================================================")
    print("  SINTIEZ MASTER REPRODUCIBILITY RUNNER & JSON INTEGRITY AUDIT")
    print("==================================================================")

    for script_name in SCRIPTS:
        script_path = SCRIPTS_DIR / script_name
        print(f"\n>>> Запуск: {script_name}")
        res = subprocess.run([sys.executable, str(script_path)], capture_output=True, text=True)
        if res.returncode != 0:
            print(f"[FAIL] Ошибка в {script_name}:\n{res.stderr}")
            sys.exit(res.returncode)
        print(res.stdout.strip())

    n_json, n_jsonl, n_rec = audit_all_results()
    print("\n==================================================================")
    print(f"[PASS] Полный аудит experiments\\results завершён успешно:")
    print(f"       - Проверено JSON-отчётов : {n_json}")
    print(f"       - Проверено JSONL-корпусов: {n_jsonl}")
    print(f"       - Всего валидных записей  : {n_rec} (0 NaN / 0 Inf)")
    print("==================================================================")

if __name__ == "__main__":
    main()