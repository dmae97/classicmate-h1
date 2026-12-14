"""Pure-stdlib audit script for the December 11, 2026 openai/math 12-preprint snapshot.

Verifies headline Comparator specification coverage, external checker flags (enable_nanoda),
Lean module counts across Families 382-384, and reverse-dependency impact sets over the
12-preprint DAG.
"""

from __future__ import annotations

import json
from collections import defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "dec11_2026_manifest.json"


def reverse_reachable(edges: list[tuple[str, str]], root: str) -> list[str]:
    rev: dict[str, list[str]] = defaultdict(list)
    for src, dst in edges:
        rev[dst].append(src)
    seen: set[str] = set()
    q = deque([root])
    while q:
        cur = q.popleft()
        for nxt in rev.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return sorted(seen)


def assert_acyclic(nodes: list[str], edges: list[tuple[str, str]]) -> None:
    indeg = {n: 0 for n in nodes}
    adj: dict[str, list[str]] = defaultdict(list)
    for src, dst in edges:
        adj[dst].append(src)
        indeg[src] += 1
    q = deque([n for n, d in indeg.items() if d == 0])
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if visited != len(nodes):
        raise SystemExit(f"Dependency graph is not acyclic ({visited}/{len(nodes)} visited)")


def main() -> None:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    preprints = data["preprints"]
    configs = data["comparator_configs"]
    mod_counts = data["lean_module_counts"]

    assert len(preprints) == 12, f"Expected 12 preprints, got {len(preprints)}"
    assert len(configs) == 27, f"Expected 27 Comparator configs, got {len(configs)}"

    total_modules = sum(mod_counts.values())
    assert total_modules == 15848, f"Expected 15848 Lean modules, got {total_modules}"

    total_theorems = sum(len(c["theorem_names"]) for c in configs)
    assert total_theorems == 63, f"Expected 63 target theorems, got {total_theorems}"

    # Verify disjoint partition of all 27 configs and 63 theorems across the 12 preprints.
    assert sum(p["configs"] for p in preprints) == len(configs), "Per-preprint config partition mismatch"
    assert sum(p["theorems"] for p in preprints) == total_theorems, "Per-preprint theorem partition mismatch"

    nanoda_true = sum(1 for c in configs if c.get("enable_nanoda") is True)
    nanoda_false = sum(1 for c in configs if c.get("enable_nanoda") is False)
    nanoda_null = sum(1 for c in configs if c.get("enable_nanoda") is None)
    assert nanoda_true == 0, f"Expected 0 enable_nanoda=true, got {nanoda_true}"
    assert nanoda_false == 20 and nanoda_null == 7

    uncovered = [p["id"] for p in preprints if not p["headline_comparator_covered"]]
    assert uncovered == ["ATG", "AdelicHodge", "MonodromyPeriods", "MumfordTate"], uncovered

    nodes = [p["id"] for p in preprints]
    edges = [(p["id"], dep) for p in preprints for dep in p["depends_on"]]
    assert len(edges) == 19, f"Expected 19 dependency edges, got {len(edges)}"
    assert_acyclic(nodes, edges)

    impact_atg = reverse_reachable(edges, "ATG")
    impact_adelic = reverse_reachable(edges, "AdelicHodge")
    impact_vojta = reverse_reachable(edges, "VojtaBL")
    assert len(impact_atg) == 11, impact_atg
    assert len(impact_adelic) == 6, impact_adelic
    assert impact_vojta == ["ABC", "ZilberPink"], impact_vojta

    report = {
        "upstream_commit": data["upstream_commit"],
        "preprints_total": len(preprints),
        "headline_covered": len(preprints) - len(uncovered),
        "headline_uncovered": len(uncovered),
        "headline_uncovered_pct": round(100.0 * len(uncovered) / len(preprints), 1),
        "uncovered_ids": uncovered,
        "lean_modules_total": total_modules,
        "comparator_configs": len(configs),
        "target_theorems": total_theorems,
        "enable_nanoda_true": nanoda_true,
        "enable_nanoda_false": nanoda_false,
        "enable_nanoda_omitted": nanoda_null,
        "dag_edges": len(edges),
        "blast_radius": {
            "ATG": {"count": len(impact_atg), "pct_downstream": 100.0, "affected": impact_atg},
            "AdelicHodge": {"count": len(impact_adelic), "affected": impact_adelic},
            "VojtaBL": {"count": len(impact_vojta), "affected": impact_vojta},
        },
    }
    print(json.dumps(report, indent=2))
    print("DEC11_MANIFEST_AUDIT_OK")


if __name__ == "__main__":
    main()
