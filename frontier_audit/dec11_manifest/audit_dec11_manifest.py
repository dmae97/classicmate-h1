"""Pure-stdlib audit script for the December 11, 2026 openai/math 12-preprint snapshot.

Verifies headline Comparator specification coverage, external checker flags (enable_nanoda),
Lean module counts across Families 382-384, and reverse-dependency impact sets over the
12-preprint DAG.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import stat
import sys
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import h1

MANIFEST_PATH = HERE / "dec11_2026_manifest.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(msg)


def _strict_load_manifest(path: Path) -> dict[str, Any]:
    resolved = h1.reject_symlink_ancestors(path, "manifest")
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    fd = os.open(str(resolved), flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise SystemExit("Manifest must be a regular file")
        with os.fdopen(fd, "rb") as fh:
            fd = -1
            raw = fh.read(2 * 1024 * 1024 + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    if len(raw) > 2 * 1024 * 1024:
        raise SystemExit("Manifest exceeds 2 MiB limit")

    def _unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise SystemExit(f"Duplicate JSON key in manifest: {k}")
            out[k] = v
        return out

    def _bad_const(tok: str) -> Any:
        raise SystemExit(f"Non-finite JSON constant in manifest: {tok}")

    def _strict_float(raw_f: str) -> float:
        val = float(raw_f)
        if not math.isfinite(val):
            raise SystemExit(f"Non-finite float in manifest: {raw_f}")
        return val

    doc = json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=_unique,
        parse_constant=_bad_const,
        parse_float=_strict_float,
    )
    if not isinstance(doc, dict):
        raise SystemExit("Manifest root must be a JSON object")
    return doc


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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=MANIFEST_PATH)
    args = parser.parse_args()

    try:
        data = _strict_load_manifest(args.manifest)
    except (ValueError, OSError) as err:
        raise SystemExit(f"Invalid manifest: {err}") from err
    preprints = data.get("preprints")
    configs = data.get("comparator_configs")
    mod_counts = data.get("lean_module_counts")
    _require(isinstance(preprints, list) and isinstance(configs, list) and isinstance(mod_counts, dict), "Malformed manifest sections")

    _require(len(preprints) == 12, f"Expected 12 preprints, got {len(preprints)}")
    _require(len(configs) == 27, f"Expected 27 Comparator configs, got {len(configs)}")
    _require(
        all(type(v) is int and v >= 0 for v in mod_counts.values()),
        "lean_module_counts values must be strict non-negative ints (no bools)",
    )

    total_modules = sum(mod_counts.values())
    _require(total_modules == 15848, f"Expected 15848 Lean modules, got {total_modules}")

    total_theorems = sum(len(c["theorem_names"]) for c in configs)
    _require(total_theorems == 63, f"Expected 63 target theorems, got {total_theorems}")

    # Verify disjoint partition of all 27 configs and 63 theorems across the 12 preprints.
    _require(
        all(type(p.get("configs")) is int and p["configs"] >= 0 for p in preprints),
        "preprint configs must be strict non-negative ints",
    )
    _require(
        all(type(p.get("theorems")) is int and p["theorems"] >= 0 for p in preprints),
        "preprint theorems must be strict non-negative ints",
    )
    _require(sum(p["configs"] for p in preprints) == len(configs), "Per-preprint config partition mismatch")
    _require(sum(p["theorems"] for p in preprints) == total_theorems, "Per-preprint theorem partition mismatch")

    for c in configs:
        flag = c.get("enable_nanoda")
        _require(
            flag is None or type(flag) is bool,
            f"enable_nanoda must be bool or null, got {flag!r}",
        )
    nanoda_true = sum(1 for c in configs if c.get("enable_nanoda") is True)
    nanoda_false = sum(1 for c in configs if c.get("enable_nanoda") is False)
    nanoda_null = sum(1 for c in configs if c.get("enable_nanoda") is None)
    _require(nanoda_true == 0, f"Expected 0 enable_nanoda=true, got {nanoda_true}")
    _require(nanoda_false == 20 and nanoda_null == 7, f"Unexpected nanoda breakdown: false={nanoda_false}, null={nanoda_null}")

    uncovered = [p["id"] for p in preprints if not p["headline_comparator_covered"]]
    _require(uncovered == ["ATG", "AdelicHodge", "MonodromyPeriods", "MumfordTate"], f"Unexpected uncovered ids: {uncovered}")

    nodes = [p["id"] for p in preprints]
    _require(
        all(isinstance(n, str) and bool(n.strip()) for n in nodes) and len(set(nodes)) == len(nodes),
        "preprint IDs must be unique non-empty strings",
    )
    node_set = set(nodes)
    edges = [(p["id"], dep) for p in preprints for dep in p["depends_on"]]
    _require(
        all(dst in node_set for _, dst in edges) and len(set(edges)) == len(edges),
        "dependency edges must reference known preprints without duplicates",
    )
    _require(len(edges) == 19, f"Expected 19 dependency edges, got {len(edges)}")
    assert_acyclic(nodes, edges)

    impact_atg = reverse_reachable(edges, "ATG")
    impact_adelic = reverse_reachable(edges, "AdelicHodge")
    impact_vojta = reverse_reachable(edges, "VojtaBL")
    _require(len(impact_atg) == 11, f"Unexpected ATG blast radius: {impact_atg}")
    _require(len(impact_adelic) == 6, f"Unexpected AdelicHodge blast radius: {impact_adelic}")
    _require(impact_vojta == ["ABC", "ZilberPink"], f"Unexpected VojtaBL blast radius: {impact_vojta}")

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
