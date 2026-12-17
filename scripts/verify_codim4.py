#!/usr/bin/env python3
"""
Independent checker for Erdős #719 in codimension 4 (n = r + 4, r >= 3).

Exact complement-4-graph duality:
  For an r-uniform hypergraph H on n = r + 4 vertices:
  - Let M = {[n] \ e : e not in H} subset binom([n], 4) be the missing 4-sets (m = |M|).
  - An (r+1)-subset [n] \ T (|T| = 3) spans K_{r+1}^r in H iff T is contained in NO 4-set of M.
    Let G_M subset binom([n], 3) be those uncovered triples.
  - Two (r+1)-cliques [n]\T_1 and [n]\T_2 share an r-edge iff |T_1 cap T_2| >= 2.
    Thus nu(H) = nu_pair(G_M), the maximum number of pair-disjoint triples in G_M.
  - H is K_{r+1}^r-free iff M covers all 3-subsets of [n], so ex_r(n; K_{r+1}^r) = binom(n,4) - C(n,4,3).
  - Erdos #719 at n = r + 4 holds for H iff:
        C(n, 4, 3) <= |M| + (n - 4) * nu_pair(G_M)
    Equivalently, with ex_val = binom(n, 4) - C(n, 4, 3):
        slack(H) = ex_val - (e(H) - (n - 4) * nu(H)) >= 0.

Usage:
  python3 verify_codim4.py --self-test
  python3 verify_codim4.py --check <instance.json>
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import sys


def exact_pair_disjoint_packing(n: int, triples: list[tuple[int, int, int]]) -> tuple[int, list[tuple[int, int, int]]]:
    """Exact maximum pair-disjoint packing of 3-subsets on [n] via branch-and-bound."""
    pair_idx = {}
    idx = 0
    for u, v in itertools.combinations(range(n), 2):
        pair_idx[(u, v)] = idx
        idx += 1

    masks = []
    for a, b, c in triples:
        m = (1 << pair_idx[(a, b)]) | (1 << pair_idx[(a, c)]) | (1 << pair_idx[(b, c)])
        masks.append(m)

    # Order triples heuristically for fast upper bounds
    order = sorted(range(len(triples)), key=lambda i: bin(masks[i]).count("1"))
    best = 0
    best_sel = []

    def dfs(pos: int, used_pairs: int, sel: list[int]) -> None:
        nonlocal best, best_sel
        if len(sel) > best:
            best = len(sel)
            best_sel = list(sel)
        if pos == len(order):
            return
        # Available pair slots upper bound
        rem_pairs = (n * (n - 1)) // 2 - bin(used_pairs).count("1")
        if len(sel) + rem_pairs // 3 <= best:
            return
        if len(sel) + (len(order) - pos) <= best:
            return
        i = order[pos]
        if (masks[i] & used_pairs) == 0:
            sel.append(i)
            dfs(pos + 1, used_pairs | masks[i], sel)
            sel.pop()
        dfs(pos + 1, used_pairs, sel)

    dfs(0, 0, [])
    return best, [triples[i] for i in best_sel]


def verify_instance(n: int, edges_r: list[list[int]], exact_c_n43: int | None = None) -> dict:
    """
    Directly check H (list of r-subsets on [n], n = r + 4) against exact complement duality
    and compute e(H), exact nu(H) via complement nu_pair(G_M), and LHS = e(H) - r * nu(H).
    Also directly enumerates all K_{r+1}^r cliques in H and validates the extracted complement packing against H.
    """
    assert n >= 7, f"Codim 4 requires n = r + 4 with r >= 3 => n >= 7, got n={n}"
    r = n - 4
    full_set = set(range(n))
    H = set()
    for e in edges_r:
        te = tuple(sorted(e))
        assert (
            len(te) == r
            and len(set(te)) == r
            and all(isinstance(x, int) and not isinstance(x, bool) and 0 <= x < n for x in te)
        ), f"Invalid edge {e}"
        H.add(te)

    all_r = list(itertools.combinations(range(n), r))
    M = [tuple(sorted(full_set - set(e))) for e in all_r if e not in H]
    M_pairs_of_triples = set()
    for q in M:
        for t in itertools.combinations(q, 3):
            M_pairs_of_triples.add(t)

    all_3 = list(itertools.combinations(range(n), 3))
    G_M = [t for t in all_3 if t not in M_pairs_of_triples]

    # Direct K_{r+1}^r count check
    act_cliques = []
    for S in itertools.combinations(range(n), r + 1):
        if all(S[:j] + S[j + 1:] in H for j in range(r + 1)):
            act_cliques.append(S)
    assert sorted(tuple(sorted(full_set - set(S))) for S in act_cliques) == sorted(G_M), "Clique complement mismatch!"

    nu_pair, packing = exact_pair_disjoint_packing(n, G_M)
    # Double check packing really corresponds to edge-disjoint K_{r+1}^r in H
    seen_edges = set()
    for t in packing:
        S = tuple(sorted(full_set - set(t)))
        for e in itertools.combinations(S, r):
            assert e in H, f"Edge {e} missing from H"
            assert e not in seen_edges, f"Cliques overlap on {e}"
            seen_edges.add(e)

    out = {
        "n": n,
        "r": r,
        "e_H": len(H),
        "m_missing": len(M),
        "uncovered_triples": len(G_M),
        "nu_H": nu_pair,
        "e_minus_r_nu": len(H) - r * nu_pair,
        "needed_C_le": len(M) + r * nu_pair,
    }
    if exact_c_n43 is not None:
        ex_val = math.comb(n, 4) - exact_c_n43
        slack = ex_val - (len(H) - r * nu_pair)
        out["C_n_4_3"] = exact_c_n43
        out["ex_r_n_Kr1"] = ex_val
        out["slack"] = slack
        out["violates_erdos_719"] = (slack < 0)
    return out


def self_test() -> dict:
    rng = random.Random(20261217)
    checked = 0
    for n in [7, 8]:
        r = n - 4
        all_r = list(itertools.combinations(range(n), r))
        for _ in range(8):
            sub = [list(e) for e in all_r if rng.random() < 0.7]
            res = verify_instance(n, sub)
            assert res["nu_H"] >= 0
            checked += 1
    for bad_edge in ([0, 0, 1], [0, 1], [0, 1, 7], [-1, 0, 1]):
        try:
            verify_instance(7, [bad_edge])
        except AssertionError:
            pass
        else:
            raise AssertionError(f"Expected rejection for invalid edge {bad_edge}")
    return {"status": "ALL_CHECKS_PASSED", "duality_trials_n7_n8": checked}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--check", help="JSON file with keys: n, edges (list of r-tuples), optional c_n43")
    args = ap.parse_args()
    if args.self_test:
        print(json.dumps(self_test(), indent=2))
        return 0
    if args.check:
        data = json.load(open(args.check))
        res = verify_instance(int(data["n"]), data["edges"], data.get("c_n43"))
        print(json.dumps(res, indent=2))
        return 0
    print(json.dumps(self_test(), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
