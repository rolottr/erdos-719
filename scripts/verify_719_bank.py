#!/usr/bin/env python3
"""Replay the packing, decomposition and witness checks for small instances.

Input JSON has n, edges, and optionally r (default n - 4). C_full or ex_r
can supply an exact reference value. The older c_n43 key is for k = 4 only.
External values are assumptions, checked against built-in values when known.
The direct comparison runs through n = 9 and on larger inputs with at most
64 cliques. Otherwise nu_primal is null. Both searches are exponential.
Vertices are numbered from 0. Families have set semantics.
"""

import argparse
import json
import random
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def integer(x):
    return isinstance(x, int) and not isinstance(x, bool)


def validate(n, r, edges):
    if not integer(n) or n < 1 or not integer(r) or r < 2:
        raise ValueError("expected integers n >= 1 and r >= 2")
    containers = (list, tuple, set, frozenset)
    if not isinstance(edges, containers):
        raise ValueError("expected an edge family")
    H = set()
    for e in edges:
        if not isinstance(e, containers) or len(e) != r:
            raise ValueError(f"expected an edge of size {r}, got {e!r}")
        if not all(integer(x) and 0 <= x < n for x in e):
            raise ValueError(f"invalid vertex in {e!r}")
        if len(set(e)) != r:
            raise ValueError(f"repeated vertex in {e!r}")
        H.add(frozenset(e))
    return H


def subsets(vertices, size):
    if size > len(vertices):
        return set()
    return set(map(frozenset, combinations(vertices, size)))


def ordered(family):
    return sorted(family, key=sorted)


def cliques(n, r, H):
    return {S: faces for S in subsets(range(n), r + 1)
            if (faces := subsets(S, r)) <= H}


def exact_primal_packing(n, r, H):
    """Maximum clique in the graph of directly edge-disjoint primal cliques."""
    faces = cliques(n, r, validate(n, r, H))
    blocks = ordered(faces)
    neighbors = [0] * len(blocks)
    for i, j in combinations(range(len(blocks)), 2):
        if faces[blocks[i]].isdisjoint(faces[blocks[j]]):
            neighbors[i] |= 1 << j
            neighbors[j] |= 1 << i
    best = []
    if not blocks:
        return 0, set()

    def search(pool, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        # Each color is an independent set. A prefix using c colors
        # contributes at most c more mutually compatible blocks.
        remaining = pool
        order = []
        color = 0
        while remaining:
            color += 1
            available = remaining
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                order.append((i, color))
                remaining ^= bit
                available &= remaining & ~neighbors[i]
        for i, bound in reversed(order):
            if len(chosen) + bound <= len(best):
                break
            pool ^= 1 << i
            search(pool & neighbors[i], chosen + [blocks[i]])

    search((1 << len(blocks)) - 1, [])
    return len(best), set(best)


def compatible(A, B, k):
    return len(A & B) + 2 < k


def exact_complement_packing(n, k, G):
    """Branch on uncovered sets, independently of the primal search."""
    best = []
    if not G:
        return 0, set()
    # Two selected sets differ in at least two elements on either side.
    # Count incidences on the smaller side, fixing one point at a time.
    width = min(k - 1, n - k + 1)
    limit = 1
    for size in range(2, width + 1):
        limit = (n - width + size) * limit // size

    def search(pool, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        while pool and len(best) < limit and len(chosen) + len(pool) > len(best):
            A = pool.pop()
            search([B for B in pool if compatible(A, B, k)], chosen + [A])

    search(ordered(G), [])
    return len(best), set(best)


def find_cover(V, G, budget):
    """Greedily cover as many sets as possible, then branch if necessary."""
    blocks = ordered({A | {v} for A in G for v in V - A})
    hits = {Q: {A for A in G if A <= Q} for Q in blocks}
    left = G.copy()
    cover = set()
    while left:
        Q = max(blocks, key=lambda B: len(hits[B] & left))
        left -= hits[Q]
        cover.add(Q)
    if len(cover) <= budget:
        return cover

    def branch(left, slots):
        if not left:
            return set()
        if not slots or len(left) > slots * max(len(h) for h in hits.values()):
            return None
        A = ordered(left)[0]
        for Q in blocks:
            if A <= Q:
                rest = branch(left - hits[Q], slots - 1)
                if rest is not None:
                    return rest | {Q}
        return None

    result = branch(G, budget)
    require(result is not None, "no cover within the sufficient bridge bound")
    return result


def check_bridge(V, r, H, G, P, C):
    k = len(V) - r
    require(all(Q <= V and len(Q) == k for Q in C), "invalid cover block")
    require(all(any(A <= Q for Q in C) for A in G), "incomplete cover")
    require(len(C) <= r * len(P), "cover over budget")
    require(all(S <= V and len(S) == r + 1 for S in P), "invalid clique")
    used = {e for S in P for e in subsets(S, r)}
    require(used <= H and len(used) == (r + 1) * len(P), "invalid packing")
    D = P | (H - used)
    require(all(len(S) in (r, r + 1) for S in D), "invalid piece size")
    parts = [subsets(S, r) for S in D]
    require(all(a.isdisjoint(b) for a, b in combinations(parts, 2)), "overlap")
    counts = Counter(e for part in parts for e in part)
    require(set(counts) == H and all(c == 1 for c in counts.values()), "edge counts")
    require(len(D) == len(H) - r * len(P), "incorrect decomposition cost")
    witness = H - {V - Q for Q in C}
    require(not cliques(len(V), r, witness), "witness contains a clique")
    require(len(D) <= len(witness), "witness smaller than decomposition")
    return D, witness


def reference(n, r, C_full, ex_r):
    total = comb(n, r)
    k = n - r
    known = None
    if k <= 0:
        known = 0  # no forbidden clique, hence no deficit
    elif k == 1:
        known = 1
    elif k == 2:
        known = (n + 1) // 2
    elif r == 2:
        known = total - n * n // 4
    elif k == 4:
        known = {7: 12, 8: 14, 9: 25, 10: 30, 11: 47, 12: 57}.get(n)
    for value in (C_full, ex_r):
        if value is not None and (not integer(value) or not 0 <= value <= total):
            raise ValueError("invalid extremal or covering number")
    values = {x for x in (known, C_full) if x is not None}
    if ex_r is not None:
        values.add(total - ex_r)
    if len(values) > 1:
        raise ValueError("conflicting extremal or covering numbers")
    return values.pop() if values else None


def verify_instance(n, r, edges, C_full=None, ex_r=None):
    H = validate(n, r, edges)
    deficit = reference(n, r, C_full, ex_r)
    V = frozenset(range(n))
    k = n - r
    M = {V - e for e in subsets(V, r) - H}
    G = set()
    if k >= 1:
        G = subsets(V, k - 1) - {A for Q in M for A in subsets(Q, k - 1)}
    primal = cliques(n, r, H)
    require({V - S for S in primal} == G, "clique complement mismatch")
    for S, T in combinations(primal, 2):
        require(primal[S].isdisjoint(primal[T]) == compatible(V - S, V - T, k),
                "packing duality mismatch")
    nu_complement, B = exact_complement_packing(n, k, G)
    P = {V - A for A in B}
    nu_primal = None
    if n <= 9 or len(primal) <= 64:
        nu_primal, direct = exact_primal_packing(n, r, H)
        require(nu_primal == nu_complement, "packing maxima disagree")
        require(direct <= primal.keys() and len(direct) == nu_primal and
                all(primal[S].isdisjoint(primal[T]) for S, T in combinations(direct, 2)),
                "invalid direct packing")
    C = find_cover(V, G, r * nu_complement)
    D, witness = check_bridge(V, r, H, G, P, C)
    out = dict(n=n, r=r, e_H=len(H), m_missing=len(M), uncovered=len(G),
               nu_primal=nu_primal, nu_complement=nu_complement,
               cover_size=len(C), D_size=len(D), witness_size=len(witness))
    if deficit is not None:
        ex = comb(n, r) - deficit
        require(len(D) <= len(witness) <= ex, "extremal comparison failed")
        out.update(ex_r=ex, slack=ex - len(D))
        if k >= 1:
            out.update(C_full=deficit)
    return out


def check_json(data):
    if not isinstance(data, dict) or not integer(data.get("n")) or "edges" not in data:
        raise ValueError("expected an object with integer n and edges")
    n = data["n"]
    r = data.get("r", n - 4)
    for key in ("c_n43", "C_full", "ex_r"):
        if key in data and not integer(data[key]):
            raise ValueError(f"{key} must be an integer")
    if "c_n43" in data and (r != n - 4 or data.get("C_full", data["c_n43"]) != data["c_n43"]):
        raise ValueError("c_n43 requires codimension four and a consistent C_full")
    return verify_instance(n, r, data["edges"], data.get("C_full", data.get("c_n43")),
                           data.get("ex_r"))


def self_test():
    fixtures = Path(__file__).resolve().parents[1] / "data" / "codim4" / "witnesses"
    minima = {}
    positive = {}
    for n, maximum in [(7, 7), (8, 8), (9, 12)]:
        r = n - 4
        empty = verify_instance(n, r, [])
        full = verify_instance(n, r, subsets(range(n), r))
        require(empty["nu_primal"] == empty["D_size"] == 0, "empty family")
        require(full["nu_primal"] == maximum, "complete family")
        opt = check_json(json.loads((fixtures / f"opt{n}.json").read_text()))
        sa = check_json(json.loads((fixtures / f"sa{n}.json").read_text()))
        require(opt["n"] == sa["n"] == n and opt["r"] == sa["r"] == r, "fixture order")
        require(opt["slack"] == opt["nu_primal"] == 0, "optimal witness")
        require(sa["nu_primal"] == 1 and sa["slack"] == {7: 1, 8: 3, 9: 4}[n],
                "positive packing witness")
        minima[n] = min(row["slack"] for row in (empty, full, opt, sa))
        positive[n] = sa["slack"]

    rng = random.Random(20261217)
    trials = 0
    for n in range(7, 11):
        r = n - 4
        for _ in range(8):
            verify_instance(n, r, [e for e in combinations(range(n), r) if rng.random() < 0.7])
            trials += 1

    boundaries = 0
    for r in (2, 3, 4):
        for k in (-1, 0, 1, 2):
            n = r + k
            full = subsets(range(n), r)
            for H in (full, full - set(ordered(full)[:1])):
                row = verify_instance(n, r, H)
                require(row["nu_primal"] == int(k >= 1 and row["uncovered"] > 0),
                        "boundary packing")
                if k == 2 and H == full:
                    require(row["uncovered"] == n and row["nu_primal"] == 1,
                            "singleton complements cannot be packed together")
                boundaries += 1
    require(verify_instance(6, 2, subsets(range(6), 2))["nu_primal"] == 4, "six vertices")
    invalid = [dict(n=7, edges=[edge]) for edge in
               ([0, 0, 1], [-1, 1, 2], [0, 1, 7], [0, 1], [True, 1, 2],
                [0.0, 1, 2], [[], 1, 2], "012")]
    invalid += [dict(n=0, r=2, edges=[]), dict(n=7, r=1, edges=[]),
                dict(n="7", edges=[]), dict(n=7, r=3.0, edges=[]), dict(n=7, edges=None)]
    for data in invalid:
        try:
            check_json(data)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed input {data!r}")
    return dict(status="ALL_CHECKS_PASSED", min_slack=min(minima.values()),
                min_slack_by_n=minima, sa_slack=positive, random_trials=trials,
                boundary_trials=boundaries + 1, rejected=len(invalid))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--check", type=Path, metavar="JSON")
    args = parser.parse_args()
    try:
        result = self_test() if args.self_test else check_json(json.loads(args.check.read_text()))
    except (OSError, ValueError, AssertionError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
