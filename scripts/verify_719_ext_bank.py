#!/usr/bin/env python3
"""Replay Erdős 719 certificates with Python 3.9+ and the standard library.

A cover gives an upper bound on C, hence a LOWER bound on ex. Negative
slack fails the requested test (exit 2) but need not refute the conjecture.
An ex-only result is conditional on the supplied number. Search is exponential.
"""
import argparse
from ast import literal_eval
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import comb
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

DATA = Path(__file__).resolve().parents[1] / 'data' / 'ext'
CASES = ((3, 8, 20), (3, 9, 30), (4, 9, 30), (5, 10, 51), (3, 10, 45), (4, 10, 50))
ABSENT = object()


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def read_json(path):
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError('Duplicate JSON key')
        return obj
    try:
        return json.loads(Path(path).read_text(encoding='utf-8'), object_pairs_hook=unique)
    except (OSError, TypeError) as err:
        raise ValueError(f'Cannot read JSON: {err}') from err


def subsets(vertices, size):
    return map(frozenset, combinations(vertices, size))


def family(rows, n, size, label):
    def items(value):
        if isinstance(value, (Mapping, str, bytes, bytearray, int)):
            raise ValueError(f'Expected an iterable of {label} data')
        return iter(value)

    result = set()
    try:
        for raw in items(rows):
            row = tuple(items(raw))
            if len(row) != size or any(type(v) is not int or not 0 <= v < n for v in row):
                raise ValueError(f'Invalid {label}, expected {size} vertices in range({n})')
            block = frozenset(row)
            if len(block) != size or block in result:
                raise ValueError(f'Repeated vertex or duplicate {label}')
            result.add(block)
    except TypeError as err:
        raise ValueError(f'Invalid iterable for {label}') from err
    return result


def shadow(blocks):
    return {b - {v} for b in blocks for v in b}


def validate_cover(rows, n, k):
    blocks = family(rows, n, k, 'cover block')
    if shadow(blocks) != set(subsets(range(n), k - 1)):
        raise ValueError('Incomplete cover')
    return blocks


def maximum_packing(graph, limit):
    """Branch on an independent set. Each conflict clique contributes at most one."""
    best = []

    def search(pool, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        if len(best) == limit:
            return
        order = []
        rest = pool
        bound = 0
        while rest:
            bound += 1
            candidates = rest
            while candidates:
                bit = candidates & -candidates
                v = bit.bit_length() - 1
                order.append((v, bound))
                rest ^= bit
                candidates &= rest & graph[v]
        for v, upper in reversed(order):
            if len(best) == limit or len(chosen) + upper <= len(best):
                break
            pool ^= 1 << v
            search(pool & ~graph[v], chosen + [v])

    search((1 << len(graph)) - 1, [])
    return best


def check_bridge(n, r, edges):
    vertices = frozenset(range(n))
    k = n - r
    cliques = [q for q in subsets(range(n), r + 1) if shadow([q]) <= edges]
    faces = [shadow([q]) for q in cliques]
    missing = {vertices - e for e in subsets(range(n), r) if e not in edges}
    holes = sorted(set(subsets(range(n), k - 1)) - shadow(missing), key=sorted)
    index = {u: i for i, u in enumerate(holes)}
    require(set(holes) == {vertices - q for q in cliques}, 'Complement mismatch')
    perm = [index[vertices - q] for q in cliques]
    primal = [sum(1 << j for j, b in enumerate(faces) if i != j and a & b)
              for i, a in enumerate(faces)]
    dual = [sum(1 << j for j, b in enumerate(holes) if i != j and len(a | b) == k)
            for i, a in enumerate(holes)]
    for i, mask in enumerate(primal):
        mapped = sum(1 << p for j, p in enumerate(perm) if mask & (1 << j))
        require(mapped == dual[perm[i]], 'Conflict mismatch')
    # Primal packings have disjoint r-faces. Dual packings have disjoint shadows.
    face_limit = len(edges) // (r + 1)
    shadow_limit = comb(n, k - 2) // (k - 1) if k >= 2 else 1
    pack = [cliques[i] for i in maximum_packing(primal, face_limit)]
    other = [holes[i] for i in maximum_packing(dual, shadow_limit)]
    t = len(pack)
    require(len(other) == t and all(len(a | b) > k for a, b in combinations(other, 2)),
            'Dual packing mismatch')

    pieces = set(pack) | (edges - shadow(pack))
    partition = Counter(e for q in pieces for e in subsets(q, r))
    require(all(len(q) in (r, r + 1) for q in pieces) and partition == Counter(edges)
            and len(pieces) == len(edges) - r * t, 'Invalid clique decomposition')

    # Extend each hole to a k-block, then test the resulting H' directly.
    cover = {u | {min(vertices - u)} for u in holes}
    deleted = {vertices - b for b in cover}
    remainder = edges - deleted
    require(deleted <= edges and set(holes) <= shadow(cover), 'Invalid hole cover')
    require(not any(shadow([q]) <= remainder for q in subsets(range(n), r + 1)),
            'Clique in residual graph')
    return dict(n=n, r=r, e_H=len(edges), m_missing=len(missing), g=len(holes),
                nu_H=t, nu_primal=t, nu_complement=len(other), packing=[sorted(q) for q in pack],
                e_minus_r_nu=len(pieces), hole_cover_size=len(cover), e_H_prime=len(remainder))


def verify_instance(n, r, edges_r, ex_r_n=ABSENT, *, cover_blocks=ABSENT, cover_path=ABSENT):
    if type(n) is not int or type(r) is not int or not 2 <= r < n:
        raise ValueError('Require integer 2 <= r < n')
    total = comb(n, r)
    if ex_r_n is not ABSENT and (type(ex_r_n) is not int or not 0 <= ex_r_n <= total):
        raise ValueError('Invalid extremal number')
    if cover_path is not ABSENT:
        if cover_blocks is not ABSENT:
            raise ValueError('Supply only one cover source')
        cover_blocks = read_json(cover_path)
    if cover_blocks is ABSENT and ex_r_n is ABSENT:
        raise ValueError('Need ex_r_n or a cover')
    edges = family(edges_r, n, r, 'edge')
    if cover_blocks is not ABSENT:
        cover = validate_cover(cover_blocks, n, n - r)
    report = check_bridge(n, r, edges)
    cost = report['m_missing'] + r * report['nu_H']
    require(cost == total - report['e_minus_r_nu'], 'Objective mismatch')
    if ex_r_n is not ABSENT:
        c = total - ex_r_n
        report.update(ex_r_n=ex_r_n, C_from_ex=c, slack=cost - c)
    if cover_blocks is not ABSENT:
        size = len(cover)
        delta = cost - size
        # ex_upper_from_cover refers to the upper bound on C, not on ex.
        report.update(cover_size=size, cover_slack=delta, Delta_from_cover=delta,
                      ex_bound_direction='lower',
                      ex_lower_from_cover=total - size, ex_upper_from_cover=total - size)
        if ex_r_n is not ABSENT:
            report['consistent_with_cover'] = c <= size
    report['certified_by_cover'] = cover_blocks is not ABSENT and report['cover_slack'] >= 0
    report['violates_erdos_719'] = report.get('slack', 0) < 0 or report.get('cover_slack', 0) < 0
    return report


def check_codes():
    seeds = ('01235', '01269', '01278', '01347', '01368', '01579')
    witt = {frozenset((int(v) + i) % 11 for v in seed) for seed in seeds for i in range(11)}
    derived = {b - {10} for b in witt if 10 in b}
    extended = {b | {11} for b in witt} | {frozenset(range(11)) - b for b in witt}
    xor = {frozenset((a, b, c, d)) for a, b, c, d in combinations(range(8), 4)
           if a ^ b ^ c ^ d == 0}
    header, data = (DATA / 'orbit15.txt').read_text().strip().split('[', 1)
    starters = family(literal_eval('[' + data), 15, 7, 'starter')
    require(header.split() == '15 7 13 3 507'.split() and len(starters) == 17, 'Orbit header')
    orbits = [{frozenset((a * x + b) % 13 if x < 13 else x for x in s)
               for a in (1, 3, 9) for b in range(13)} for s in starters]
    require(sorted(map(len, orbits)) == [13] * 6 + [39] * 11, 'Orbit lengths')
    densities = {}
    sizes = []
    for n, w, words, size, rho in (
        (8, 4, xor, 14, 5), (9, 4, {b for b in derived if 9 not in b}, 18, 7),
        (10, 4, derived, 30, 7), (10, 5, {b for b in witt if 10 not in b}, 36, 7),
        (11, 5, witt, 66, 7), (12, 6, extended, 132, 7),
        (15, 7, set.union(*orbits), 507, Fraction(165, 13))
    ):
        for weight, code in ((w, words), (n - w, {frozenset(range(n)) - b for b in words})):
            blocks = family(code, n, weight, 'codeword')
            require(len(blocks) == size and len(shadow(blocks)) == size * weight,
                    f'Code size or distance at {n}, {weight}')
            require(Fraction(comb(n, weight), size) == rho, 'Code density')
            densities[n - weight - 1, n] = rho
        if n in (8, 11, 12) or (n, w) == (10, 4):
            require(shadow(words) == set(subsets(range(n), w - 1)), 'Steiner coverage')
        sizes.append(len(words))
    return densities, sizes


def packing_types(previous):
    """Classify extensions by point incidence columns up to block permutation."""
    seen = {}
    for packing in previous:
        m = len(set().union(*packing))
        for z in range(min(4, 10 - m) + 1):
            for old in combinations(range(m), 4 - z):
                block = frozenset(old + tuple(range(m, m + z)))
                if any(len(block & a) >= 3 for a in packing):
                    continue
                new = packing + (block,)
                # Delete a block of least degree profile for the reverse step.
                degrees = Counter(v for b in new for v in b)
                profiles = [sorted(degrees[v] for v in b) for b in new]
                if profiles[-1] != min(profiles):
                    continue

                def columns(order):
                    cols = [0] * 10
                    for i, b in enumerate(order):
                        for v in b:
                            cols[v] |= 1 << i
                    return sorted(cols)
                key = tuple(min(map(columns, permutations(new))))
                seen[key] = new
    return list(seen.values())


def ten_point_check():
    """Exclude a smallest failure using neighborhood deletion and packing exchanges."""
    layer = set(subsets(range(10), 4))
    stars = {f: {a for a in layer if f <= a} for f in subsets(range(10), 3)}
    rows = {a: [stars[a - {v}] for v in a] for a in layer}
    near = {a: set.union(*rows[a]) - {a} for a in layer}

    def removable(a, allowed):
        singles = set()
        for row in rows[a]:
            others = (allowed & row) - {a}
            if not others:
                return True
            if len(others) == 1:
                b = others.pop()
                if near[b] & singles:
                    return True
                singles.add(b)
        return False

    def covered(family, budget):
        if len(family) <= budget:
            return True
        if len(family) > 7 * budget:
            return False
        a = min(family, key=lambda x: len(near[x] & family))
        options = sorted((family & row for row in rows[a]), key=len, reverse=True)
        return any(covered(family - hit, budget - 1) for hit in options)

    def score(packing):
        return sum(len(a & b) for a, b in combinations(packing, 2))

    def close(packing):
        p = set(packing)
        t = len(p)
        optimum = score(p)
        hit = {a: p & near[a] for a in layer - p}

        def improves(add, drop):
            return len(add) > len(drop) or (
                len(add) == len(drop) and score((p - drop) | add) > optimum)

        def branch(allowed):
            # In a smallest counterexample no closed neighborhood costs <= 3.
            while len(allowed) > 5 * t:
                remove = {a for a in allowed if removable(a, allowed)}
                if not remove:
                    break
                if remove & p:
                    return
                allowed -= remove
            if len(allowed) <= 5 * t:
                return
            bad = {a: set() for a in allowed - p}
            for a, b in combinations(bad, 2):
                if b not in near[a] and improves({a, b}, hit[a] | hit[b]):
                    bad[a].add(b)
                    bad[b].add(a)
            x = max(bad, key=lambda a: len(bad[a]))
            if bad[x]:
                branch(allowed - {x})
                branch(allowed - bad[x])
            else:
                require(covered(allowed, 3 * t), 'Unresolved packing')
        branch(p | {a for a in hit if not improves({a}, hit[a])})

    types = [()]
    counts = []
    for expected in (1, 3, 13, 73, 575):
        types = packing_types(types)
        require(len(types) == expected, 'Packing type count')
        counts.append(len(types))
        for packing in types:
            close(packing)
    return counts


def threshold(r, length):
    residual = sum((1 + Fraction(i * (r + 1), 2)) / (i * (i + 1))
                   for i in range(2, length))
    return length * (r - Fraction(1, 2) - residual)


def check_arithmetic(densities):
    for r in range(2, 31):
        for length, (a, b, d) in enumerate(((5, 5, 2), (17, 25, 6), (73, 143, 24),
                                            (63, 157, 20), (127, 393, 40)), 3):
            require(threshold(r, length) == Fraction(a * r - b, d), 'Grouping threshold')
        if r % 2:
            s = r + 2
            require(6 * ((s + 1) // 2) - 2 * s > r + 4, 'Odd parity control')
        else:
            for alpha in range(1, 61):
                for s in range(1, (r + 2) * alpha + 1):
                    require(6 * ((s + 1) // 2) - 2 * s <= (r + 4) * alpha, 'Parity')
    table = {}
    for r, n in enumerate((8, 9, 12, 15, 15, 19, 21, 25, 27, 31, 33, 37, 39, 43), 3):
        best = max(threshold(r, length) + (0 if r % 2 else Fraction(length, 6))
                   for length in range(3, r + 3))
        require(densities.get((r, n), n) <= max(2 * r - 1, best), 'Sufficient order')
        if r >= 7:
            require(int(best) == n, 'Rounded order')
        table[r] = n
    for r, n, c in CASES:
        rho = densities[r, n]
        if rho <= 2 * r - 1 and (r, n) != (4, 10):
            continue
        start = {(3, 9): 4, (3, 10): 6, (4, 10): 3}[r, n]
        for t in range(start, (c - 1) // r + 1):
            for m in range(c - r * t):
                lower = comb(n, r + 1) - (n - r) * m
                if r == 3:
                    lower += Fraction(3 * m - comb(n, 2), 2)
                require(lower > rho * t, 'Excess bound')
    return table


def check_schonheim():
    # Eleven 4-blocks force a point of degree <= 6. Its link covers all
    # pairs on six points, so each point of the link has degree >= 3.
    triples = list(subsets(range(6), 3))
    pairs = set(subsets(range(6), 2))
    tails = [shadow(blocks) for blocks in combinations(subsets(range(6), 4), 5)]
    for link in combinations(triples, 6):
        if shadow(link) == pairs:
            need = set(triples) - set(link)
            require(not any(need <= tail for tail in tails), '11-block cover found')
    eight = validate_cover(read_json(DATA / 'cover3_8.json'), 8, 5)
    link = validate_cover(([v - 1 for v in b if v] for b in eight if 0 in b), 7, 4)
    require(len(link) == 12, 'Seven-point upper witness')

    def lift(n, k, lower):
        return (n * lower + k - 1) // k

    c8 = lift(8, 5, 12)
    c9 = lift(9, 6, c8)
    c10 = lift(10, 6, 30)  # Requires the separate C(9,5,4) >= 30 input.
    require((c8, c9, c10) == (20, 30, 50), 'Schönheim recursion')
    return dict(C743=12, lower854=c8, lower965=c9, lower1065_if_C954_ge_30=c10)


def check_bank():
    groups = read_json(DATA / 'groups.json')
    counts = []
    for r, n, _ in CASES + ((6, 12, None),):
        k = n - r
        triples = groups[f'{r}_{n}']
        seen = set()
        for triple in triples:
            members = family(triple, n, k - 1, 'group member')
            require(len(members) == 3 and len(frozenset.union(*members)) == k
                    and seen.isdisjoint(members), 'Invalid group')
            seen.update(members)
        require(len(triples) == comb(n, k - 1) // 3, 'Incomplete groups')
        counts.append(len(triples))
    require(counts == [23, 42, 42, 70, 70, 84, 264], 'Group counts')
    sa = []
    witnesses = 0
    for r, n, c in CASES:
        suffix = f'{r}_{n}.json'
        path = DATA / ('cover' + suffix)
        cover = validate_cover(read_json(path), n, n - r)
        require(len(cover) == c, 'Cover size')
        for tag in ('opt', 'milp', 'sat', 'sa'):
            data = read_json(DATA / 'witnesses' / (tag + suffix))
            require((data['n'], data['r'], data['ex_r_n']) == (n, r, comb(n, r) - c),
                    'Wrong witness parameters')
            row = verify_instance(**data, cover_path=path)
            require(row['certified_by_cover'] and row['cover_slack'] == row['slack'],
                    'Witness failed ' + tag + suffix)
            m, t = row['m_missing'], row['nu_H']
            if tag in ('opt', 'milp'):
                require(row['slack'] == 0, 'Nonzero optimal slack')
            elif tag == 'sat':
                require(t == 1 and m < c, 'SAT slice')
            else:
                require(t > 0, 'Empty SA packing')
                sa.append((m, t, row['cover_slack']))
            witnesses += 1
    require(witnesses == 24, 'Witness count')
    require(sa == [(c - 1, 1, r - 1) for r, n, c in CASES], 'SA data')
    return dict(groups=counts, cover_sizes=[c for r, n, c in CASES], witnesses=witnesses, sa=sa)


def brute_trials():
    rng = random.Random(719)
    trials = 0
    for n in range(3, 7):
        for r in range(2, n):
            layer = list(combinations(range(n), r))
            faces = [set(combinations(q, r)) for q in combinations(range(n), r + 1)]
            for p in (0, .2, .4, .55, .65, .75, .85, .9, .98, 1):
                edges = {e for e in layer if rng.random() < p}
                active = [f for f in faces if f <= edges]

                def brute(start, used):
                    return max([0] + [1 + brute(i + 1, used | active[i])
                                      for i in range(start, len(active)) if not used & active[i]])

                row = verify_instance(n, r, (iter(e) for e in edges), 0)
                require(row['nu_H'] == brute(0, set()), 'Brute-force mismatch')
                trials += 1
    return trials


def rejection_tests():
    invalid = [dict(r=1), dict(r=True), dict(n=False), dict(n=3.0), dict(r=2.0),
               dict(n=2), dict(n=1), dict(n=0), dict(n=4, r=3, edges_r=[[0, 0, 1]])]
    invalid += [dict(edges_r=x) for x in (
        [[False, 1]], [[0, 2.0]], [[-1, 1]], [[0, 3]], [[0]], [[0, 1, 2]],
        [[0, 1], [1, 0]], {0: 1}, [{0: 0, 1: 1}], '01', ['01'], b'01', [b'01'],
        None, 1, [1], [None])]
    invalid += [dict(ex_r_n=x) for x in (False, None, 2.0, -1, 4)]
    invalid += [dict(cover_blocks=x) for x in (
        [], [[3]], [[True]], [[0], [0]], [[0, 1]], None, {}, '0')]
    invalid += [dict(n=4, cover_blocks=[[0, 1]]), dict(cover_blocks=[[0]], ex_r_n=False),
                dict(ex_r_n=ABSENT), dict(cover_blocks=[[0]], cover_path='unused')]
    for override in invalid:
        args = dict(n=3, r=2, edges_r=[], ex_r_n=2)
        args.update(override)
        try:
            verify_instance(**args)
        except ValueError:
            continue
        raise ArithmeticError(f'Accepted invalid input {override}')
    with TemporaryDirectory() as work:
        witness = Path(work) / 'witness.json'
        cover = Path(work) / 'cover.json'
        cmd = [sys.executable, '-B', str(Path(__file__).resolve()), '--check', str(witness)]
        data = dict(n=3, r=2, edges_r=[[0, 1], [0, 2], [1, 2]])

        def run(expected, use_cover):
            witness.write_text(json.dumps(data))
            proc = subprocess.run(cmd + (['--cover', str(cover)] if use_cover else []),
                                  capture_output=True, text=True)
            require(proc.returncode == expected, f'CLI status {proc.returncode}: {proc.stderr}')
            if expected != 1:
                result = json.loads(proc.stdout)
                require(result['violates_erdos_719'] == (expected == 2), 'CLI verdict')
                return result

        run(1, False)
        for malformed in ('{', 'null', '[]', '[[5]]'):
            cover.write_text(malformed)
            run(1, True)
        cover.write_text('[[0]]')
        require(run(0, True)['certified_by_cover'], 'Cover-only test')
        data['ex_r_n'] = 0
        require(run(2, False)['slack'] == -1, 'Deflated ex')
        require(not run(2, True)['consistent_with_cover'], 'Inconsistent ex')
        data['ex_r_n'] = 1
        run(1, True)
        data['ex_r_n'] = 3
        cover.write_text('[[0],[1],[2]]')
        require(run(2, True)['cover_slack'] == -1, 'Inflated ex hid failed cover')
    return len(invalid) + 9


def self_test():
    densities, sizes = check_codes()
    return dict(status='ALL_CHECKS_PASSED', code_sizes=sizes, orbit_six_subsets=sizes[-1] * 7,
                sufficient_orders=check_arithmetic(densities), schonheim=check_schonheim(),
                packing_types=ten_point_check(), brute_force_trials=brute_trials(),
                rejection_controls=rejection_tests(), **check_bank())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check', type=Path)
    mode.add_argument('--self-test', action='store_true')
    parser.add_argument('--cover', type=Path)
    args = parser.parse_args()
    if args.self_test and args.cover:
        parser.error('--cover requires --check')
    try:
        if args.self_test:
            report = self_test()
        else:
            data = read_json(args.check)
            required = {'r', 'n', 'edges_r'}
            if not isinstance(data, dict) or not required <= data.keys() <= required | {'ex_r_n'}:
                raise ValueError('Expected n, r, edges_r and optional ex_r_n')
            report = verify_instance(**data, cover_path=args.cover or ABSENT)
    except ValueError as err:
        print(str(err), file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2))
    if report.get('violates_erdos_719'):
        return 2
    return 0 if report.get('consistent_with_cover', True) else 1


if __name__ == '__main__':
    sys.exit(main())
