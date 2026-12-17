#!/usr/bin/env python3
"""Erdős 719 quadratic bank, Python 3.9+ standard library.

Check {n, r, edges_r, optional ex_r_n} with an optional JSON array of cover
blocks. Each row lists zero-based vertices. A full cover upper-bounds C and
lower-bounds ex. A negative margin (exit 2) fails that comparison, which
alone need not disprove the conjecture. Ex-only checks are conditional.
Exact packing can take exponential time. Self-test reads the frozen data in data/quad/
"""
import argparse
from ast import literal_eval
from collections import Counter, defaultdict
from collections.abc import Mapping
from decimal import Decimal
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement, permutations, product
import json
from math import comb
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

DATA = Path(__file__).resolve().parents[1] / 'data' / 'quad'
ABSENT = object()
CASES = {
    # (r,n): code size, density, full cover size
    (3, 11): (35, F(66, 7), 63), (3, 12): (51, F(165, 17), 84),
    (4, 11): (66, 7, 84), (5, 11): (66, 7, 100),
    (5, 12): (132, 7, 176), (6, 12): (80, F(99, 10), 132),
}


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def read_json(path):
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError('Duplicate JSON key')
        return obj

    try:
        return json.loads(Path(path).read_text(encoding='utf-8'), object_pairs_hook=unique)
    except (OSError, TypeError, RecursionError) as error:
        raise ValueError(f'Cannot read JSON: {error}') from error


def instance(path):
    data = read_json(path)
    keys = {'n', 'r', 'edges_r'}
    if type(data) is not dict or not keys <= data.keys() <= keys | {'ex_r_n'}:
        raise ValueError('Expected n, r, edges_r and optional ex_r_n')
    return data


def mask(vertices):
    return sum(1 << v for v in vertices)


def bits(x):
    return [v for v in range(x.bit_length()) if x >> v & 1]


def weight(x):
    return bin(x).count('1')


def layer(n, size):
    return [mask(row) for row in choose(range(n), size)]


def faces(block):
    return [block ^ (1 << v) for v in bits(block)]


def shadow(blocks):
    return {f for b in blocks for f in faces(b)}


def family(rows, n, size, label):
    def items(value):
        if isinstance(value, (Mapping, str, bytes, bytearray, int)):
            raise ValueError(f'Invalid {label} iterable')
        return iter(value)

    blocks = set()
    try:
        for raw in items(rows):
            row = tuple(items(raw))
            if len(row) != size or any(type(v) is not int or not 0 <= v < n for v in row):
                raise ValueError(f'Expected {size} vertices in range({n}) per {label}')
            block = mask(row)
            if len(set(row)) != size or block in blocks:
                raise ValueError(f'Repeated vertex or duplicate {label}')
            blocks.add(block)
    except TypeError as error:
        raise ValueError(f'Invalid {label} iterable') from error
    return blocks


def validate_cover(rows, n, k):
    blocks = family(rows, n, k, 'cover block')
    if shadow(blocks) != set(layer(n, k - 1)):
        raise ValueError('Incomplete cover')
    return blocks


def graph(blocks, adjacent):
    rows = [0] * len(blocks)
    for i, j in choose(range(len(blocks)), 2):
        if adjacent(blocks[i], blocks[j]):
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return rows


def maximum_packing(conflicts):
    """Exact independent set. Greedy conflict cliques bound every search prefix."""
    best = ()

    def extend(pool, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        order = []
        rest = pool
        bound = 0
        while rest:
            bound += 1
            common = rest
            while common:
                bit = common & -common
                i = bit.bit_length() - 1
                order.append((i, bound))
                rest ^= bit
                common &= rest & conflicts[i]
        for i, upper in reversed(order):
            if len(chosen) + upper <= len(best):
                return
            pool ^= 1 << i
            extend(pool & ~conflicts[i], chosen + (i,))

    extend((1 << len(conflicts)) - 1, ())
    return best


def pack(blocks, r):
    adjacency = graph(blocks, lambda a, b: weight(a & b) == r)
    return [blocks[i] for i in maximum_packing(adjacency)]


def bridge(n, r, edges):
    k = n - r
    universe = (1 << n) - 1
    candidates = {q: set(faces(q)) for q in layer(n, r + 1)}
    cliques = [q for q, fs in candidates.items() if fs <= edges]
    missing = {universe ^ e for e in layer(n, r) if e not in edges}
    holes = sorted(set(layer(n, k - 1)) - shadow(missing))
    index = {u: i for i, u in enumerate(holes)}
    require(set(index) == {universe ^ q for q in cliques}, 'Complement mismatch')
    perm = [index[universe ^ q] for q in cliques]
    primal = graph(cliques, lambda a, b: candidates[a] & candidates[b])
    dual = graph(holes, lambda a, b: weight(a | b) == k)
    for i, row in enumerate(primal):
        require(mask(perm[j] for j in bits(row)) == dual[perm[i]], 'Conflict mismatch')
    packing = [cliques[i] for i in maximum_packing(primal)]
    other = [holes[i] for i in maximum_packing(dual)]
    t = len(packing)
    require(len(other) == t and all(weight(a | b) > k for a, b in choose(other, 2)),
            'Packing mismatch')

    pieces = set(packing) | (edges - shadow(packing))
    partition = Counter(mask(row) for b in pieces for row in choose(bits(b), r))
    require(all(weight(b) in (r, r + 1) for b in pieces) and partition == Counter(edges)
            and len(pieces) == len(edges) - r * t, 'Invalid complete hypergraph decomposition')

    # A separate hole cover constructs H' without assuming an extremal number.
    extensions = set()
    remaining = set(holes)
    while remaining:
        freq = Counter(u | (1 << v) for u in sorted(remaining) for v in bits(universe ^ u))
        block = max(freq, key=freq.get)
        extensions.add(block)
        remaining.difference_update(faces(block))
    deleted = {universe ^ b for b in extensions}
    remainder = edges - deleted
    require(deleted <= edges and set(holes) <= shadow(extensions)
            and not any(fs <= remainder for fs in candidates.values()), "Invalid H'")
    return dict(n=n, r=r, e_H=len(edges), m_missing=len(missing), g=len(cliques),
                nu_primal=t, nu_complement=len(other), nu_H=t, packing=list(map(bits, packing)),
                e_minus_r_nu=len(pieces), hole_cover_size=len(extensions), e_H_prime=len(remainder))


def verify_instance(n, r, edges_r, ex_r_n=ABSENT, *, cover_blocks=ABSENT, cover_path=ABSENT):
    if type(n) is not int or type(r) is not int or not 2 <= r < n:
        raise ValueError('Require integer 2 <= r < n')
    total = comb(n, r)
    if ex_r_n is not ABSENT and (type(ex_r_n) is not int or not 0 <= ex_r_n <= total):
        raise ValueError('Invalid ex_r_n')
    if cover_path is not ABSENT:
        if cover_blocks is not ABSENT:
            raise ValueError('Multiple cover sources')
        cover_blocks = read_json(cover_path)
    if cover_blocks is ABSENT and ex_r_n is ABSENT:
        raise ValueError('Need a cover or ex_r_n')
    edges = family(edges_r, n, r, 'edge')
    if cover_blocks is not ABSENT:
        cover = validate_cover(cover_blocks, n, n - r)
    result = bridge(n, r, edges)
    cost = result['m_missing'] + r * result['nu_primal']
    require(cost == total - result['e_minus_r_nu'], 'Objective mismatch')
    if ex_r_n is not ABSENT:
        result.update(ex_r_n=ex_r_n, C_from_ex=total - ex_r_n, slack=ex_r_n - (total - cost))
    if cover_blocks is not ABSENT:
        size = len(cover)
        delta = cost - size
        # This clique-free lower witness can use edges outside the input H.
        universe = (1 << n) - 1
        lower_graph = set(layer(n, r)) - {universe ^ b for b in cover}
        require(len(lower_graph) == total - size and
                not any(set(faces(q)) <= lower_graph for q in layer(n, r + 1)),
                'Cover did not yield a clique-free lower witness')
        result.update(cover_size=size, cover_slack=delta, Delta_from_cover=delta,
                      ex_bound_direction='lower', ex_lower_from_cover=total - size,
                      consistent_with_cover=ex_r_n is ABSENT or ex_r_n >= total - size)
    result['certified_by_cover'] = cover_blocks is not ABSENT and delta >= 0
    result['violates_erdos_719'] = min(result.get('slack', 0), result.get('cover_slack', 0)) < 0
    return result


def paired_cover(blocks, r, n):
    """Pair Graham–Sloane classes and verify König's cost by independent search."""
    colors = [[] for _ in range(2 * r)]
    for q in blocks:
        colors[sum(bits(q)) % n].append(q)
    cover = set()
    for left, right in zip(colors[::2], colors[1::2]):
        matches = {}

        def augment(a, seen):
            for b in right:
                if b not in seen and weight(a & b) == r:
                    seen.add(b)
                    if b not in matches or augment(matches[b], seen):
                        matches[b] = a
                        return True
            return False

        for a in left:
            augment(a, set())
        pair = left + right
        require(len(pack(pair, r)) == len(pair) - len(matches), 'König identity')
        cover.update(a & b for b, a in matches.items())
        for q in set(pair) - matches.keys() - set(matches.values()):
            cover.add(faces(q)[0])
    return cover


def boundary():
    def cone(r, n):
        return 8 * max(n - 1, 0) <= (r + 1) * (r - 2)

    for r in range(5, 201):
        h = r + 1
        require(F(2, h - 3) <= F(4, h) and F(4, h)**3 <= F(8, h * (h - 3)),
                'Survival bound')
        require(cone(r, 3 * r) == (r >= 25), 'Linear crossover')
        endpoint = r * Decimal(r).ln()
        require(cone(r, endpoint) == (r >= 28) and cone(r, int(endpoint)) == (r >= 27),
                'Real or floored log crossover')
    require(not cone(24, 72) and not cone(27, 89) and cone(27, 88), 'Endpoint controls')

    families = graphs = 0
    for r in range(2, 8):
        for n in range(r + 3):
            layer_q = layer(n, r + 1)
            for x in range(1 << len(layer_q)):
                blocks = [layer_q[i] for i in bits(x)]
                t = len(pack(blocks, r))
                hit = paired_cover(blocks, r, n)
                require(t == int(bool(blocks)) and len(hit) <= r * t
                        and all(hit.intersection(faces(q)) for q in blocks), 'Boundary cover')
                families += 1
    for n in (4, 5):
        pairs = layer(n, 2)
        for x in range(1 << len(pairs)):
            edges = {pairs[i] for i in bits(x)}
            row = bridge(n, 2, edges)
            require(row['e_minus_r_nu'] <= n * n // 4, 'Mantel bound')
            triangles = [q for q in layer(n, 3) if set(faces(q)) <= edges]
            if n == 4:
                hit = paired_cover(triangles, 2, n)
            else:
                hit = next(set(s) for j in range(2 * row['nu_H'] + 1) for s in choose(edges, j)
                           if all(set(s).intersection(faces(q)) for q in triangles))
            require(hit <= edges and len(hit) <= 2 * row['nu_H']
                    and all(hit.intersection(faces(q)) for q in triangles), 'Triangle cover')
            graphs += 1
    require((families, graphs) == (1053, 1088), 'Boundary counts')
    return dict(boundary_families=families, graph_instances=graphs,
                first_r_through_200=dict(three_r=25, real_r_log_r=28, floor_r_log_r=27))


def designs():
    witt = {mask((int(v) + i) % 11 for v in seed) for i in range(11)
            for seed in '01235 01269 01278 01347 01368 01579'.split()}
    complements = {2047 ^ b for b in witt}
    extended = complements | {2048 | b for b in witt}
    codes = {(4, 11): witt, (5, 11): complements, (5, 12): extended}
    for n, line in zip((11, 12), (DATA / 'codes.txt').read_text().splitlines()):
        head = f'{n} 4 {[3] * (n // 3)} 1 {CASES[3, n][0]} '
        require(line.startswith(head), 'Starter header')
        starters = family(literal_eval(line[len(head):]), n, 4, 'starter')
        codes[3, n] = {mask(v - v % 3 + (v + i) % 3 if v < n - n % 3 else v
                            for v in bits(b)) for b in starters for i in range(3)}
    lines = (DATA / 'weight5.txt').read_text().splitlines()
    words = ''.join(lines[2:])
    require(lines[:2] == ['$BASE=16', '$N=12'] and len(words) == 240, 'Weight-five data')
    codes[6, 12] = {4095 ^ int(words[i:i+3], 16) for i in range(0, 240, 3)}

    def cyclic(triple):
        a, b, c = (v // 4 for v in triple)
        return a < b < c or (a == b and c == (b + 1) % 3) or (b == c and a == (b + 1) % 3)

    covers = {(3, 11): validate_cover(read_json(DATA / 'cover3_11.json'), 11, 8),
              (3, 12): {4095 ^ mask(t) for t in choose(range(12), 3) if not cyclic(t)},
              (6, 12): extended}
    for case, name in [((4, 11), 't84'), ((5, 11), 't100'), ((5, 12), 't176b')]:
        raw = list(map(int, (DATA / (name + '.txt')).read_text().splitlines()[-1].split()))
        require(len(raw) == len(set(raw)) and min(raw) > 0, 'Tabu masks')
        covers[case] = set(raw)
    for (r, n), (size, rho, c) in CASES.items():
        code = codes[r, n]
        require(code <= set(layer(n, r + 1)) and len(code) == size
                and len(shadow(code)) == (r + 1) * size
                and F(comb(n, r + 1), size) == rho, f'Code failure at {r},{n}')
        blocks = covers[r, n]
        require(len(blocks) == c and validate_cover(map(bits, blocks), n, n - r) == blocks,
                f'Cover failure at {r},{n}')
    # Check log coverage only. The SAT exclusion and ARS bounds are external inputs.
    log = (DATA / 'c311.txt').read_text().splitlines()
    require(log[-21:] == [f'UNSAT 11 8 62 {i} 20' for i in range(1, 21)] + ['SAT 11 8 63'],
            'Incomplete link log')
    require((12 * 63 + 8) // 9 == len(covers[3, 12]) and
            comb(12, 5) == 6 * len(covers[6, 12]), 'Link or incidence bound')
    return codes, covers


def pure_samples(rng, r, n, code):
    """Regenerate the recorded families in order, preserving the subsequent primal draws."""
    all_q = layer(n, r + 1)
    top = [q for q in all_q if q < 1 << (r + 2)]
    lines = {mask((i, j, i ^ j)) >> 1 for i, j in choose(range(1, 8), 2)}
    yield top
    yield sorted(code)
    yield [q for q in all_q if not q & (q >> 1)][:30]
    yield [q for q in all_q if q >> 7 == (1 << (r - 2)) - 1 and q & 127 in lines]
    for k in range(1, 13):
        yield rng.sample(all_q, 2 * k)
        yield sorted({q for z in rng.sample(all_q, k)
                      for q in rng.sample([u for u in all_q if weight(u & z) == r], 4)})
        yield sorted({q for f in rng.sample(sorted(layer(n, r)), k) for q in all_q if q & f == f})


def check_samples(codes, covers):
    rng = random.Random(71903)
    stats = []
    paths = set()
    counts = []
    zero = 0
    for (r, n), (_, _, c) in CASES.items():
        count = 0
        for blocks in pure_samples(rng, r, n, codes[r, n]):
            if not blocks:
                continue
            greedy = []
            for q in blocks:
                if all(weight(q & p) < r for p in greedy):
                    greedy.append(q)
            left = set(blocks)
            cost = 0
            while left:
                freq = Counter(f for q in sorted(left) for f in faces(q))
                face = max(freq, key=freq.get)
                left = {q for q in left if q & face != face}
                cost += 1
            if cost > 3 * len(greedy):
                t = len(pack(blocks, r))
                top = set(blocks) == set(layer(r + 2, r + 1))
                require(cost <= 3 * t or (top and t == 1 and cost == (r + 3) // 2), 'Pure sample')
            count += 1
        counts.append(count)

        full = covers[r, n]
        outside = sorted(set(layer(n, n - r)) - full)
        edges = set(layer(n, r))
        for k in range(13):
            missing = full - set(rng.sample(sorted(full), k))
            missing.update(rng.sample(outside, k // 3))
            active = edges - {((1 << n) - 1) ^ b for b in missing}
            data = dict(n=n, r=r, edges_r=list(map(bits, sorted(active))), ex_r_n=len(edges) - c)
            if k in (0, 1, 12):
                path = DATA / 'witnesses' / f'H{r}_{n}_{k}.json'
                paths.add(path)
                saved = instance(path)
                require(saved == data, f'Witness mismatch {path.name}')
                data = saved
            row = verify_instance(**data, cover_blocks=map(bits, full))
            require(row['certified_by_cover'] and row['consistent_with_cover']
                    and row['cover_slack'] == row['slack'] >= 0
                    and not row['violates_erdos_719'], 'Sample slack')
            if k == 0:
                require(row['cover_slack'] == row['nu_H'] == row['g'] == 0, 'Base design')
                zero += 1
            stats.append([r, n, k, row['m_missing'], row['g'], row['nu_H'], row['slack']])
    recorded = read_json(DATA / 'instances.json')
    require(len(stats) == 78 and recorded == stats and
            all(type(value) is int for row in recorded for value in row), 'Primal replay')
    require(paths == set((DATA / 'witnesses').glob('H*.json')) and len(paths) == 18
            and counts == [40] * 5 + [39], 'Sample counts')
    return dict(cases_r_n=list(CASES), pure_samples=sum(counts), primal_samples=len(stats), witnesses=len(paths),
                zero_cover_slack=zero, code_sizes=[len(codes[k]) for k in CASES],
                rho=[str(v[1]) for v in CASES.values()], cover_sizes=[len(covers[k]) for k in CASES],
                schonheim_if_C1187_ge_63=84, counting_C1265=132,
                external_ARS_lower={'4,11': 84, '5,11': 96, '5,12': 165})


@lru_cache(None)
def tied_orders(groups):
    return [sum(parts, ()) for parts in product(*(permutations(g) for g in groups))]


def extend_types(previous, points):
    """Delete a least-profile block in reverse. New points have consecutive labels."""
    representatives = {}
    for packing in previous:
        used = max((b.bit_length() for b in packing), default=0)
        degrees = [0] * 12
        for b in packing:
            for v in points[b]:
                degrees[v] += 1
        for fresh in range(min(4, 12 - used) + 1):
            high = ((1 << fresh) - 1) << used
            for old in choose(range(used), 4 - fresh):
                block = high | mask(old)
                if any(weight(block & b) > 2 for b in packing):
                    continue
                new = packing + (block,)
                deg = degrees.copy()
                for v in points[block]:
                    deg[v] += 1
                profiles = [tuple(sorted(deg[v] for v in points[b])) for b in new]
                if profiles[-1] != min(profiles):
                    continue
                groups = tuple(tuple(i for i, p in enumerate(profiles) if p == key)
                               for key in sorted(set(profiles)))

                def incidence(order):
                    columns = [0] * 12
                    for j, i in enumerate(order):
                        for v in points[new[i]]:
                            columns[v] |= 1 << j
                    return tuple(sorted(columns))

                key = min(map(incidence, tied_orders(groups)))
                representatives[key] = new
    return list(representatives.values())


def packing_replay():
    """Exclude a minimal failure with a maximum packing of maximal pair overlap."""
    points = {b: bits(b) for b in layer(12, 4)}
    stars = defaultdict(set)
    for b in points:
        for f in faces(b):
            stars[f].add(b)
    rows = {b: [stars[f] for f in faces(b)] for b in points}
    near = {b: set.union(*rows[b]) - {b} for b in points}
    sizes = [weight(x) for x in range(4096)]

    def removable(a, allowed):
        unique = set()
        for row in rows[a]:
            options = row & allowed
            if len(options) == 1:
                return True
            if len(options) == 2:
                b = (options - {a}).pop()
                if unique & near[b]:
                    return True
                unique.add(b)
        return False

    def covered(allowed, budget):
        if len(allowed) <= budget:
            return True
        if len(allowed) > 9 * budget:
            return False
        pivot = min(allowed, key=lambda a: len(near[a] & allowed))
        choices = sorted((row & allowed for row in rows[pivot]), key=len, reverse=True)
        return any(covered(allowed - hit, budget - 1) for hit in choices
                   if len(hit) > 1 or len(choices[0]) == 1)

    def close(packing):
        t = len(packing)
        hit = defaultdict(set)
        for b in packing:
            for a in near[b]:
                hit[a].add(b)

        def improves(add, drop):
            if len(add) != len(drop):
                return len(add) > len(drop)
            kept = packing - drop

            def contribution(group):
                return (sum(sizes[a & b] for a in group for b in kept)
                        + sum(sizes[a & b] for a, b in choose(group, 2)))

            return contribution(add) > contribution(drop)

        def branch(allowed):
            # A removable closed neighborhood costs three. At <= 5t, maximal
            # pairing costs <= (5t+t)/2 on any actual family of packing size t.
            while len(allowed) > 5 * t:
                gone = {a for a in allowed if removable(a, allowed)}
                if not gone:
                    break
                if gone & packing:
                    return
                allowed -= gone
            if len(allowed) <= 5 * t:
                return
            forbidden = defaultdict(set)
            for a, b in choose(allowed - packing, 2):
                if b not in near[a] and improves((a, b), hit[a] | hit[b]):
                    forbidden[a].add(b)
                    forbidden[b].add(a)
            if forbidden:
                pivot = max(forbidden, key=lambda a: len(forbidden[a]))
                branch(allowed - {pivot})
                branch(allowed - forbidden[pivot])
            else:
                require(covered(allowed, 3 * t), f'Unresolved packing {packing}')

        branch(packing | {a for a, drop in hit.items() if not improves((a,), drop)})

    types = [()]
    counts = []
    for expected in (1, 3, 15, 112, 1477, 32660):
        types = extend_types(types, points)
        require(len(types) == expected, f'Packing types: {len(types)} vs {expected}')
        for packing in types:
            close(set(packing))
        counts.append(len(types))
    return counts


TRIPLES = list(choose(range(6), 3))
INDEX = {t: i for i, t in enumerate(TRIPLES)}
SLOPES = (22, 24, 26, 28, 30)


def bit_index(vertices):
    return INDEX[tuple(sorted(vertices))]


def orbit_masks():
    """Cover every labeled mask under S6, taking the least in each orbit."""
    actions = [[1 << bit_index(p[v] for v in t) for t in TRIPLES]
               for p in permutations(range(6))]
    seen = bytearray(1 << 20)
    for b in range(len(seen)):
        if not seen[b]:
            ones = bits(b)
            for action in actions:
                seen[sum(action[i] for i in ones)] = 1
            yield b
    require(all(seen), 'Orbit coverage')


@lru_cache(None)
def root_orders(k):
    orders = []
    for root in choose(range(6), k):
        outside = sorted(set(range(6)) - set(root))
        labels = []
        for p in permutations(root):
            inner = [bit_index(t) for t in choose(p, 3)]
            links = [[bit_index(pair + (v,)) for pair in choose(p, 2)] for v in outside]
            labels.append((inner, links))
        orders.append(labels)
    return orders


def patterns(b):
    def project(indices):
        return sum(((b >> j) & 1) << i for i, j in enumerate(indices))

    flags = defaultdict(list)
    for k in (2, 3, 4):
        for labels in root_orders(k):
            by_label = [(project(inner), links) for inner, links in labels]
            low = min(value for value, _ in by_label)
            tied = [links for value, links in by_label if value == low]
            flags[k, low].append(tuple(min(map(project, col)) for col in zip(*tied)))
    return flags


def pair_tags(b):
    """Count ordered pairs of outside pairs by union size and both tags."""
    def bit(i, j, k):
        return (b >> bit_index((i, j, k))) & 1

    counts = Counter()
    for a, c in choose(range(6), 2):
        tags = []
        for i, j in choose(sorted(set(range(6)) - {a, c}), 2):
            tag = 3 * (bit(i, j, a) + bit(i, j, c)) + bit(a, c, i) + bit(a, c, j)
            tags.append(((1 << i) | (1 << j), tag))
        for p, u in tags:
            for q, v in tags:
                counts[weight(p | q), u, v] += 1
    return counts


def charge_bound(n, slope):
    def charge(row):
        d = sum(row)
        cross = 2 * sum(a * b - min(a, b) for a, b in choose(row, 2))
        return (slope - d) * (d + 1) - cross

    return max(map(charge, combinations_with_replacement(range(n - 3), 4)))


def gram(rows, size):
    require(len(rows) == size and all(len(row) == size and all(type(x) is int for x in row)
                                      for row in rows), 'Invalid Gram factor')
    cols = list(zip(*rows))
    return [[sum(a * b for a, b in zip(u, v)) for v in cols] for u in cols]


def certify(n, target, samples, names, bounds):
    filename = f'proof{n}_{target}.json'
    proof = read_json(DATA / filename)
    require(set(proof) == {'n', 'm', 'int', 'weights', 'mu', 'eta', 'psd'}
            and (proof['n'], proof['m']) == (n, target), 'Certificate header')
    weights, coeff = proof['weights'], proof['int']
    mu, eta = proof['mu'], proof['eta']
    require(len(weights) == 6 and len(coeff) == n - 2
            and all(type(x) is int for x in weights + coeff + [mu, eta, proof['n'], proof['m']])
            and min(weights + coeff) >= 0 and sum(weights) > 0, 'Invalid multipliers')
    dimensions = {str(key): len(tags) for key, tags in names.items()}
    dimensions['extra'] = 9
    require(proof['psd'].keys() == dimensions.keys(), 'Gram keys')
    matrices = {key: gram(proof['psd'][key], size) for key, size in dimensions.items()}
    terms = [F(w, b) for w, b in zip(weights[1:], bounds)]
    gcoef = F(weights[0], CASES[3, n][1]) + sum(a * c for a, c in zip(SLOPES, terms))
    dcoef = sum(terms)
    # Clearing denominators by 12 is exact for all three union sizes.
    scale = {j: F(12 * comb(n - 2, j), comb(4, j)) for j in (2, 3, 4)}
    require(all(x.denominator == 1 for x in scale.values()), 'Union scaling')
    scale = {j: int(x) for j, x in scale.items()}

    def evaluate(b, flags, extra):
        missing = [mask(TRIPLES[i]) for i in bits(b)]
        m = F(len(missing) * comb(n, 3), 20)
        pairs = sum(F(2 * comb(n, 6), comb(n - 6 + j, j)) for u, v in choose(missing, 2)
                    for j in [weight(u & v)])
        g = F(len(flags.get((4, 0), ())) * comb(n, 4), 15)
        ordered = sum(2 * comb(row.count(0), 2) for row in flags.get((3, 0), ()))
        d = F(ordered * comb(n, 3) * (n - 3) * (n - 4), 120)
        value = gcoef * g - dcoef * d + mu * m + eta * pairs
        square = 0
        for key, rows in flags.items():
            size = n - key[0]
            matrix = matrices[str(key)]
            for row in rows:
                tags = [names[key][i] for i in row]
                square += sum((size - 1) * matrix[i][j] + matrix[i][i]
                              for i, j in permutations(tags, 2))
                if key[0] == 2:
                    e = tags.count(1)
                    first = 3 * e
                    second = (size - 1) * e * (e - 1) + first
                    # Stored coefficients estimate 12*((degree-i)^2+i).
                    value -= sum(w * (size * (second - 2 * i * first) + 12 * i * (i + 1))
                                 for i, w in enumerate(coeff))
        tail = sum(cnt * scale[j] * matrices['extra'][u][v] for (j, u, v), cnt in extra.items())
        return (value - F(12 * square + tail, 12 * 10**8)) / sum(weights)

    base, argmin = min((evaluate(b, flags, extra), b) for b, flags, extra in samples)
    require(argmin == 0, 'Minimum mask')
    log = [f'{filename} minimum at mask {argmin} constant {base}']
    lower = []
    for t in range(7, 11 if n == 11 else 14):
        m = CASES[3, n][2] - 1 - 3 * t
        bound = base - F(mu * m + eta * m * (m - 1), sum(weights))
        lower.append(bound)
        log.append(f't {t} m {m} lower x 10000 floored {bound * 10000 // 1}')
    return log, lower


def flag_replay():
    samples = [(b, patterns(b), pair_tags(b)) for b in orbit_masks()]
    require(len(samples) == 2136, 'Six-point masks')
    labels = defaultdict(set)
    for _, flags, _ in samples:
        for key, rows in flags.items():
            for row in rows:
                labels[key].update(row)
    names = {key: {x: i for i, x in enumerate(sorted(tags))} for key, tags in labels.items()}
    transcript = []
    best = {}
    excess = {}
    for n, targets, expected in [(11, (38, 41), [120, 136, 152, 168, 186]),
                                  (12, (50, 59), [126, 144, 162, 180, 198])]:
        bounds = [charge_bound(n, a) for a in SLOPES]
        require(bounds == expected, 'Degree charge maxima')
        results = []
        for target in targets:
            log, lower = certify(n, target, samples, names, bounds)
            transcript.extend(log)
            results.append(lower)
        maxima = list(map(max, zip(*results)))
        require(all(x > t for t, x in enumerate(maxima, 7)), 'Unclosed flag bound')
        best[n] = [x * 10000 // 1 for x in maxima]

        # For t beyond the last nonempty range, m+3t >= c automatically.
        _, rho, c = CASES[3, n]
        pairs = comb(n, 2)
        count = 0
        for t in range(7 + len(maxima), (c - 1) // 3 + 1):
            for m in range(c - 3 * t):
                a, b = divmod(3 * m, pairs)
                low = 2 * (comb(n, 4) - (n - 3) * m) + pairs * comb(a, 2) + a * b
                require(low > 2 * rho * t, f'Pair excess {n},{t},{m}')
                count += 1
        excess[n] = count
    log = (DATA / 'checks.txt').read_text().splitlines()
    require(log[log.index(transcript[0]):] == transcript + ['large packing arithmetic passed'],
            'Exact constants or individual bounds differ from checks.txt')
    return dict(flag_masks=len(samples), certificates=4, lower_x10000_from_t7=best,
                pair_excess_cases=excess)


def brute_trials():
    rng = random.Random(719)
    count = 0
    for n in range(3, 7):
        for r in range(2, n):
            all_edges = list(choose(range(n), r))
            possible = [set(choose(q, r)) for q in choose(range(n), r + 1)]
            for p in (0, .2, .4, .55, .65, .75, .85, .9, .98, 1):
                edges = {e for e in all_edges if rng.random() < p}
                active = [fs for fs in possible if fs <= edges]

                def brute(start, used):
                    return max((1 + brute(i + 1, used | active[i])
                                for i in range(start, len(active)) if used.isdisjoint(active[i])),
                               default=0)

                report = verify_instance(n, r, (iter(e) for e in edges), len(all_edges))
                require(report['nu_H'] == brute(0, set()), 'Brute-force mismatch')
                count += 1
    return count


def controls():
    invalid = [dict(n=x) for x in (True, 3.0, 0, 1, 2, '3')]
    invalid += [dict(r=x) for x in (False, 2.0, 1, 3, 4)]
    invalid += [dict(ex_r_n=x) for x in (True, None, 1.0, -1, 4, ABSENT)]
    for key in ('edges_r', 'cover_blocks'):
        for x in (True, {}, '01', bytes([0, 1]), bytearray([0, 1]), 1, None, 2.0):
            invalid.extend([{key: x}, {key: [x]}])
    invalid += [dict(edges_r=x) for x in ([[0, 1], [1, 0]], [[0, 0]], [[True, 0]],
                                          [[1, 2.0]], [[0]], [[0, 1, 2]], [[-1, 1]], [[0, 3]],
                                          [{0: 1, 1: 0}])]
    invalid += [dict(cover_blocks=x) for x in ([], [[0], [0]], [[1, 2]], [[False]], [[3]], [[-1]])]
    invalid += [dict(n=4, r=3, edges_r=[[0, 0, 1]]), dict(n=4, cover_blocks=[[0, 1]]),
                dict(n=4, cover_blocks=[[0, 1], [2, 3], [1, 0]]),
                dict(n=4, cover_blocks=[[0, 1], [2, 3], [0, 0]]),
                dict(cover_blocks=[[0]], cover_path='unused')]
    for override in invalid:
        args = dict(n=3, r=2, edges_r=[], ex_r_n=2)
        args.update(override)
        try:
            verify_instance(**args)
        except ValueError:
            continue
        raise ArithmeticError(f'Accepted invalid input {override}')

    statuses = Counter()
    with TemporaryDirectory(dir='/tmp') as tmp:
        path = Path(tmp) / 'instance.json'
        cover = Path(tmp) / 'cover.json'
        command = [sys.executable, '-B', str(Path(__file__).resolve()), '--check', str(path)]
        base = dict(n=3, r=2, edges_r=[[0, 1], [0, 2], [1, 2]])

        def run(code, data, blocks=ABSENT):
            path.write_text(data if isinstance(data, str) else json.dumps(data))
            cmd = command.copy()
            if blocks is not ABSENT:
                cover.write_text(blocks)
                cmd.extend(['--cover', str(cover)])
            result = subprocess.run(cmd, text=True, capture_output=True)
            require(result.returncode == code and 'Traceback' not in result.stderr,
                    f'CLI expected {code}, got {result.returncode}: {result.stderr}')
            statuses[code] += 1
            if result.stdout:
                row = json.loads(result.stdout)
                require(row['violates_erdos_719'] == (code == 2), 'CLI verdict')
                return row
            require(code == 1 and result.stderr, 'Missing CLI output')

        for bad in ('{', 'null', '[]', '{}', base, dict(base, extra=0, ex_r_n=2),
                    '{"n":3,"r":2,"n":3,"edges_r":[],"ex_r_n":2}',
                    dict(base, edges_r=[{0: 1, 1: 0}], ex_r_n=2), dict(base, ex_r_n=True)):
            run(1, bad)
        for malformed in ('{', 'null', '{}', '[]', '[[3]]', '[[0],[0]]', '[[0,1]]'):
            run(1, base, malformed)
        row = run(0, base, '[[0]]')
        require(row['certified_by_cover'] and row['consistent_with_cover']
                and row['ex_bound_direction'] == 'lower' and row['ex_lower_from_cover'] == 2
                and row['Delta_from_cover'] == row['cover_slack'] == 1, 'Cover only')
        require(not run(0, dict(base, ex_r_n=2))['certified_by_cover'], 'Conditional pass')
        require(run(2, dict(base, ex_r_n=0))['slack'] == -1, 'Deflated ex')
        row = run(2, dict(base, ex_r_n=0), '[[0]]')
        require(row['certified_by_cover'] and not row['consistent_with_cover'], 'Violation priority')
        require(not run(1, dict(base, ex_r_n=1), '[[0]]')['consistent_with_cover'], 'Inconsistent ex')
        for data in (base, dict(base, ex_r_n=3)):
            row = run(2, data, '[[0],[1],[2]]')
            require(row['cover_slack'] == -1 and not row['certified_by_cover'], 'Oversized cover')
    return dict(rejection_controls=len(invalid) + statuses[1] + statuses[2],
                malformed_api=len(invalid), cli_exit_counts=dict(statuses))


def self_test():
    report = boundary()
    report.update(check_samples(*designs()))
    report.update(brute_force_trials=brute_trials(), **controls())
    report.update(flag_replay())
    report.update(packing_types=packing_replay(), status='ALL_CHECKS_PASSED')
    return report


class Parser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(1, f'{self.prog}: {message}\n')


def main():
    parser = Parser(description=__doc__, allow_abbrev=False)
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
            report = verify_instance(**instance(args.check), cover_path=args.cover or ABSENT)
    except (ValueError, ArithmeticError) as error:
        print(str(error), file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2))
    if report.get('violates_erdos_719'):
        return 2
    return 0 if report.get('consistent_with_cover', True) else 1


if __name__ == '__main__':
    sys.exit(main())
