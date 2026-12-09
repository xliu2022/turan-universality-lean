#!/usr/bin/env python3
"""Finite semantics tests for V5 private-partner endpoint cloning.

Not a Lean proof.  Exercises actual finite edge sets, positive edge cleaning,
marked endpoint witnesses, and the necessity of selecting an endpoint with
an ALL-POSITIVE incident inner edge.  Deterministic seed.
"""
from itertools import combinations, product
from fractions import Fraction
from random import Random

rng = Random(20261209)


def positive_endpoint_edges(J, x):
    return {v for e in J for v in e if all(x[w] > 0 for w in e)}


def ishom(P, G, f):
    return all(len({f[v] for v in e}) == 3 and frozenset(f[v] for v in e) in G for e in P)


def mixed_witness(P, marked, G, J, x, n_vertices, n_pattern):
    positive = positive_endpoint_edges(J, x)
    for tup in product(range(n_vertices), repeat=n_pattern):
        if tup[marked] in positive and all(x[t] > 0 for t in tup) and ishom(P, G, tup):
            return tup
    return None


def clone(G, U, picked, n_vertices):
    f = lambda v: picked if v in U else v
    return {frozenset(e) for e in combinations(range(n_vertices), 3)
            if frozenset(f(v) for v in e) in G}


def edge_weight(J, x):
    return sum((__import__('math').prod(x[v] for v in e) for e in J), Fraction(0))


def clean(J, x):
    return {e for e in J if all(x[v] > 0 for v in e)}


N = 7
R = {0, 1}
D = set(range(2, N))
data_edges = list(map(frozenset, combinations(D, 3)))
outer_edges = [frozenset(e) for e in combinations(range(N), 3) if e[0] in R or e[1] in R or e[2] in R]
P_space = [set(), {frozenset((0, 1, 2))},
           {frozenset((0, 1, 2)), frozenset((0, 1, 3))},
           {frozenset((0, 1, 2)), frozenset((1, 2, 3))}]
checks = {"clean_score": 0, "clean_idempotent": 0, "outer_clone_endpoint": 0,
          "unmarked_support_shrink": 0, "core_uniqueness": 0, "shadow_edge_equivalence": 0, "two_root_codes": 0}
for _ in range(1800):
    G = {e for e in outer_edges if rng.randrange(4) == 0}
    J = {e for e in data_edges if rng.randrange(4) == 0}
    x = [Fraction(rng.choice([0, 1, 2, 3]), 11) for _ in range(N)]
    K = clean(J, x)
    assert edge_weight(K, x) == edge_weight(J, x)
    checks['clean_score'] += 1
    assert clean(K, x) == K
    checks['clean_idempotent'] += 1
    U = set().union(*J) if J else set()
    if any(len(e & U) >= 2 for e in G):
        continue
    # Actual protected reduction after cleaning: sample exactly the
    # positive-edge endpoints, and leave all other vertices outside.
    W = set().union(*K) if K else set()
    if W and (a := sum((x[v] for v in W), Fraction(0))) > 0:
        kappa = edge_weight(K, x) / a**3
        expectation = Fraction(0)
        for u in W:
            coarse = [x[v] if v not in W else (a if v == u else Fraction(0)) for v in range(N)]
            assert edge_weight(clone(G, W, u, N), x) == edge_weight(G, coarse)
            checks.setdefault("actual_clone_pushforward", 0)
            checks["actual_clone_pushforward"] += 1
            expectation += x[u] / a * (edge_weight(G, coarse) + kappa*a**3)
        assert expectation == edge_weight(G, x) + edge_weight(J, x)
        checks.setdefault("cleaned_sampler_exact", 0)
        checks["cleaned_sampler_exact"] += 1
    # Pair-guarded source K3 consists of one triple, so every two
    # source points share an edge. No edge-homomorphism may send two
    # of them into the independent inner endpoint set.
    for e in G:
        assert len(e & U) <= 1
        checks["core_uniqueness"] += 1
    positives = positive_endpoint_edges(J, x)
    if not positives:
        continue
    picked = rng.choice(tuple(sorted(positives)))
    H = clone(G, U, picked, N)
    for P in P_space:
        for mark in range(3):
            original = mixed_witness(P, mark, G, J, x, N, 4)
            new = mixed_witness(P, mark, H, J, x, N, 4)
            if new is not None:
                assert original is not None, ('endpoint cloning failure', G, J, U, picked, P)
            checks['outer_clone_endpoint'] += 1
    for v in range(N):
        if x[v] > 0:
            x2 = x.copy()
            x2[v] = 0
            for P in P_space:
                for mark in range(3):
                    if mixed_witness(P, mark, G, J, x2, N, 4):
                        assert mixed_witness(P, mark, G, J, x, N, 4)
                    checks['unmarked_support_shrink'] += 1

# Actual rooted shadow/AtMostOne equivalence, and full two-root codes.
for _ in range(1400):
    roots = {0, 1, 2}
    data = {3, 4, 5, 6}
    pool = {frozenset(e) for e in combinations(range(7), 3)
            if any(v in roots for v in e)}
    G = {e for e in pool if rng.randrange(4) == 0}
    U = {d for d in data if rng.randrange(2)}
    shadow = all(not any(frozenset((r, a, b)) in G for r in roots)
                 for a, b in combinations(sorted(U), 2))
    at_most_one = all(len(e & U) <= 1 for e in G)
    assert shadow == at_most_one
    checks["shadow_edge_equivalence"] += 1
    if U:
        picked = rng.choice(tuple(sorted(U)))
        H = clone(G, U, picked, 7)
        picked_code = {frozenset((r, s)) for r, s in combinations(sorted(roots), 2)
                       if frozenset((r, s, picked)) in G}
        for a in U:
            cloned_code = {frozenset((r, s)) for r, s in combinations(sorted(roots), 2)
                           if frozenset((r, s, a)) in H}
            assert cloned_code == picked_code
            checks["two_root_codes"] += 1

# Explicit counterexample: choosing an endpoint that only has a zero-weight
# inner certificate can generate a new positive mixed forbidden witness.
N = 8
G = {frozenset((0, 1, 3))}
J = {frozenset((1, 4, 5)), frozenset((2, 6, 7))}
U = {1, 2, 4, 5, 6, 7}
x = [Fraction(1) for _ in range(N)]
x[4] = x[5] = Fraction(0)
picked = 1
P = {frozenset((0, 1, 2))}
H = clone(G, U, picked, N)
assert picked not in positive_endpoint_edges(J, x)
assert mixed_witness(P, 2, G, J, x, N, 3) is None
assert mixed_witness(P, 2, H, J, x, N, 3) is not None
assert edge_weight(clean(J, x), x) == edge_weight(J, x)
print('PASS', checks)
print('NECESSITY: positive carrier with zero-weight-only inner partners creates a false clone; cleaning resolves it.')
