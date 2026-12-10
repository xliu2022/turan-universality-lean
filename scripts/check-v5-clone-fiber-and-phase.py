#!/usr/bin/env python3
"""Exact finite-model checks for cloned-graph fiber weights and phase matching.

Not a Lean compilation or proof. Checks the mathematical identities behind
GuardedFiberWeights, GuardedCloneExpectation and FourPortPhase on many
small finite 3-graphs with precise rational arithmetic.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

rng = Random(20261210)
R = tuple(range(3))
D = tuple(range(3, 8))
V = R + D
edges = tuple(frozenset(e) for e in combinations(V, 3))
outer_edges = tuple(e for e in edges if e & set(R))
inner_edges = tuple(e for e in edges if not (e & set(R)))
count = {"fiber": 0, "cloned_score": 0, "expected_outer": 0,
         "cleaned_legality": 0, "two_phase": 0}

def score(G, x):
    return sum((__import__("math").prod(x[v] for v in e) for e in G), Q(0))

def clone_graph(G, U, p):
    def f(v):
        return p if v in U else v
    return {e for e in edges if frozenset(map(f, e)) in G}

def push(x, U, p):
    f = lambda v: p if v in U else v
    return {w: sum((x[v] for v in V if f(v) == w), Q(0)) for w in V}

def coarse(x, U, p):
    mass = sum((x[v] for v in U), Q(0))
    return {v: (mass if v == p else Q(0)) if v in U else x[v]
            for v in V}

for _ in range(6000):
    G = {e for e in outer_edges if rng.randrange(4) == 0}
    J = {e for e in inner_edges if rng.randrange(5) == 0}
    x = {v: Q(rng.randrange(5), 15) for v in V}
    U = {v for v in D if rng.randrange(3) == 0}
    for p in U:
        assert push(x, U, p) == coarse(x, U, p)
        count["fiber"] += 1
        assert score(clone_graph(G, U, p), x) == score(G, coarse(x, U, p))
        count["cloned_score"] += 1
    if U and sum((x[v] for v in U), Q(0)) > 0 and all(len(e & U) <= 1 for e in G):
        mass = sum((x[v] for v in U), Q(0))
        mean = sum((x[p] * score(clone_graph(G, U, p), x) / mass
                    for p in U), Q(0))
        assert mean == score(G, x)
        count["expected_outer"] += 1
    cleaned_J = {e for e in J if all(x[v] > 0 for v in e)}
    assert score(cleaned_J, x) == score(J, x)
    assert cleaned_J <= J
    count["cleaned_legality"] += 1

# Stronger test: the full protected score is the polynomial of the actual
# outer-clone PLUS the cleaned inner graph (not merely a decorated scalar).
count["actual_union_expected"] = 0
for _ in range(2400):
    U = set(rng.sample(D, rng.randrange(3, len(D) + 1)))
    G = {e for e in outer_edges if len(e & U) <= 1 and rng.randrange(4) == 0}
    J = {e for e in inner_edges if e <= U and rng.randrange(3) == 0}
    x = {v: Q(rng.randrange(5), 13) for v in V}
    cleanJ = {e for e in J if all(x[v] > 0 for v in e)}
    W = set().union(*cleanJ) if cleanJ else set()
    mass = sum((x[v] for v in W), Q(0))
    if mass == 0:
        continue
    assert W <= U
    expected = sum((x[p] / mass * score(clone_graph(G, W, p) | cleanJ, x)
                    for p in W), Q(0))
    assert expected == score(G | J, x)
    count["actual_union_expected"] += 1

for bits in product([False, True], repeat=4):
    relation = {(a, b) for a in (False, True) for b in (False, True)
                if bits[2 * int(a) + int(b)]}
    if all(sum((a, b) in relation for b in (False, True)) == 1
           for a in (False, True)) and all(
           sum((a, b) in relation for a in (False, True)) == 1
           for b in (False, True)):
        assert relation == {(False, False), (True, True)} or relation == {
            (False, True), (True, False)}
        count["two_phase"] += 1
assert count["two_phase"] == 2
print('PASS exact rational checks:', count)
