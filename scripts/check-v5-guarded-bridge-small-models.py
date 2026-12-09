#!/usr/bin/env python3
"""Finite counterexample checks for the V5 positive-grammar bridge.

These exhaustive/sampled tests are independent of Lean. They verify the
mathematical semantics of the proposed new definitions, not the typing or
kernel checking of the corresponding .lean modules.
"""

from itertools import combinations, product
from fractions import Fraction
from random import Random


def edges_of_size(n, r=3):
    return tuple(combinations(range(n), r))


def pulled_edges(edges, vertex_map, n, r=3):
    return {e for e in edges_of_size(n, r) if tuple(sorted(set(vertex_map[v] for v in e))) in edges}


def is_homomorphic_image(pattern, host_edges, map_, r=3):
    return all(tuple(sorted(set(map_[v] for v in e))) in host_edges for e in pattern)


def positive_hom_exists(pattern, host_edges, masses):
    n = len(masses)
    m = (max(max(e) for e in pattern) + 1) if pattern else 0
    for fmap in product(range(n), repeat=m):
        if all(masses[fmap[v]] > 0 for v in range(m)) and is_homomorphic_image(pattern, host_edges, fmap):
            return True
    return False


def test_finite_collapse():
    cases = 0
    for n in range(1, 5):
        triples = edges_of_size(n)
        for mask in range(1 << len(triples)):
            G = {t for j, t in enumerate(triples) if (mask >> j) & 1}
            for fmap in product(range(n), repeat=n):
                H = pulled_edges(G, fmap, n)
                assert all(tuple(sorted(fmap[v] for v in e)) in G for e in H)
                cases += 1
                # Positive witnesses in H map to positive witnesses in G.
                for bits in range(1 << n):
                    y = tuple(Fraction(bool((bits >> v) & 1)) for v in range(n))
                    # Chosen old locations are all positive whenever their preimage is.
                    x = tuple(Fraction(any(y[w] > 0 and fmap[w] == v for w in range(n)))
                              for v in range(n))
                    for pattern in (((0, 1, 2),),):
                        if n >= 3 and positive_hom_exists(pattern, H, y):
                            assert positive_hom_exists(pattern, G, x)
    return cases


def test_root_row_clone():
    rng = Random(20261209)
    q, d = 4, 4
    n = q + d
    triples = edges_of_size(n)
    cases = 0
    for _ in range(1600):
        G = {t for t in triples if rng.randrange(4) == 0}
        U = set(rng.sample(range(d), rng.randrange(1, d + 1)))
        picked = rng.choice(tuple(U))
        fmap = tuple(list(range(q)) + [q + (picked if a in U else a) for a in range(d)])
        H = pulled_edges(G, fmap, n)
        for a in U:
            for i, j in combinations(range(q), 2):
                assert ((i, j, q + a) in H) == ((i, j, q + picked) in G)
        for a, b in combinations(U, 2):
            assert not any((i, q + a, q + b) in H for i in range(q))
        for a in U:
            for b in set(range(d)) - U:
                assert all((tuple(sorted((i, q + a, q + b))) in H) == (tuple(sorted((i, q + picked, q + b))) in G)
                           for i in range(q))
        # Every root-only triple remains unchanged.
        for e in combinations(range(q), 3):
            assert (e in H) == (e in G)
        cases += 1
    return cases


def test_support_shrink():
    rng = Random(9)
    cases = 0
    for _ in range(10000):
        n = rng.randrange(2, 9)
        x = [Fraction(rng.randrange(4), 10) for _ in range(n)]
        positive = [i for i, mass in enumerate(x) if mass > 0]
        if not positive:
            continue
        U = set(rng.sample(list(range(n)), rng.randrange(1, n + 1)))
        viable = tuple(U & set(positive))
        if viable:
            u = rng.choice(viable)
            mass = sum((x[a] for a in U), Fraction(0))
            y = [mass if a == u else Fraction(0) if a in U else x[a] for a in range(n)]
            assert all(x[i] > 0 for i in range(n) if y[i] > 0)
            cases += 1
        if len(positive) >= 2:
            a, b = rng.sample(positive, 2)
            y = [x[a] + x[b] if i == a else Fraction(0) if i == b else x[i]
                 for i in range(n)]
            assert all(x[i] > 0 for i in range(n) if y[i] > 0)
            cases += 1
    return cases


def test_cloned_polynomial():
    """Exact rational score identity: clone edges vs coarse mass selection.

    This is not yet a formal Lean theorem in the checkpoint.
    """
    rng = Random(2099)
    q, d = 3, 4
    n = q + d
    triples = edges_of_size(n)

    def score(edges, weights):
        result = Fraction(0)
        for edge in edges:
            factor = Fraction(1)
            for v in edge:
                factor *= weights[v]
            result += factor
        return result

    for _ in range(5000):
        G = {t for t in triples if rng.randrange(2) == 0}
        U = set(rng.sample(range(d), rng.randrange(1, d + 1)))
        picked = rng.choice(tuple(U))
        vertex_map = tuple(list(range(q)) +
                           [q + (picked if a in U else a) for a in range(d)])
        cloned = pulled_edges(G, vertex_map, n)
        weights = [Fraction(rng.randrange(5), 9) for _ in range(n)]
        coarse = weights.copy()
        mass = sum((weights[q + a] for a in U), Fraction(0))
        for a in U:
            coarse[q + a] = mass if a == picked else Fraction(0)
        assert score(cloned, weights) == score(G, coarse)
    return 5000


if __name__ == '__main__':
    counts = {'functional_pullback_cases': test_finite_collapse(),
              'root_row_clone_cases': test_root_row_clone(),
              'support_shrink_cases': test_support_shrink(),
              'exact_score_identity_cases': test_cloned_polynomial()}
    print('All finite semantic checks passed:', counts)
