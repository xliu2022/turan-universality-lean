# V5 Theorem 1.3: positive-grammar legality bridge (draft, uncompiled)

Date: 2026-12-09. Base commit: `3a3270b88ae1b06a3ef6560840210a0d2f087003`.

## Status and verification boundary

This is a **source-level Lean proof attempt**, not a claim of a verified Lean
proof. The current container has the complete prior Git bundle and the V5
manuscript but **has no `lean`, `lake`, pinned Mathlib source or `.olean` cache**.
External DNS is disabled. Thus the additions have not been elaborated or
kernel checked. We ran the existing lexical source-policy checker and an
independent exhaustive/sampled finite semantic test; neither replaces Lean.

The previously built V5 reduction at `3a3270b` remains the starting point.
This revision deliberately excludes Theorem 1.4.

## Targeted gap and the relevant manuscript argument

V5, Lemma `lem:v12-protected-cloning`, asserts that positive forbidden witnesses
have fully guarded cores, at most one core point from the independent inner
endpoint set, and that copying one endpoint's outer row preserves legality.
The subsequent Proposition `prop:v12-protected-reduction` reduces a protected
model by mass-proportional cloning and pair-uncovered merges.

The previous code already proved the actual score and finite expectation laws,
but the original `ProtectedRandomReduction.Certificate` did not expose the
fact that terminal positive support is a subset of the original positive
support. It also did not have a generic homomorphism-closed forbidden-grammar
interface. This revision addresses both finite-level gaps.

## Newly drafted source modules

| File | Purpose |
| --- | --- |
| `FunctionalPullback.lean` | Actual simple r-graph pullback by arbitrary **noninjective** vertex map; map is a graph homomorphism; finite homomorphic-image forbidden basis is preserved. |
| `GuardedCore.lean` | Pair-guarded core maps remain injective **on the core only**, allowing private partners to collapse. |
| `GuardedRootClone.lean` | Explicit root-fixed vertex map, actual cloned outer graph, preserved outer-edge status, exact root-shadow rows, cloned endpoint shadow independence. |
| `GuardedRootCode.lean` | Exact preservation of each two-root incidence and the **whole candidate set**, not merely a nominated type. |
| `PositivePatternLegality.lean` | Positive homomorphic forbidden-pattern condition; legality is preserved by a graph homomorphism and positive-support map; individual endpoint cloning/merging shrink support. |
| `PositiveSupportBasis.lean` | Equivalence between positive homomorphic avoidance and ordinary avoidance of the homomorphic-image closure on the actual positive-support induced graph. |
| `GuardedLegality.lean` | Cloned outer graph and every leaf of the upgraded finite reduction law preserve positive forbidden patterns; one legal, high-scoring terminal leaf exists. |
| `GuardedReductionBridge.lean` | Finite top-level APIs for legal reduction **in terms of actual ordinary forbidden basis**, including real outer-plus-inner score and actual row cloning. |

The existing `ProtectedRandomReduction.lean` has been **modified**: its
`Certificate` now contains

```lean
support_subset : law.All (fun s =>
  RandomMerge.positiveSupport s.2 ⊆ RandomMerge.positiveSupport x)
```

and the actual `exists_certificate` constructor supplies the field from the
existing per-branch reduction certificate and the selected endpoint's positive
original weight.  The aggregate `StructuralThree.lean` imports both new
entry modules.

## Main mathematical claims represented in source

**1. Arbitrary-map pullback.** For any map `f : W → V`, let `H` have precisely
those r-subsets `e` for which `f(e)` is an edge of `G`. Then `f` is a homomorphism
`H → G`. Thus every positive homomorphic forbidden witness in `H` maps to one
in `G`. If the ordinary basis is `homomorphicClosure F`, this is an ordinary
free-class statement, not an assumed stronger form of freeness.

**2. Actual row clone.** For `U` of data vertices and chosen old endpoint `u`,
fix all roots and data outside `U`, and map each data vertex of `U` to `u`.
The pulled-back graph has exactly the old root-shadow row at `u` for each
new endpoint, all pairs inside `U` remain shadow-independent, the root-only
edges remain unchanged, and the entire set of compatible two-root codes is
unchanged. The new graph maps homomorphically back to the old graph.

**3. Positive support and the actual finite distribution.** If a sampled
endpoint `u` has positive original weight, the coarse mass-concentrated
weighting introduces no new positive vertex. Each mass-proportional pair merge
keeps the surviving vertex positive from before and deletes another vertex.
Therefore **every leaf** of the previously constructed two-stage finite law
has positive support contained in the initial positive support, including
zero-probability leaves.

**4. Top-level conditional legality.** If the initial actual positive-support
graph avoids `homomorphicClosure F`, then every leaf of the constructed two-stage
law does too. A legal terminal leaf exists with at least the initial decorated
score. For an actual outer graph `G` and inner `J` supported on `U`, the latter
initial score is the actual union `G ∪ J` edge polynomial. The decoration at
terminal states is the original graph's own normalized inner coefficient.

## What is **not** proved

1. The **concrete V5 finite guarded grammar** (root-code, phase, STAR, causal
   windows, overlap quotients) has **not** been generated and shown equivalent
   to the generic positive forbidden family `F` in these APIs.
2. Negative tests, if present in the concrete readback signature, are not
   automatically covered by positive-homomorphism closure. The manuscript
   explicitly converts forbidden logical failures into **positive guarded
   certificates**, which must be independently checked for every rule.
3. The separate inner graph's `P_β`-hom-freeness is preserved only insofar as
   it remains the same decorated graph. Its **legal expansion** into the final
   rooted host and all endpoint/private-partner overlap guards still require
   work.
4. Root-clique saturation, root twins, indexed block union, STAR scaffold
   bookkeeping, and finite lifted forbidden family compilation still require
   full correspondence proofs for the concrete grammar.
5. This does **not** prove the raw/guarded supremum equality, completion-profile
   uniqueness, halting detection, two-phase classification, or uncoloured edit
   stability. The strengthened V5 Theorem 1.3 is **incomplete**.

## Current checks

- `python3 scripts/check-lean-sources.py`: **passed**; 602 Lean source files;
  no new `sorry`, `admit`, custom axioms or `native_decide` outside the three
  unchanged Challenge placeholders.
- `python3 scripts/check-v5-guarded-bridge-small-models.py`: **passed**:
  4,155 exhaustive arbitrary-map simple 3-graph cases, 1,600 sampled actual
  root-row clone cases, 18,202 nonnegative support-shrink cases, and 5,000
  exact rational clone-graph/coarse-weight polynomial comparisons. The last
  score identity is **semantically tested but not yet a Lean theorem**.
- `lean`, `lake`, `lake check`, `#print axioms`, and Palomar: **NOT RUN** here.
- The code is preserved as a separate local branch/checkpoint. Its source
  statements and proofs must be compiled in the *pinned* Lean 4.35.0-rc2 and
  Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` environment before
  any claim of verified formalization.

## Suggested immediate next step

First compile this checkpoint; resolve any elaboration errors **without
changing the theorem statements** unless the mathematical claim itself is
false. Then instantiate the positive-family parameter using V5's *concrete*
finite guarded grammar, checking each phase and STAR witness as well as all
homomorphic overlap quotients. Only then connect the actual legal terminal
supremum to the existing random-reduction expectation inequalities.
