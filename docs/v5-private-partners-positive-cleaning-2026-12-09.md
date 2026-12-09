# V5 Theorem 1.3 continuation: positive private partners and cleaned endpoint reduction

Date: 2026-12-09. Base branch: `v5-guarded-positive-bridge` at `59e0fd7ed9858b4fa3217465c3de764538b499a1`.

**Status: source-level proof development, pending Lean compilation and kernel verification.**

## Mathematical motivation

The formalized random endpoint selection uses the *weighted* endpoint set. A potentially dangerous gap in the previous source-level guarded legality interface was conflating

- `0 < x(u)` and `u` belonging to an edge of the inner hypergraph, with
- `u` belonging to an **inner edge with three positive-weight vertices**.

The first does not imply the second. The V5 fully guarded outer failures have at most one core point in the inner endpoint set, but inner-edge certificates can use two private partners **outside** the guarded core. A row-collapse map is a homomorphism for the **outer** graph; it is not automatically a homomorphism for the outer-plus-inner union, because the private partner vertices could collapse together. Therefore neither ordinary homomorphic closure on the outer graph alone nor a naïve collapse on the inner graph proves all mixed legality statements.

## New mathematical results represented in Lean source

### 1. At most one inner endpoint in a fully guarded outer core

If every two distinct core points of a source outer pattern occur together in one present source edge, and the outer host has at most one endpoint from `U` per edge, every outer graph homomorphism sends at most one core point into `U`. In the source: `GuardedCore.atMostOne_innerEndpoint`.

Its proof selects a source edge containing the two hypothetical core positions. The host independence property forces their images to coincide, while edge-preservation forces the homomorphism to be injective on that source edge. This contradiction is local and requires no uniform extremal assumptions.

### 2. Positive private-partner inner certificates

Define

\[
\operatorname{PosInnerEndpoint}_J(x,v)
\iff \exists e\in E(J): v\in e\ \land\ (\forall w\in e,\;x(w)>0).
\]

For an outer pattern `P` with marked position `c`, a positive mixed forbidden witness consists of an outer edge-preserving map `f:P→G`, positive weights on **all** outer core images, and a positive inner edge of `J` incident with `f(c)`. The other two vertices of that inner edge are private partners; they need not be core vertices.

If all inner edges are supported in `U`, and `picked` is a positive inner endpoint, copying the outer row of `picked` to every vertex in `U` preserves the absence of any such mixed witness. Indeed, collapse an alleged *new outer core* back into the original outer host. All collapsed core vertices remain positive. Its marked endpoint collapses to `picked`, whose **own** positive inner edge supplies the two old private partners. The original forbidden mixed witness is reconstructed without ever collapsing the private partners of the new witness. In source: `PositiveEndpointFree.clone` and `PositiveMixedLegal.clone`.

The finite mixed grammar uses two actual finite lists: plain positive outer patterns and positive outer patterns with one marked inner endpoint. This *does not yet* identify those two lists with the full concrete V5 STAR, phase and causal-window grammar, or handle additional required markings in any rule not representable by this interface.

### 3. Cleaning the inner edge set without changing its score

Define

\[
E(J^+) = \{e\in E(J):x_v>0\text{ for all }v\in e\}.
\]

If the vertex weights are nonnegative, every deleted edge had product zero. Thus

\[
P_{J^+}(x)=P_J(x).
\]

The cleaning operation is idempotent, shrinks the endpoint set and is monotone for **positive** forbidden patterns. Every endpoint of `J⁺` has an old positive inner-edge certificate. In source: `PositiveInnerCleaning.*`, `PositiveMixedLegal.clean`, `PositiveMixedLegal.cleaned_clone`.

For a rooted vertex type `Roots ⊕ Data`, the precise cleaned endpoint set is

\[
U^+_{\rm data} = \operatorname{toRight}\left(\bigcup_{e\in J^+} e\right).
\]

Membership of `a` in this set is **equivalent** to `PosInnerEndpoint_J(x,inr a)`. Every cleaned inner edge lies inside `U⁺_data`, and if `J` was supported inside a prescribed original data endpoint set then `U⁺_data` is a subset of it. The actual clone using exactly `U⁺_data` is legal for the positive mixed grammar. See `PositiveDataEndpointSet.*`.

### 4. The old physical score is preserved before randomized reduction

Under actual outer independence, actual original `J` support inside `U`, probability weights `x`, and `P_J(x)>0`, invoke the already formalized two-stage reduction **with `J⁺` and `U⁺`**, not with possibly dirty original endpoints. The constructed law satisfies

\[
P_{G\cup J}(x)\le \mathbb E[P_{\rm terminal}]
\]

and every selected initial carrier has an actual positive inner-edge certificate in the original `J`. The proof reduces the left side to

\[
P_{G\cup J}(x)=P_G(x)+P_J(x)=P_G(x)+P_{J^+}(x)=P_{G\cup J^+}(x)
\]

and uses the existing `ProtectedRandomReduction.exists_certificate_with_inner` on `U⁺`. See `CleanedProtectedReduction.exists_positive_endpoint_certificate`.

### 5. Literal cloning has an exact score formula using old pushforward theory

The actual cloned outer graph is the inverse-image graph `G.inverseImage(collapse U picked)`. Therefore, by the previously verified `RGraph.edgePolynomial_inverseImage`,

\[
P_{\operatorname{clone}_u(G)}(x)=P_G\big((\operatorname{collapse}_u)_*x\big).
\]

See `GuardedRowCloneScore.cloned_outer_score_pushforward`.  The final elementary fiber-weight identity identifying the pushforward with the code's `RandomClone.weights` is isolated as an explicit hypothesis in `cloned_outer_score_of_fiber_weights`; this **specialization has not been formally proved** in this batch.


### 6. Root-shadow independence is exactly the reducer's graph condition

The extra hypothesis `RandomClone.AtMostOne G (U.image Sum.inr)` in the finite
reducer is now eliminated from the paper-facing interface. For an actual
rooted outer 3-graph, the new source theorem
`RootShadowEndpointBridge.shadowIndependent_iff_atMostOne` proves

\[
\bigl(\forall a\ne b\in U,\ \neg(a\sim_R b)\bigr)
\quad\Longleftrightarrow\quad
\forall e\in E(G),\ |e\cap(\mathrm{inr}\,U)|\le1.
\]

The new `RootedCleanedReduction.exists_positive_endpoint_certificate_of_root_shadow`
then applies `CleanedProtectedReduction` directly under **the manuscript's
root-shadow independence condition**, while retaining the *original*,
uncleaned actual `G ∪ J` edge-polynomial score on the left and a positive
private-inner-edge certificate at every sampled carrier. The proof does not
assume the endpoint sets have additional unsupported properties.

This closes the finite endpoint-independence bridge, **not** the entire
causal/STAR/phase guarded grammar or the passage to the Turán extremal space.

## Why positive private partners matter: an explicit counterexample

Let the outer host have exactly the edge `r,a,t`. Let the inner graph have edges `a,b,c` and `v,d,e`. Give positive weight to `r,a,t,v,d,e` and zero weight to `b,c`. The inner endpoint set is `U={a,b,c,v,d,e}`, and the outer host meets `U` in at most one vertex per edge.

The carrier `a` has positive weight and belongs to an inner edge, but that inner edge has zero contribution and there is **no positive inner-edge certificate** through `a`. Initially the outer core edge through `a` has no positive inner certificate, and the positive inner endpoint `v` has no outer core edge.

If one nevertheless chooses `a` and copies its outer row to all of `U`, the new outer edge `r,v,t` appears. Together with the positive inner edge `v,d,e`, this creates a **new positive mixed forbidden witness**. Hence a claim that positivity of the selected carrier alone suffices is false.

Cleaning removes the zero-monomial inner edge `a,b,c`, leaving `U⁺={v,d,e}`. Sampling from `U⁺` avoids this counterexample and keeps the actual score unchanged.

## Verification and current limitations

This checkout has **no Lean/Lake executable, Mathlib checkout or `.olean` cache**, and its external network access is blocked. Accordingly **none of the new Lean statements above have passed elaboration or the Lean kernel**. A static source check and independent finite mathematical tests are provided; they are valuable smoke tests, not substitutes for proof checking.

These are the remaining essential connections before V5 Proposition `v12-protected-reduction` can be claimed in full:

1. Compile this checkpoint with Lean `4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` and repair any elaboration errors.
2. Compile all concrete STAR, phase, causal-window, overlap-quotient and endpoint-code failures into a *complete* finite pattern grammar, proving that each is captured by the appropriate positive witness class.
3. Prove the explicit fiber-sum weight identity connecting literal row cloning to the coarse-weight sampler (the general pushforward polynomial identity is already in source).
4. Prove cloned `J` decoration and its legal expansion into actual raw endpoints, and the target supremum bound for **all actually reachable legal terminal models**.
5. Transfer from finite rooted samples to the ordinary limits; prove closed primitive computation cores, phase classification and uncoloured edit stability.

Theorem 9.1 remains as in the previous verified branch. Theorem 1.4 is excluded.

### Reproduction commands (in the pinned environment)

```sh
lake build TuranUniversality.StructuralThree
lake env lean V5PrivatePartnerAxioms.lean
python3 scripts/check-lean-sources.py
python3 scripts/check-v5-positive-private-partners.py
```

### Exact cleaned two-root code rule (concrete V5 condition)

The additional `CleanedEndpointCodes` module applies the previously established
`GuardedRootCode.compatible_cloned_iff` to the precisely cleaned inner endpoint
set `U⁺`. Every vertex in `U⁺` gets the selected old endpoint's **entire**
two-root candidate set, and each pair of distinct vertices in `U⁺` remains
root-shadow nonadjacent. In particular, the concrete protected rule
`link_R(u) ⊆ E_P` is preserved when the chosen old endpoint satisfies it.
This addresses one actual V5 grammar rule; it is not a proof of all the STAR,
phase, and causal-window rules.

### Static and finite semantic verification

The accompanying `scripts/check-v5-positive-private-partners.py` uses exact
rational arithmetic and explicit edge sets. On its deterministic test corpus:

- 1,800 positive-inner-edge cleaning score checks and 1,800 idempotence checks;
- 336 mixed outer/positive-inner endpoint cloning checks;
- 2,028 positive support restriction checks;
- 986 tests of the no-two-core-endpoints condition;
- 89 actual row-clone versus coarse-score identities;
- 28 full cleaned stochastic sampler expectation identities;
- 1,400 root-shadow / edge-independence equivalence tests;
- 2,856 literal two-root candidate-set copying tests;
- the explicit zero-weight partner counterexample, checked in both directions.

All these finite tests passed. **They are not a proof of the universal Lean
theorem statements.** The original generic positive-grammar draft at
`59e0fd7` is also still uncompiled; both generations need the pinned
Lean/Mathlib environment and an independent axiom audit before submission.
