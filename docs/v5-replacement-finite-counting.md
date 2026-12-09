# Structural suspension: a finite replacement-frame lemma

> 历史阶段记录：后续已完成 Theorem 9.1 四项结论的 Lean 证明。最新状态及验证范围见 [结构悬挂总报告](v5-structural-suspension-2026-12-09.md)。下文的“待完成”仅描述当时状态。

This is a proof and implementation note for V5 `lem:ss-replacement`, not a
claim that the Lean formalization below already exists. The manuscript being
checked is
`/workspace/scratch/52e1041a8efb/recovered_inputs/Lean/turan_universality_V5.tex`:
the canonical class is defined near line 4320, the product bound is
`eq:ss-product-bound`, and the replacement lemma and root-link estimate are
`lem:ss-replacement` and `eq:ss-root-missing` near lines 4389–4437.

The finite statement below has no asymptotic error terms and assumes neither
the existence of a frame nor the existence of a simultaneous replacement
configuration. Its proof is a finite union bound with all multiplicities
specified. All replacements are **one root at a time**, exactly as required
by the manuscript.

## 1. Objects and hypotheses

Fix an integer `s ≥ 1` and put `r = s + 3`. Let `G` be a finite simple
`r`-uniform hypergraph with a fixed canonical partition

\[
 V=R_1\sqcup\cdots\sqcup R_s\sqcup D.
\]

Thus every edge of `G` contains exactly one vertex from each `R_i` and exactly
three vertices of `D`. In this note all root classes are nonempty and
`m := |D| > 0`. These positivity hypotheses hold eventually in the manuscript
application because the proportions tend to `1/r` and `3/r`.

Let `J` be the **actual projected data graph**:

\[
 E(J)=\{e\cap D:e\in E(G)\}.
\]

In particular, `J` is a simple `3`-graph on `D`. Let `H` be the completion of
this same presentation:

\[
 E(H)=\left\{
   \{u_1,\ldots,u_s\}\cup t:
   u_i\in R_i,\ t\in E(J)
 \right\}.
\]

We have `G ⊆ H`. No alternative presentation, independently chosen inner
graph, or equality `G = H` is assumed.

Write

\[
\begin{aligned}
 a_i&=|R_i|,& A&=\prod_{i=1}^{s}a_i,&
 A_i&=\prod_{j\ne i}a_j,\\
 E&=e(J),& L&=e(H)=AE,&
 \Delta&=|E(H)\setminus E(G)|=L-e(G).
\end{aligned}
\]

For `x ∈ R_i`, let

\[
 \xi_x=|\{e\in E(H)\setminus E(G):x\in e\}|
       =d_H(x)-d_G(x).
\]

Let `Y ⊆ V` be the set to avoid. Every root vertex in this set is prescribed
for its original root role. Put

\[
 Y_i=Y\cap R_i,\quad b_i=|Y_i|,\qquad
 Y_D=Y\cap D,\quad b_D=|Y_D|.
\]

When the surrounding application has an additional vertex outside `V`, replace
its forbidden set by its intersection with `V`; the additional vertex cannot
be selected anyway.

The two exact finite cost expressions are

\[
 \boxed{B_Y=\Delta+\sum_{i=1}^{s}a_i\sum_{x\in Y_i}\xi_x}
 \tag{1}
\]

and

\[
 \boxed{\operatorname{Avoid}_Y
   =m^4\sum_{i=1}^{s}b_iA_i+4b_DAm^3.}
 \tag{2}
\]

The factor `a_i` in (1) is necessary: the original representative in the
replaced role is still a free sampled coordinate.

## 2. Finite replacement theorem

**Theorem.** Under the hypotheses above, if

\[
 \boxed{
   3Am^4+24mB_Y+\operatorname{Avoid}_Y<24AmE,
 }
 \tag{3}
\]

then there exist root representatives `u_i ∈ R_i \ Y` and four distinct data
vertices `z_0,z_1,z_2,z_3 ∈ D \ Y` with the following properties.

1. Put `S = {u_1,…,u_s}` and `Q = {z_0,z_1,z_2,z_3}`. Every set `S ∪ t`, for
   a three-element subset `t ⊆ Q`, is an edge of `G`. Thus `G` contains the
   common frame `S * K₄⁽³⁾` outside `Y`.
2. For every `i` and every `x ∈ Y_i`, every set
   `((S \ {u_i}) ∪ {x}) ∪ t`, for a three-element subset `t ⊆ Q`, is an edge
   of `G`. Thus the **same four data vertices** and the **same representatives
   in all other root roles** give the required replacement frame through `x`.
3. Each common or replacement frame has exactly `s+4 = r+1` vertices. The
   union of all these frames is contained in `Y ∪ S ∪ Q`; it uses no further
   vertices for additional replacements.

All quantities in (3) are natural-number counts. This is a useful primary
Lean statement because it avoids subtraction and division in the strict
positivity criterion.

Equivalently, set

\[
 \mu_J=\frac{6E}{m^3}.
\]

Then (3) is the real-number inequality

\[
 (4\mu_J-3)Am^4>24mB_Y+\operatorname{Avoid}_Y.
 \tag{4}
\]

Only `m > 0` is needed to rewrite (3) as (4). The stronger property `m ≥ 4`
follows from the resulting frame; it need not be an additional hypothesis.

## 3. Proof: the exact finite counts

### 3.1 The sample space

Use ordered sampling with replacement for the data coordinates:

\[
 \Omega=\left(\prod_{i=1}^{s}R_i\right)\times D^{\{0,1,2,3\}},
 \qquad |\Omega|=Am^4.
\]

For `k ∈ {0,1,2,3}`, let `F_k` be the three coordinate positions other than
`k`. For a data tuple `z`, write `t_k(z) = {z_j : j ∈ F_k}`. This is a finite
set, so an equality between two of the three coordinates makes it have fewer
than three elements and hence prevents membership in `E(J)`.

Let `C` be the set of samples for which `t_k(z) ∈ E(J)` for all four `k`.
The root coordinates impose no further condition on `C`.

### 3.2 Four data vertices forming a clique

For a fixed `k`, precisely `6mE` ordered data tuples have `t_k(z) ∈ E(J)`:

- choose the unordered edge `t ∈ E(J)` in `E` ways;
- place its three distinct vertices in the three positions `F_k` in `3! = 6`
  ways;
- choose the remaining data coordinate `z_k` freely in `m` ways.

Thus exactly `m⁴ − 6mE` data tuples fail this one face test. If `q` is the
number of tuples with all four faces present, a union bound gives

\[
 m^4-q\le4(m^4-6mE).
\]

The subtraction-free form is

\[
 \boxed{q+3m^4\ge24mE.}
 \tag{5}
\]

Since root coordinates are free, `|C| = Aq`, and therefore

\[
 \boxed{|C|+3Am^4\ge24AmE.}
 \tag{6}
\]

Dividing (5) by `m⁴` is exactly the finite homomorphism-density inequality
`t(K₄⁽³⁾,J) ≥ 4μ_J − 3`. In particular, no finite-size approximation is
needed for this version of the clique bound.

### 3.3 Missing edges of the common frame

For each face `k`, mark a sample bad if

\[
 \{u_1,\ldots,u_s\}\cup t_k(z)\in E(H)\setminus E(G).
\]

Each missing edge of `H \ G` has a unique root representative in every
role and a unique data triple. It has exactly `6m` preimages under this face
map: six orders of the data triple and a free omitted data coordinate.
Consequently the bad set for each common-frame face has cardinality exactly
`6mΔ`. The union over its four faces has cardinality at most

\[
 24m\Delta.
 \tag{7}
\]

These bad events are counted on all of `Ω`, without first conditioning on
`C`. Bounding larger bad events this way is valid and avoids conditional
probabilities.

### 3.4 Missing edges of one prescribed root replacement

Fix `i`, a prescribed `x ∈ Y_i`, and a face `k`. Replace `u_i` by `x` in the
candidate edge. The candidate is missing exactly when its set of vertices
belongs to `E(H) \ E(G)`.

There are `ξ_x` missing edges through `x`. For each such edge:

- all sampled representatives `u_j`, `j ≠ i`, are uniquely determined;
- the unused original representative `u_i` can be any of the `a_i` vertices
  of `R_i`;
- the three data vertices have six orders in the face;
- the omitted data coordinate has `m` choices.

The bad set for this fixed replacement and fixed face therefore has
cardinality exactly `6ma_iξ_x`. A union bound over all four faces and all
prescribed root vertices gives

\[
 24m\sum_i a_i\sum_{x\in Y_i}\xi_x.
 \tag{8}
\]

This is a union bound over individual replacements. It makes no assertion
about replacing several different root roles at once, which is unnecessary
for `lem:ss-replacement` and the subsequent role-pinning argument.

### 3.5 Avoiding the prescribed set

The set of samples with `u_i ∈ Y_i` has exactly `b_i A_i m⁴` elements. For
each fixed data position `k`, the set with `z_k ∈ Y_D` has exactly
`b_D A m³` elements. Hence the union of all avoidance failures has cardinality
at most the explicit quantity in (2):

\[
 m^4\sum_i b_iA_i+4b_DAm^3.
\]

It is harmless that one sample may be counted by several of these events.

### 3.6 Strict positivity produces an actual configuration

Let `Good` be `C` minus all bad sets counted in (7), (8), and (2). The union
bound gives

\[
 |C|\le |\mathrm{Good}|+24mB_Y+\operatorname{Avoid}_Y.
\]

Together with (6), this proves the useful subtraction-free estimate

\[
 \boxed{
 24AmE\le
 |\mathrm{Good}|+3Am^4+24mB_Y+\operatorname{Avoid}_Y.
 }
 \tag{9}
\]

Under (3), equation (9) forces `|Good| > 0`. Choose a member `(u,z)` of
`Good`.

The data map `z` is injective: if two different positions `i,j` had the same
value, choose a face containing both positions. Its image would have at most
two vertices, contradicting that it is an edge of the simple `3`-graph `J`.
There is always such a face among the four three-position faces. Therefore
`Q` has four distinct vertices. Root representatives are distinct from one
another and from all data vertices by the disjoint partition.

All four common-frame edges lie in `H` because all four projected triples
are in `J`. They avoid `H \ G`, so they lie in `G`. For every prescribed
replacement, the new root vertex is in the same root class; its four
candidate edges also lie in `H`, and avoidance of their bad events puts
them in `G`. Since the sampled vertices avoid `Y`, the prescribed new root
is distinct from the original one. This verifies the claimed concrete
frames and their vertex counts.

## 4. Root-link deficits from minimum degree

The completed product admits the exact identities

\[
 d_H(x)=A_iE\quad(x\in R_i),\qquad
 a_i d_H(x)=AE=L.
\]

Since `G ⊆ H`, it follows that

\[
 \boxed{a_i\xi_x=L-a_i d_G(x).}
 \tag{10}
\]

For Lean, the natural-number form

\[
 a_i\xi_x+a_i d_G(x)=L
\]

avoids truncated subtraction. Equation (10) is particularly well matched
to (1), because the finite sampling bound uses `a_iξ_x` directly. One need
not first divide by `a_i` to prove the replacement lemma.

Here is a quantitative uniform estimate. Write `N = |V| > 0`, let
`Λ, ε, ρ ≥ 0`, and assume

\[
 L\le\Lambda N^r,\qquad
 d_G(v)\ge(r\Lambda-\varepsilon)N^{r-1}\quad(v\in V),\qquad
 \frac{a_i}{N}\ge\frac1r-\rho\quad(1\le i\le s).
\]

Summing the degree inequality and using `∑_v d_G(v) = r e(G)` yields

\[
 \boxed{\Delta\le\frac{\varepsilon}{r}N^r.}
 \tag{11}
\]

For every root vertex `x ∈ R_i`, put `α_i = a_i/N`. Equation (10) gives

\[
\begin{aligned}
 \frac{a_i\xi_x}{N^r}
 &\le\Lambda-\alpha_i(r\Lambda-\varepsilon)\\
 &=r\Lambda(1/r-\alpha_i)+\alpha_i\varepsilon\\
 &\le r\Lambda\rho+\varepsilon,
\end{aligned}
\]

where the last step uses `0 ≤ α_i ≤ 1`. Thus

\[
 \boxed{a_i\xi_x\le(r\Lambda\rho+\varepsilon)N^r}
 \tag{12}
\]

uniformly over all root vertices, not only any previously fixed choices.
If also `a_i ≥ cN` for a constant `c > 0`, then

\[
 \boxed{\xi_x\le\frac{r\Lambda\rho+\varepsilon}{c}N^{r-1}.}
 \tag{13}
\]

This is an explicit finite form of `eq:ss-root-missing`. If only the weaker
upper bound `L ≤ (Λ+σ)Nʳ` is available, add `σ` to the right sides of (11)
(as `σ+ε/r`) and (12)–(13).

The exact canonical containment is important. Global edit distance
`o(Nʳ)` from a canonical graph alone would not justify (10): errors of size
`Θ(Nʳ⁻¹)` may concentrate on a prescribed vertex, and noncanonical incident
edges could compensate for its missing canonical link. The manuscript
assumes `G_N ∈ 𝔠`, so this issue does not arise there.

## 5. An explicit small-error sufficient condition

The following form connects directly to the already proved proportion and
completion estimates. In addition to the hypotheses of Section 4, assume

\[
 a_i\ge cN,\quad m\ge cN,\quad |Y|\le B,\quad
 \mu_J\ge\mu_0-\eta,
\]

where `c > 0`, `η ≥ 0`, `μ₀ > 3/4`, and set

\[
 \gamma=4\mu_0-3-4\eta>0.
\]

Because the partition classes have cardinality at most `N`, equations
(11)–(12) imply

\[
 24mB_Y
 \le24\left(\frac\varepsilon r+
              B(r\Lambda\rho+\varepsilon)\right)N^{r+1}.
 \tag{14}
\]

For avoidance, `A_i ≤ Nˢ⁻¹`, `A ≤ Nˢ`, and `m ≤ N`, so

\[
\begin{aligned}
 \operatorname{Avoid}_Y
 &\le\left(\sum_i b_i+4b_D\right)N^r\\
 &\le4BN^r.
\end{aligned}
 \tag{15}
\]

On the other hand,

\[
 (4\mu_J-3)Am^4\ge\gamma c^{r+1}N^{r+1}.
 \tag{16}
\]

Consequently the following wholly explicit numerical condition suffices:

\[
 \boxed{
 24\left(\frac\varepsilon r+
          B(r\Lambda\rho+\varepsilon)\right)+\frac{4B}{N}
 <\gamma c^{r+1}.
 }
 \tag{17}
\]

All estimates are uniform over the choice of `Y` with `|Y| ≤ B`. In
particular, `Y` may vary with `N`.

To recover the manuscript lemma, take `c = 1/(2r)` eventually, use the
proved root/data proportions, and let the minimum-degree error `ε` and the
root proportion error `ρ` tend to zero. The inner density tends to
`μ ≥ μ₀`; choose a fixed `η > 0` small enough that `γ > 0`. The left side
of (17) tends to zero for fixed `B`, while its right side stays positive.
No exact value of `μ` is needed as effective input.

When the application deletes one exceptional vertex `v`, apply the lemma
to `G = H-v`, using its actual projected graph. The degree loss is at most
`binom(N-2,r-2)` for each remaining vertex, hence contributes only a vanishing
normalized error. If `|Y| ≤ rh` in the manuscript notation, the union of
all chosen frames, `Y`, and `v` has at most `rh+s+5` vertices, exactly the
bound used in the small-obstruction argument.

## 6. Lean decomposition

The suggested names in this table are future interfaces, not existing
declarations.

| Layer | Exact statement to prove | Required input |
|---|---|---|
| Canonical cardinalities | `completed_edge_card = (∏ aᵢ) * e(J)` and `completed_root_degree = Aᵢ * e(J)` | A genuine partition and the actual projected graph |
| Missing-link accounting | `aᵢ * missingRoot x + aᵢ * degree G x = completed_edge_card` | `G ⊆ completion` and the root degree formula |
| Data clique count | `k4OrderedCount J + 3*m^4 ≥ 24*m*e(J)` | Face projection fibres have size `6*m` |
| Common edge failure | Each fixed face has exactly `6*m*Δ` bad samples | Uniqueness of the role decomposition of an edge |
| Pinned failure | Each fixed `(i,x,face)` has exactly `6*m*aᵢ*ξₓ` bad samples | The corresponding root link and one unused root coordinate |
| Avoidance | The union of forbidden-coordinate events has size at most (2) | Finite product cardinalities and a union bound |
| Positive count | Inequality (9), hence (3) implies a nonempty `Good` finset | Only finite cardinal arithmetic |
| Actual frame extraction | The data tuple is injective; all common and replacement edge images belong to `G` | Four simple 3-edge tests, partition disjointness, and `G ⊆ H` |
| Degree specialization | Bounds (11)–(13) | Degree sum, completed density cap, minimum degree, root proportions |
| Asymptotic wrapper | Eventually (17), uniformly for all bounded `Y` | Existing proportion/density convergence |

For the direct finite proof, an ordered sample space is convenient:

```lean
(∀ i : Fin s, {v // v ∈ rootClass i}) × (Fin 4 → {v // v ∈ dataClass})
```

Alternatively, enumerate data triples as injective maps `Fin 3 → D` and
use the action of `Equiv.Perm (Fin 3)` to obtain the multiplicity `6`. Keep
the main existence criterion as the natural-number inequality (3); make
normalization and limit arguments separate real-number corollaries.

## 7. Reuse of the old generic sampling code

The restored V4 repository has two particularly relevant proved tools:

- `Density/LinkDefects.lean`,
  `Density.eventually_uniform_missing_link_bound`: a completion bounded by
  `Λ` at every probability weight, a near-optimal subgraph, and a uniform
  minimum-link lower bound imply that all missing links are uniformly small.
- `Density/PinnedSampling.lean`,
  `RGraph.exists_hom_avoiding_pinned_difference`: a finite weighted union
  bound supplies a real frame homomorphism and all prescribed pinned
  replacements avoid the completion's missing-edge set.

These tools may make the actual Lean implementation much shorter than
repeating Sections 3–5. For the suspension frame, the source graph has
`s+4` vertices and four edges. The existing pinned failure budget becomes

\[
 |Y_{\rm root}|(s+4)\,4\,(r-1)!\,\varepsilon.
\]

The role-matching step remains necessary: a prescribed vertex can only
replace the source root whose image occupies its root class. The rigidity
of `K₄⁽³⁾` supplies that match, and then the replacement is automatically
an edge of the **actual completion**; avoiding the difference makes it an
edge of `G`.

There is one specification issue in direct reuse: the existing theorem's
conclusion does **not** state that the chosen map avoids a specified vertex
set. Setting the sampling weight to zero on `Y` does not add that property
to its stated conclusion. The old
`Structural/CommonFrameSampling.hasReplacementFrame_of_link_bounds` also
has no such explicit avoidance conclusion.

A small generic extension resolves this. Add the coordinate avoidance cost

\[
 \operatorname{avoidCost}(f)=\sum_{a\in V(F)}1_{\{f(a)\in Y\}}.
\]

Its weighted expectation is exactly

\[
 |V(F)|\sum_{y\in Y}x_y.
\]

The proof of the existing pinned-sampling theorem then applies to
`pinnedFailureCost + avoidCost`. A sufficient hypothesis is

\[
 |S|\,|V(F)|\,e(F)\,(r-1)!\varepsilon
 +|V(F)|\sum_{y\in Y}x_y
 <t_x(F,G),
\]

and the conclusion additionally gives `f(a) ∉ Y` for every source vertex.
For uniform weights this extra cost is `(s+4)|Y|/N`. Keep the ambient vertex
type unchanged: prescribed roots in `Y` still need to be available for
pinned replacements.

This generic addition must be proved, not inferred from the old theorem's
conclusion. It is a reusable finite counting lemma, and would implement the
manuscript's literal “outside the bounded set” assertion without changing
the main argument. The direct finite formula (3) remains an independent
check of the constants and of the unused-root-coordinate factor.

## 8. The subsequent finite vertex-extension witness

This section records how the replacement conclusion feeds the finite
obstruction argument. It is independent of any asymptotic compactness theorem.

Let `H₊` be an `r`-graph with a distinguished vertex `v`, and suppose
`G = H₊ - v` has the fixed canonical presentation above. Let `𝒜` be the
finite inner forbidden family, assume its members have no isolated vertices,
and put

\[
 d_* = \max\bigl(\{1\}\cup\{e(A):A\in\mathcal A\}\bigr),\qquad
 h=(s+1)r d_*.
\]

The no-isolated-vertices condition is justified in the manuscript by first
deleting isolated vertices from the input forbidden graphs and then taking
their homomorphic images. Its preservation under those homomorphic images
should remain explicit in Lean. Without this condition, a support bound
depending only on the number of edges would need an extra term for isolated
vertices of a forbidden graph.

Assume that no assignment of `v` to one of the `s` old root roles or to the
data role extends the fixed presentation to a valid presentation of `H₊`.
There are precisely `s+1` role attempts. For each attempt choose a failure
witness as follows.

### 8.1 A bounded witness for each attempted role

If an edge has incorrect role counts, retain that actual edge of `H₊`.
It uses at most `r` old vertices, so its old support has size at most
`r d_*`.

Otherwise all edges have the correct counts, but the actual projected data
graph contains a copy of some `A ∈ 𝒜`. For **each edge** of that forbidden
copy, choose an actual edge of `H₊` that projects to it, and retain every
chosen lift. There are at most `e(A) ≤ d_*` selected outer edges, whose old
support has size at most `r d_*`.

This selection must include lifts of both old and newly created projected
triples. Merely retaining edges through `v` would not preserve the
obstruction inside the eventual small graph. As `A` has no isolated
vertices, every vertex of the forbidden copy lies in one of the chosen
projected edges, so it is also retained.

Let `X` be the union of the old supports of the witnesses for all `s+1`
attempted roles. Then

\[
 |X|\le(s+1)r d_*=h.
 \tag{18}
\]

Each witness is preserved whenever all its retained old vertices preserve
their prescribed roles and `v` is assigned that attempted role. This is the
only witness-persistence statement needed later.

### 8.2 Attach incident edges to the old data witnesses

For every `x ∈ X ∩ D`, choose an old edge `E_x ∈ E(G)` containing `x`.
Positive minimum degree of `G` guarantees these choices in the manuscript
application. For a finite implementation, it suffices to assume the stated
incidence property for these particular data vertices and derive it from
minimum degree separately.

Define

\[
 Y=(X\setminus D)\cup\bigcup_{x\in X\cap D}E_x.
\]

Because `x ∈ E_x`, this set contains all of `X`. Its cardinality satisfies

\[
\begin{aligned}
 |Y|
 &\le |X\setminus D|+r|X\cap D|\\
 &\le r|X|\le rh.
\end{aligned}
 \tag{19}
\]

This definition gives the desired factor `r`. The coarser estimate from
`Y = X ∪ ⋃ E_x` would initially give `|X|+r|X∩D|`, which is too weak for
the manuscript's stated cutoff unless one also subtracts the already
included vertices `x`.

### 8.3 Use one common frame to pin every retained old role

Apply the finite replacement theorem to this `Y`. Let `S` be its `s` root
representatives and `Q` its four data vertices. Let `Q₊` be the subgraph of
`H₊` induced by

\[
 U=Y\cup S\cup Q\cup\{v\}.
\]

This contains all failure witnesses, all chosen old incident edges, and all
common and replacement frames. Suppose, for contradiction, that `Q₊` has
some canonical presentation. The old fixed presentation is not assumed to
extend to `Q₊`.

1. The common frame pins `S` to the `s` root roles in the new presentation,
   up to one permutation `σ` of the roles. This follows from
   `lem:ss-rigid-frame`, because `K₄⁽³⁾` has no exact transversal.
2. For `y ∈ Y ∩ R_i`, use its replacement frame. Its other `s-1` root
   representatives are the already pinned representatives in roles
   `σ(j)`, `j ≠ i`. Frame rigidity therefore forces `y` to the remaining
   root role `σ(i)`. This also covers `s=1`, when there is only one possible
   root role.
3. For `x ∈ X ∩ D`, the retained edge `E_x` has its old representative in
   each root role. All these root vertices belong to `Y` and were pinned
   in the preceding step. An edge of a canonical presentation uses each
   root role exactly once, so all its other vertices, including `x`, must
   occupy the data role.

Thus every vertex of `X` has its old role, after the same permutation `σ`
of root names. The new vertex `v` occupies some root or data role. Undoing
`σ` identifies one of the `s+1` original role attempts. Its retained
failure witness survives by Section 8.1 and contradicts this canonical
presentation of `Q₊`.

Therefore `Q₊` is noncanonical. Furthermore,

\[
 |V(Q_+)|\le |Y|+s+4+1\le rh+s+5.
 \tag{20}
\]

For the family containing every noncanonical `r`-graph up to this order,
`Q₊` is a forbidden subgraph of `H₊`. This proves the finite contradiction
needed for vertex extendability once the finite replacement criterion has
been established at the relevant large orders.

The role-pinning proof needs no independent frame for different witnesses:
all designated replacement frames share the same data vertices and all
unchanged roots. This is why their total vertex cost is `s+4`, rather than
the number of replacements times `r+1`.

### 8.4 Additional interfaces for this finite witness argument

| Proposed interface | What must actually be established |
|---|---|
| `role_failure_witness` | From invalidity of one extended presentation, choose a wrong-profile edge or all actual lifts of an inner forbidden copy; bound old support by `r*d_*` |
| `all_roles_witness` | Take the union over the `s+1` roles and obtain (18) |
| `attach_data_incident_edges` | Construct `Y ⊇ X` and prove (19) using `x ∈ E_x` |
| `replacement_frame_pins_root` | Two frames sharing the four data vertices and the other `s-1` roots force the replacement vertex into the same root role |
| `incident_edge_pins_data` | Once every root vertex of `E_x` is pinned, the canonical edge profile forces `x` to be data |
| `small_noncanonical_extension_witness` | Restrict to `U`; prove witness persistence, noncanonicity, and (20) |

These are finite statements about actual graph edges, not assumptions that
the desired vertex extension or the whole Theorem 9.1 already holds.
