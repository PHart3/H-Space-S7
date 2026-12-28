# Simplifications

Author: Fable-5.2

Major simplifications to the prose proofs in `proofs/` found during
formalization. Every entry is formalized. Entries follow the order of the
sources.

## Sequential colimits commute with dependent pair types (Sojakova et al., Theorem 5.1)

The paper proves this by a nested induction on the sum of sequential colimits
(its Section 6). The formalization compares universal properties instead: a
cocone under the total diagram of the fiberwise colimit is a family of cocones
under the fiber diagrams, compatible with shifting, and by the dependent
universal property of the natural numbers such a family is determined by its
first legs and coherences. No nested colimit induction is needed.

## Sequential colimits of connected types (Sojakova et al., Corollary 7.7(3))

The paper deduces this from the fact that truncation commutes with sequential
colimits, which rests on a triple induction. The formalization uses instead
that a type is `k`-connected if and only if every map into a `k`-truncated type
is constant. A cocone with `k`-truncated vertex `Z` under a diagram of
`k`-connected types is a sequence `zₙ : Z` with identifications `zₙ ＝ zₙ₊₁`,
which is determined by `z₀`. No truncations of colimits are needed.

## Pointedness of homotopies into loop spaces (`DifferenceArgument.md`, Step 1; `Imaginaroid.md`, part 2)

Wherever the sketch needs a pointed homotopy between pointed maps into a loop
space, an unpointed homotopy suffices, by Cavallo's trick
(`cavallos-trick-H-Space'`). The identification `Ωμ (p , q) ＝ p ∙ q` then
follows from functoriality of `Ω` alone, with no path algebra.

## `m`-local types (`DifferenceArgument.md`, Steps 1 and 3)

A type is `m`-local if and only if it is local at the degree `m` map of the
circle, because maps out of the circle are free loops. Closure under dependent
products, pullbacks and equivalences then follows from the general theory of
local types and orthogonal maps in agda-unimath, with no computation of loop
spaces of pullbacks.

## `m`-locality of the telescopes (`DifferenceArgument.md`, Step 1)

The sketch computes `Ω T_m` as the colimit of `Ω F` along the power maps,
regroups them by cofinality, and cites Christensen et al., Theorem 4.20, whose
proof identifies the power map on the colimit with the shift. This
identification needs a coherence between the homotopy `Ω(deg_m) ~ P_m` and the
functoriality of powers, which is not available (for `m = 2` it involves the
Eckmann–Hilton braiding of a loop with itself). The formalization does not
compare the power map with the shift:

- **Telescope lemma.** If loops commute in every stage of a sequence `A`, then
  every morphism `A → A[1]` whose components are homotopic to the transition
  maps induces an equivalence of colimits, whatever its naturality squares.
  The fiber of the induced map over a point is the colimit of the stagewise
  fibers; these are related by a zigzag to a sequence of null-homotopic maps,
  so the fiber is contractible. Commutativity is used once, to show that
  conjugating a loop by an identification is trivial.
- **Parallel identifications.** Instead of loops in `T`, use pairs
  `ρ σ : t₀ ＝ z` with a free end point and the relative power
  `(σ ∙ ρ⁻¹)ᵐ ∙ ρ`. The type of such pairs is the colimit of the same types at
  the stages, by base change of the fiberwise colimit `z ↦ (t₀ ＝ z)` along
  itself, and the compatibility of the relative power with the colimiting
  cocone is proved by identification elimination. The fiber over `(t₀ , refl)`
  is the power map on `Ω T`.

Neither the equivalence `Ω T_m ≃ colim Ω F` nor cofinality, which the sketch
assumes without proof, is used. The statement is proved for the telescope of
`deg_m` directly rather than for a telescope of power maps on a loop space.

## The degree maps of `S³` (`DifferenceArgument.md`, Step 1 and Appendix A.1)

The sketch obtains `deg_u ∘ deg_v ~ deg_uv` by suspending the power laws of the
circle twice, and `deg_m = P_m^μ` from the correspondence between pointwise
multiplication and concatenation. The formalization derives both from one
lemma: a pointed map `g` from the circle into a loop space satisfies
`g (zᵐ) ＝ (g z)ᵐ`. Since the double transposition
`(S³ →∗ Y) ≃ (S¹ →∗ Ω²Y)` is natural in both variables and pointed maps into
loop spaces with homotopic underlying maps are equal, the double transpose of
`f ∘ deg_m` is the pointwise `m`-th power of the double transpose of `f`. The
same holds for `P_m^μ ∘ f`, by naturality in the codomain and
`Ω(P_m^μ)(q) = qᵐ`. No power laws of the circle and no functoriality of
suspension for pointed homotopies are needed, and the results are
identifications of pointed maps.

## The cover `C` is `m`-local (`DifferenceArgument.md`, Step 3)

The sketch computes `Ω²(C)` as `Π (y : Y), (y ＝ y)` and inverts the power map
pointwise. The formalization does not compute this double loop space. The type
`Y ＝ Y` embeds into `Y → Y`, which is `m`-local, and embeddings reflect
`m`-locality, so `Y ＝ Y` is `m`-local. The projection `C → 𝒰` is 0-truncated,
so it induces an embedding on loop spaces, and a map that is an equivalence on
a loop space reflects invertibility of the power map there.

## The stagewise pullbacks of degree maps (`DifferenceArgument.md`, Appendix A.2)

The sketch shows that `(u , v , p) ↦ ru + sv` is an equivalence
`Ω B_k ≃ Ω F` by inverting a Bézout matrix on `Ω F × Ω F`, for integers with
`r·3ᵏ + s·2ᵏ = 1`. This needs integer powers of loops, their laws for two
commuting loops, and Bézout coefficients for every `k`. The formalization uses
no integers and no Bézout coefficients:

- **Cartesian pairs.** Endomaps `f`, `g` of a type form a cartesian pair if
  the square of `f` against `g` is a pullback for some homotopy
  `f ∘ g ~ g ∘ f`. Cartesian pairs are closed under composition in either
  variable by pullback pasting, and so are retractions of `w ↦ (g w , f w)`.
  For a cartesian pair, every such retraction `r` gives an equivalence
  `(u , v , p) ↦ r (u , v)` from the standard pullback, since it is a
  retraction of the gap map. This is the map that ignores `p`.
- **One base case.** The squaring and cubing maps of `Ω F` form a cartesian
  pair with retraction `(u , v) ↦ v⁻¹ ∙ u`: substituting `u ＝ v ∙ x` turns
  `u² ＝ v³` into `x² ＝ v`, using commutativity once. Since
  `ω ↦ ω^(m·n)` is a composite of power maps, the power maps with exponents
  `2ʲ` and `3ᵏ` form a retractive cartesian pair for all `j`, `k`.
- **The transition maps.** A map `τ : B_k → B_{k+1}` over `deg 3` and `deg 2`
  is an equivalence whatever it does on the third component: if `r` is the
  retraction at stage `k + 1`, then `(u , v) ↦ r (u³ , v²)` is a retraction at
  stage `k`. The base points are matched by a mere identification, which
  exists because `F` is simply connected.

## The maps `j_i : T_i → T_6` (`DifferenceArgument.md`, Step 1 and Appendix A.3)

The sketch obtains `j_i` and `α_i : j_i ∘ η_i ~ η_6` by extending `η_6` along
`η_i`, using that `T_6` is `i`-local, and later identifies this pair with the
map `v_i` induced by the degree maps `deg (mⁿ)` and its computation `γ_i`, by
contractibility of the type of extensions. The formalization defines `j_i` as
the induced map and `α_i` as its computation on the first inclusion, composed
with `deg 1 ~ id`.

The restriction equivalence `(T_m → Z) ≃ (S³ → Z)` for `m`-local `Z` is an
instance of a general statement: a type that is local at every transition map
of a sequential diagram is local at the first inclusion into the colimit, by
the dependent universal property of the natural numbers.

## Sequential colimits commute with pullbacks (`DifferenceArgument.md`, Appendix A.3)

The sketch fibres the stagewise pullbacks over the product sequence `A × B`,
computes the fibres of the colimit family at points by Lemma 7.1 and
Theorem 7.4, and then identifies the resulting equivalence with the canonical
map. The formalization avoids products, points and the final identification:

- A *fiberwise cocone* under a fibred sequence `B` with vertex a family `P` over
  the colimit has a total cocone on `Σ X P`. Families whose total cocone is a
  colimit are unique, by the dependent universal property.
- The family `fiber f∞` is such a fiberwise colimit of the fibres of the `fₙ`,
  because its total cocone is the cocone of `A∞` under `Σ C (fiber f) ≃ A`.
- Fiberwise colimits are stable under base change along `Σ A G → A`. This is
  proved once, for the standard family, where the fibre sequences of the base
  change are those of the original sequence.

The pullback is `Σ (z : C∞), fiber f∞ z × fiber g∞ z`, so the two facts give the
theorem. The canonical cocone, with its coherences, is the one the construction
produces, and its legs are the expected ones by `refl`.

## Evaluation on `ℝP²` (`DifferenceArgument.md`, Appendix B.1)

The sketch argues with pointed maps: a loop `u` with `u² = 1`. The
formalization proves a general statement: for a map `f` and an `f`-local type
`Z`, evaluation at the point of the cofiber of `f` is an equivalence. It
applies because `2`-local types are local at the degree-two map of the circle.

## The double cover of `ℝP²` (`DifferenceArgument.md`, Appendix B.1; Answer A5)

The family over the cofiber is an instance of a general fiber-cofiber
construction: for `κ : T → B` and `b : B`, the cofiber of the inclusion of the
fiber carries a family with total space `fiber κ b * (b ＝ b)`. The shear map
is path algebra with free end points, and the fibers are sets because the type
of 2-element types is a 1-type.

## The pushouts `M(2,b,4)` (`DifferenceArgument.md`, Appendix B.2)

`M(p,q,r)` is the one-step pushout over three tori, as in the sketch. The
splitting lemma is proved for two spans and arbitrary pushout cocones, so it
compares the one-step pushout with the three successive fillings by two
applications, and can attach or detach a single summand in later layers. No
statement indexed by a finite family is needed.

## The three-sheeted cover of `M(2,3,4)` (`DifferenceArgument.md`, Appendix B.2, Steps 1–2; Answer B)

The sketch glues the families over each torus by comparing two maps from the
torus into the 1-type of three-element sets, and then reads the five fillings
off the flattened pushout. The formalization avoids maps into the universe on
the tori and all computations with dependent identifications:

- **The same family on both sides.** The family on the `i`-th filling circle
  is the restriction of the cover of the pants graph along the boundary map
  `∂ᵢ`. The gluing over the torus is then a family of maps
  `P u → P (sᵢ u + nᵢ t)` for one family of sets `P` over the circle. Such a
  family is a section of a family of sets over the torus, so it is determined
  by transport along the base point path and the two propositions `τˢ = τ`,
  `τⁿ = id` on the monodromy `τ`.
- **Covers are graphs.** By a flattening lemma for bouquet structures, the
  total space of a family with a chart `Fin 3 ≃ Q x₀` is freely generated by
  three vertices and one edge for every loop and sheet. Contracting edges by
  pattern matching gives the bouquet of four circles and the sums of circles
  over the filling circles.
- **Everything is compared after projecting.** Identifications in the total
  space of a family of sets are determined by their projections. So the free
  loops of the lifted boundary circles are literal edge words whose
  projections are computed in the pants graph, the table of words is path
  algebra with free end points, and the right maps `[s , n/ℓ]` of the five
  tori are identified by comparing pairs of loops in the circle.

## The two cancellations (`DifferenceArgument.md`, Appendix B.2, Step 3)

The sketch cancels the tori `A₀` and `B₀` one at a time: it splits a circle off
the graph as a wedge summand, multiplies the wedge pushout by the circle, and
pastes it with the filling. The image of the remaining tori must then be
tracked through an inclusion defined by pushout pasting. The formalization
cancels both tori at once and gets an explicit inclusion:

- **A filling `[1 , 1]` is a shear away from a product.** Let `χ : V → 𝕊¹`
  restrict to the identity on the filled circles `∂ᵢ`. The equivalences
  `(w , t) ↦ (w , χ w · t)` of `V × 𝕊¹` and `(u , t) ↦ (u , u · t)` of the tori
  turn the span of the fillings into the product with the circle of the span
  `V ← I × 𝕊¹ → I`. So the filled type is `U × 𝕊¹`, where `U` is `V` with a disk
  attached along every `∂ᵢ`, and the inclusion is `(w , t) ↦ (q w , χ w · t)`.
  No wedge decomposition of the graph and no pasting is used.
- **Attaching disks along generators.** A map out of `U` is a map `f` out of `V`
  with `ap f wᵢ ＝ refl` for the free loops `wᵢ` of the circles, because a
  null-homotopy of a map out of the circle with free loop `(x , l)` is an
  identification `l ＝ refl`. If the `wᵢ` are generators of a bouquet indexed
  by `I + B`, the remaining data is a bouquet structure indexed by `B`. The
  basis change of the sketch is used once, to make `ξ₄ ξ₂` a generator.
- **Detaching a summand.** For a pushout `P` of the first summand of a
  coproduct span, sending a cocone under `P ← S₂ → Y₂` to the cocone under the
  coproduct span is an equivalence on cocones with any vertex. Its inverse
  turns a given pushout of the coproduct span into a pushout of the second
  span, and the inclusion of `Y₂` is the given one up to a homotopy that comes
  from the inverse law. This is how the inclusion of the third filling circle
  is carried through the cancellation (Answer A1).

The pairs of loops of the three remaining tori are computed by one lemma for
maps of the form `(u , t) ↦ (g (∂ u) , χ (∂ u) · t)`.

## The equivalence `M(2,2,4) ≃ Σ M(2,3,4) Q` (`DifferenceArgument.md`, Appendix B.2, Step 4)

The basis change, the removal of the windings and the change of trivialization
are one equivalence of spans, from the defining span of `M(2,2,4)` to the span
of three tori of Step 3. On `(𝕊¹ ∨ 𝕊¹) × 𝕊¹` it is the map
`(w , t) ↦ (β w , χ w · t)`, where `β` and `χ` are defined by the universal
property of the wedge of two circles, so that their values on the three
boundary loops are known. On the first torus it is `(u , t) ↦ (u , t · u · u)`,
and it is the identity on the other two tori and on the three circles. No
second basis `U , V` and no shear on the third torus are used.

Each square of maps out of a torus is proved by comparing pairs of loops in a
1-type. Since the equivalence of spans is the identity on the circles, the
homotopy on the third filling circle is the composite of the computation rule
of the cogap with the homotopies of Steps 1–3.

## Simple connectedness of `ℝP² ⊔_A C` (`DifferenceArgument.md`, Appendix B.2, item 3; Answer A1)

The answer computes the pointed maps from `ℝP²`, `A` and `C` into a 1-type by
loop presentations and contracts the type of pointed maps out of the pushout.
The formalization uses no presentation and shows directly that every map `φ`
from the pushout into a 1-type `D` is null-homotopic:

- **Connected maps.** For a pushout of `f : S → X` and `g : S → Y` with `f` a
  `k`-connected map, a map `φ` into a `(k+1)`-truncated type is null-homotopic
  as soon as its restriction to `Y` is: the null-homotopy on `X` is defined on
  the elements `f s` by the gluing equation, since its values lie in
  `k`-truncated types. The fibers of the circle bundle `q : A → ℝP²` are
  circles, so only the restriction of `φ` to `C` matters. No image of a
  generator under `q` or `p` is computed.
- **Pointed 0-connected spans.** If `S` is 0-connected and pointed and `D` is a
  1-type, `φ` is null-homotopic as soon as its restrictions to `X` and `Y`
  are, because the gluing equation is a proposition. This applies to the
  second filling of `C`, a pushout of two circles under a circle, and to the
  third filling, a pushout under a torus.
- **The algebra.** The restriction of `φ` to the third filling circle of `C`
  is null-homotopic by the homotopies `p ∘ i₃ ~ i₃` and `q ∘ i₃ ~ const`. So
  `φ` sends both loops `(x γ y γ⁻¹)⁻¹` and `x²` of the third boundary torus to
  reflexivity. With `x² γ ＝ γ y³` this makes the images of `x` and `y`
  trivial. The statement holds for `M(2 , 3 , r)` and every `r`.

This statement about maps into 1-types is used directly, so connectedness of the
pushout is never needed.

## The squares of truncation units are pullbacks (`DifferenceArgument.md`, Appendix B.2, "Glue the families")

The sketch extends the classifier of a map with `n`-truncated fibres along the
unit of the `(n+1)`-truncation and recognizes the total space of the extended
family as a truncation. The formalization does not extend any classifier. For
a commuting square whose vertical maps are `(k+1)`-connected maps into
`(k+1)`-truncated types and whose upper map is `k`-truncated, the map between
the fibers of the vertical maps is a `k`-truncated map between
`(k+1)`-connected types, hence an equivalence: its fibers are
`k`-truncations of identity types of a `(k+1)`-connected type. This applies to
`q` with `k = 1`, using that the unit `A → ‖A‖₁` is 2-connected, and to `p`
with `k = 0`.

## The circle bundle over `ℝP²` (Answer A2)

The answer constructs pointed charts `τ_u : S¹ ≃ D(2u)` by the dependent
eliminator of the circle, which requires an identification of equivalences
built from `I² = id`, and then computes the loops of `(u , t) ↦ (2u , τ_u t)`
through this eliminator. The formalization does not compute with dependent
identifications of equivalences:

- The total space of `D ∘ (u ↦ 2u)` is charted by a map from the torus that
  is defined by its free loops `(vertex t , edge t ∙ ap vertex (N t))`, where
  `N : I ∘ I ~ id` has the canonical value at the base point. Its pair of
  loops is known by construction.
- The chart is homotopic to a fiberwise map by transport along a homotopy
  `pr1 ∘ chart ~ pr1`, and this fiberwise map is the chart of `D` over the
  base point. So it is a fiberwise equivalence by connectedness, and it is the
  trivialization `τ` used in the gluing `v ↦ u⁴ · (τ u)⁻¹ v`.
- The loops of the left map are computed by two general lemmas about lifts
  `eq-pair-Σ p refl` of identifications, proved with free end points: the map
  of total spaces over `∂` sends the lift of `p` to the lift of `ω` when
  `ap ∂ p` is `ω` up to the base point paths, and the lift of `p ∙ q` is the
  concatenation of the lifts.

## `π₂ A = 0` (Answer A4)

The answer computes `π₂ S² ≅ ℤ` from the Hopf map and concludes that the
connecting homomorphism `π₂ ℝP² → ℤ` is multiplication by a nonzero integer.
The formalization uses neither the surjectivity of `π₂ S² → ℤ` nor a generator
of `π₂ S²`, and it does not set-truncate the double loop spaces:

- **Two additive maps.** The winding numbers of the connecting maps of the Hopf
  fibration and of the circle bundle (pulled back along the double cover of
  `ℝP²`) are additive maps `φ ψ : Ω² S² → ℤ`. The first has merely trivial
  kernel, because its kernel is `Ω² S³`. The second is nonzero at some `α₁`.
  For a double loop `α` with `ψ α ＝ 0`, the double loop
  `γ := α ^ (φ α₁) ∙ α₁ ^ (- φ α)` has `φ γ ＝ 0`, so it is merely constant,
  and `0 ＝ ψ γ ＝ - φ α · ψ α₁` gives `φ α ＝ 0`.
- **The connecting map directly.** For a family `P` over `B` the map
  `p ↦ (tr P p a₀ , eq-pair-Σ p refl)` is an equivalence from `Ω B` to the fiber
  of the inclusion of `P b₀`, and its first component is the connecting map by
  definition. So a loop of the fiber that is trivial in the total space is the
  image of a double loop of the base under one application of the inverse of
  an embedding, with no further fiber sequences.
- **`r⁸ ＝ 1` by conjugation.** With `z` the loop of the fiber and `j'` the
  image of `j`, the relation `(z ∙ j') ∙ z ＝ j'` says that transport of loops
  along `j'` inverts `z`, and it fixes `j' ∙ j' ＝ z⁴`. Since transport along an
  identification commutes with powers by identification elimination,
  `z⁻⁴ ＝ z⁴`. The two legs of the pushout are compared through their pairs of
  loops, so no van Kampen theorem is used.
- **Additivity of the winding number.** Transport in the universal cover along
  a loop commutes with transport along the loop homotopy of the circle, hence
  with the successor, so it is a translation of `ℤ`.

The statement `‖A‖₂ ≃ ‖A‖₁` then follows from a general fact: a 0-connected
type with a 0-connected double loop space has a 1-truncated 2-truncation.

## `K ≃ W'` (`DifferenceArgument.md`, Appendix B.2)

The data of a map out of `K` is taken to be loops `r`, `j` with
`(r ∙ j) ∙ r ＝ j` instead of `j ∙ r ＝ r⁻¹ ∙ j`, and the data of a map out of
`W'` keeps both base points and the identification between them. With these
choices the substitution `r := y⁻¹ ∙ x` and the three naturality statements
are single identification eliminations, after generalizing all end points.

The identification of the legs of `A ≃ K ⊔_{T²} S¹` does not use that `K` is a
1-type. The loops of both legs are computed directly, from the loops of the
third boundary torus in `W'` and the effect of the shear map of the torus.

## Finite wedges of circles are 1-types (`DifferenceArgument.md`, Appendix B.2; Kraus–Altenkirch)

Reduced words are defined by recursion on their length, together with the
predicate "starts with the letter `y`", instead of as lists with a reducedness
condition. Multiplication by a generator is then an equivalence by construction:
it is the composite of two decompositions of the type of reduced words with
respect to a letter. The total space of the family of codes is contracted by
the dependent universal property of the natural numbers applied to the length,
since every word of length `n + 1` is joined by exactly one edge to a word of
length `n`. No normalization of words and no decoding map are needed.

## The pointed mapping theorem (`questions/SKETCH-ANSWERS.md`, A3)

The degree one step and the higher steps are instances of one statement: if `X`
is connected and pointed maps `Ω X →∗ Ω Y` form a set, then the fiber of looping
at `α` is contractible as soon as `α q ＝ α (q ∙ p) ∙ (α p)⁻¹` as pointed maps.
Paths are based at the base point, `h : (x₀ ＝ a) → (y₀ ＝ b)`, so that the
pointing of `q ↦ h (q ∙ p) ∙ (h p)⁻¹` is a single inverse law. The comparison
of the fiber with sections of the family `P` is a composite of library
equivalences, so no inverse map is constructed. Iterated loop spaces are taken
on the inside (`iterated-loop-space'`, with `Ωⁿ⁺¹ X := Ωⁿ (Ω X)`), which makes
the induction immediate.

## Eilenberg–Mac Lane spaces (`questions/SKETCH-ANSWERS.md`, A3)

The delooping of `X := K(A , n)` is the type of banded types
`Σ Y , ‖X ≃ Y‖₀` of Buchholtz–Christensen–Flaten–Rijke instead of the type of
connected types with a marking of the top loop group at every point. Its loop
space is the connected component of the identity in `X → X`, and evaluation at
the base point is an equivalence from this component to `X` as soon as pointed
maps `X →∗ X` form a set and every loop of `X` is merely the value of a
homotopy `id ~ id`. The latter holds because loops are merely constant in
degrees at least two, and by commutativity in degree one. No markings and no
structure identity principle are needed, and the loop space of the delooping
is computed without the mapping theorem. Its looping step is still used to
compare the truncated suspension with the delooping.

No addition on `K(A , n)` is defined: the group operation on cohomology comes
from concatenation of loops in `K(A , n+1)`, as described in the next section.
Iterated loops of products are not needed.

Recognition does not assume that the type is truncated: a pointed map between
`n`-connected types that is an equivalence on `(n+1)`-fold loop spaces is an
equivalence, by induction from the case of 0-connected types.

## Cohomology and the Mayer–Vietoris sequence (`questions/SKETCH-ANSWERS.md`, A6)

Cohomology is the set truncation `Hⁿ(X ; A) := ║ Zⁿ(X ; A) ║₀` of the type of
cocycles `Zⁿ(X ; A) := Ω (X → K(A , n+1))`, the loop space of the function
type at the constant map. The types `Zⁿ⁺¹(X ; A)` and `X → K(A , n+1)` are
equivalent, and so are `Z⁰(X ; A)` and `X → A`, so the underlying sets are
those of the sketch. The group operation is the truncation of concatenation
of loops; the abelian group on `║ Ω A ║₀` is built once, for any pointed type
whose loops commute. All maps are truncations of actions on loops of maps
between function types, which preserve concatenation.

The Mayer–Vietoris sequence of a pushout is first built for cocycles, as the
sequence of loop spaces of the family `(u , v) ↦ u ∘ f ~ v ∘ g` over
`(A → Y) × (B → Y)`, whose total space is `X → Y` and whose fiber at the
constant maps is `S → Ω Y`. There a loop identified with the constant loop
has a constructed preimage. Exactness for cohomology follows by truncation
induction and effectiveness of the unit of the set truncation, and gives
mere existence of preimages.

Naturality of the connecting map, in pointed maps of coefficients and in
morphisms of spans, and of the splitting for `X × 𝕊¹` is proved from an
unpointed homotopy between the underlying maps of function types: two pointed
maps with homotopic underlying maps have the same action on loops when loops
of the codomain commute. No pasting of pointed homotopies is needed.

The splitting `Zⁿ⁺¹(X) × Zⁿ(X) ≃ Zⁿ⁺¹(X × 𝕊¹)`, whose truncation is the
splitting of cohomology, does not trivialize the family
of free loops by translation. Maps `X × 𝕊¹ → Y` form the total space of the
family `u ↦ ((x : X) → u x ＝ u x)` over `X → Y`, which has the section
`refl-htpy`, and the loop space of the total space of a family with a section
is the product of the loop spaces of the base and of the fiber. Additivity
follows from commutativity of concatenation.

## The cohomology tables (`DifferenceArgument.md`, Appendix B.4)

The tables are stated through maps to and from powers of `Γ := H¹(𝕊¹ ; G)`
with their kernels and images, not through the groups `Γ[2]` and `Γ/2Γ`. The
group `Γ` is identified with `G` by an additive bijection natural in `G`.

Loop additivity on `H¹` does not use the pinch map `𝕊¹ → 𝕊¹ ∨ 𝕊¹`: on the
torus a class of degree one restricts on the diagonal to the sum of its
restrictions to the axes, which gives the action of `t ↦ tᵏ` and of the maps
`[s , n]` from the torus to the circle.

For every `M(p , q , r)`, degree-one classes have coordinates in `Γ⁶` by
restriction to circles, and the Mayer–Vietoris sequence identifies `H¹` with
the kernel and `H²` with the cokernel of one tuple of integer linear
expressions. No Smith normal form is computed. For `M(2,2,4)` and `M(2,3,4)`
the reduction to `Γ²` and `Γ` is given by explicit integer matrices, and the
identities between them are coefficient identities of integer linear
expressions that hold by `refl`.

A surjective homomorphism `Γ → H³(M(p , q , r))` is constructed for all `p`,
`q`, `r`: the connecting map from `H²` of the three tori is surjective and
vanishes on the classes whose three coordinates sum to zero. Its injectivity is
not needed.

## The restriction maps (`DifferenceArgument.md`, Appendix B.5)

The fibre of the map `K(ℤ , 2) → K(ℤ , 2)` induced by doubling is not
identified with `K(ℤ/2 , 1)`. The map is 1-truncated because doubling is
injective, and a map from a type whose maps into 1-types are merely
null-homotopic lifts along a 1-truncated map as soon as its composite is
null-homotopic. This gives `H²(E ; ℤ) = 0` from `2 · H²(E ; ℤ) = 0`.

The matrices of `d₁` and `d₂` are not computed. Their entries are read off
from the coefficient groups `ℤ/2` and `ℤ`, where they exist merely, and they
describe `d₁` and `d₂` for every coefficient group by naturality. Vanishing of
`H¹(E ; ℤ/2)` and `H²(E ; ℤ)` shows that each matrix reflects evenness, hence
has odd determinant. Injectivity and surjectivity then follow from the
adjugate formulas, without the isomorphisms with `Γ[2]` and `Γ/2Γ`.

In degree three no five-torus presentation of `H³` of the cover is built. A
class that restricts to zero comes from a class on the five tori, and it
suffices to know how differences of classes on the two sides restrict to the
five tori and that the second torus of `M(2,3,4)` is covered by the third of
them alone.

## From cohomology to evaluation (`DifferenceArgument.md`, Appendix B.6)

The section property `D_n` is stated for all truncation levels as projectivity
for `k`-connected types, with `k = n − 1`. Finite sets and the presentation of
the circle as a pushout of two points are not used: the circle, and the product
of a type with the circle, are handled by the induction principle of the
circle.

The connected covers of `║Z║₄` are not used. By induction on `k`, every map from
`E₃` into a `k`-truncated `3`-local type `W` is merely null-homotopic: its
composite into `║W║ₖ₋₁` is merely null-homotopic, because truncations of
power-local types are power-local, and the map then factors through a fiber of
the unit `W → ║W║ₖ₋₁`. This fiber is `(k−1)`-connected, `k`-truncated and
`3`-local, hence an Eilenberg–Mac Lane space of a group on which `3` is
invertible. The homotopy groups of `Z` do not appear.

The theorem is proved for any type `X` and any `m` and `n` from three
hypotheses: maps from `X` into 1-types are merely null-homotopic, `Hᵏ⁺²(X ; A)`
vanishes for `k < n` when `m` is invertible on `A`, and `X` is projective for
`n`-connected types.

## Sections of local families (`DifferenceArgument.md`, Step 3)

Only the fiber over the base point is assumed to be `m`-local. The family over
`E₂` is given as the restriction of a family over `E₃`.

## Compatible pairs (`DifferenceArgument.md`, Step 4)

The statement is proved for maps `N → W → W'` of arbitrary types such that `T₂`
and `T₆` are local at the first map and `T₃` is local at the composite. The
first map is then orthogonal to `η₃`, as a base change of `j₂`, and pasting the
orthogonality square with the pullback of compatible pairs gives directly that
`(t , s , h) ↦ s ∘ i` is an equivalence. The pullback over `S₂ⁿ(T₆)` and the
comparison of the two triples are not used.

## The inverse laws (`Imaginaroid.md`, Part 2)

The law `x R₃(x) = 1` uses one transposition: the transpose of
`x ↦ μ(f(x), f(R x))` is `x ↦ p · p⁻¹`. For `x x* = 1`, one transposition turns
`Σ R₂` into `R₂` and the product into concatenation, and the same lemma applies
to the loop space with concatenation. The action of `R₃` on `S¹ →∗ Ω² X` and
the identification of `Ω(inv)` with inversion are not used.

