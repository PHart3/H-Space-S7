# Progress

## Status

Done (all type-check; files are in
`agda-unimath/src/synthetic-homotopy-theory/` unless a namespace is given):

- **J1** `ternary-join-cocones`, `associativity-joins-of-types`
  (`associative-join`, with `compute-inl-inl-map-associative-join`).
- **J2** `functoriality-joins-of-types` (`equiv-join`),
  `joins-of-pointed-types` (`_*∗_`),
  `joins-and-suspensions` (`equiv-join-Fin-2-suspension : ΣA ≃ Fin 2 * A`,
  `pointed-equiv-suspension-join-join-suspension : ΣA * B ≃∗ Σ(A * B)`),
  `joins-of-spheres` (`pointed-equiv-join-sphere n m :
  Sⁿ *∗ Sᵐ ≃∗ S^(succ (m + n))`, `pointed-equiv-sphere-3-join-sphere-1`,
  `pointed-equiv-join-sphere-3-sphere-7`).
- **C1** `conjugation-and-negation-suspensions` (conjugation `= map-suspension n`,
  negation, both involutions when `n` is), `cayley-dickson-imaginaroids`
  (`Cayley-Dickson-Imaginaroid`, `Associative-Cayley-Dickson-Imaginaroid`).
  Bib key `BR16` added to `references.bib`.
- **C2** `cayley-dickson-construction`:
  `noncoherent-h-space-structure-cayley-dickson-construction A` on `ΣA * ΣA` for an
  associative imaginaroid `A`. Also `coherence-diamond-join-join-Id` (diamonds
  in joins), `join-Id-poles-suspension` (`(x ＝ N) * (x ＝ S)`), and
  `htpy-cogap-htpy-cocone` with its computation on `inl`. The conjugation law
  `(xy)* ＝ y*x*` and the involution law are not used.
- **D1** `loop-spaces-unital-pointed-multiplications`: a unital pointed
  multiplication is `μ : A ×∗ A →∗ A` with pointed unit homotopies
  (`unit-laws-pointed-map-mul-H-Space` for an H-space,
  `unit-laws-pointed-map-mul-Ω` for concatenation);
  `compute-mul-Ω-unital-pointed-mul` (`Ωμ (p , q) ＝ p ∙ q`, also `q ∙ p`),
  commutativity of loops,
  `compute-map-Ω-power-unital-pointed-mul`, `compute-map-Ω-power-nat-Ω`
  (`Ω (q ↦ qⁿ) α ＝ αⁿ`).
- **D2** `suspension-loop-space-adjunction`, for the library's
  `transpose-suspension-loop-adjunction X Y f = Ω f ∘∗ η`:
  `is-equiv-transpose-suspension-loop-adjunction`, naturality in the codomain
  and the domain (`pointed-map-suspension g`),
  `compute-mul-transpose-suspension-loop-adjunction` (pointwise products for a
  unital pointed multiplication go to pointwise concatenations),
  `htpy-reflection-transpose-suspension-loop-adjunction` (precomposition by
  `pointed-map-reflection-suspension X` goes to pointwise inversion), and
  `eq-htpy-pointed-map-Ω` (pointed maps into `Ω Y` with homotopic underlying
  maps are equal). Except for the reflection law, which is a homotopy, the
  statements are identifications of pointed maps.
- **D3** `group-laws-multiplication-circle` (`is-1-type-𝕊¹`,
  `associative-mul-𝕊¹`, `right-inverse-law-mul-𝕊¹` for `inv-𝕊¹`),
  `structured-types.involutive-right-inverses-unital-associative-operations`
  (for an involution `i` with `μ x (i x) ＝ e`: left inverses, uniqueness of
  right inverses, `i (μ x y) ＝ μ (i y) (i x)`; for I3 as well),
  `noncoherent-h-space-structure-pointed-equiv` in
  `structured-types.noncoherent-h-spaces` (transport along `A ≃∗ B`, with
  associativity; for F1 as well), `cayley-dickson-imaginaroid-0-sphere`
  (`neg-sphere-0`, `htpy-negation-sphere-1-id`,
  `associative-cayley-dickson-imaginaroid-sphere-0`) and
  `multiplication-3-sphere` (`sphere-3-H-Space : H-Space lzero` on
  `sphere-Pointed-Type 3`).
- **M1** `power-local-types`: `is-power-local m Z` (`q ↦ qᵐ` is an equivalence
  on every loop space, `m : ℕ`); equivalent to `is-local (power-int-𝕊¹ (int-ℕ m)) Z`;
  closure under equivalences, Π, function types and pullbacks
  (`is-power-local-is-pullback`, through orthogonal maps);
  `is-power-local-is-equiv-power-nat-Ω-is-0-connected` and
  `is-power-local-is-equiv-power-nat-Ω²-is-0-connected-Ω`. Also
  `compute-power-int-ℕ-Ω` in `powers-of-loops`.
- **M2** `is-local-degree-map-sphere-3-is-power-local m Z H :
  is-local (degree-map-sphere-3 m) Z` in `degree-maps-3-sphere`, from
  `is-local-Id` (`types-local-at-maps`: identity types of `f`-local types are
  `f`-local) and `types-local-at-suspensions-of-maps`
  (`is-local-map-suspension-is-local-Id`: a type with `f`-local identity types
  is local at `map-suspension f`).
- **T1** `telescopes-degree-maps-3-sphere`, for all `m m' : ℕ`:
  `telescope-degree-map-sphere-3 m` (the standard sequential colimit of
  `sequential-diagram-degree-map-sphere-3 m`),
  `inclusion-telescope-degree-map-sphere-3 m` (`η_m`, the first map of the
  standard cocone), `is-power-local-telescope-…` (`T_m` is `m`-local),
  `is-power-local-right-factor-telescope-…` (`T_(m·m')` is `m'`-local),
  `is-local-inclusion-telescope-degree-map-sphere-3-is-power-local m Z H :
  is-local η_m Z`, `map-telescope-degree-map-sphere-3 m m' : T_m' → T_(m·m')`
  (induced by `hom-exp-degree-map-sphere-3 m m'`) and
  `htpy-inclusion-map-telescope-degree-map-sphere-3 m m' : j ∘ η_m' ~ η_(m·m')`,
  which is `K₀ ∙h (η ·l htpy-id-degree-map-sphere-3)` for the homotopy of
  cocones `K` of the induced map. Supporting:
  `types-local-at-transition-maps-sequential-diagrams`
  (`is-local-first-map-cocone-sequential-colimit`: a type local at all
  transition maps is local at the first inclusion into the colimit),
  `is-power-local-{left,right}-factor-mul` (`power-local-types`),
  `htpy-id-degree-map-sphere-3` (`degree-maps-3-sphere`).
- **T2** `pullbacks-degree-maps-3-sphere`:
  `sequential-diagram-degree-map-sphere-3 m` (the diagram of `deg m`, as a
  `sequential-diagram-pointed-endomap`), `hom-exp-degree-map-sphere-3 m m'`
  (components `deg (mⁿ)`, from the diagram of `deg m'` to that of
  `deg (m *ℕ m')`), `standard-pullback-sequential-diagram-degree-map-sphere-3`
  (stages `standard-pullback (deg 2ⁿ) (deg 3ⁿ)`) and
  `is-equiv-map-standard-pullback-sequential-diagram-degree-map-sphere-3`.
  Also `is-1-connected-sphere-3`, `is-0-connected-sphere-3`,
  `commutative-mul-Ω-sphere-3`. Supporting files:
  - `foundation/cartesian-pairs-of-endomaps` (`is-cartesian-pair-endomaps f g`,
    `retractive-cartesian-pair-endomaps f g`, closure under swap, identity and
    composition; a retraction of `w ↦ (g w , f w)` gives an equivalence
    `standard-pullback f g → X`);
  - `cartesian-pairs-of-power-maps-of-loops`
    (`retractive-cartesian-pair-power-nat-Ω-exp-2-exp-3` for commuting loops);
  - `structured-types/standard-pullbacks-pointed-maps`,
    `loop-spaces-standard-pullbacks`
    (`map-Ω-standard-pullback-pointed-map f g : Ω (A ×_X B) →
    standard-pullback (map-Ω f) (map-Ω g)` is an equivalence with projections
    `ap pr1`, `ap (pr1 ∘ pr2)`);
  - `equivalences-standard-pullbacks-pointed-endomaps`
    (`is-equiv-map-standard-pullback-pointed-endomap`: a map of standard
    pullbacks of pointed endomaps over `α`, `β` is an equivalence, with no
    condition on the third component).
  Added to library files: `is-connected-sphere` (`spheres`),
  `is-equiv-is-equiv-ap-is-0-connected` (`0-connected-types`),
  `is-equiv-Eq-eq-standard-pullback` and the projections of
  `Eq-eq-standard-pullback` (`standard-pullbacks`).
- **M3** `simply-connected-cover-universe`:
  `simply-connected-cover-universe Y := fiber unit-trunc (unit-trunc Y)` at
  truncation level 1, its point `(Y , refl)`, 1-connectedness, and
  `is-power-local-simply-connected-cover-universe`. In `power-local-types`:
  `is-equiv-power-nat-Ω-is-equiv-ap` (a map that is an equivalence on a loop
  space reflects invertibility of the power map) and `is-power-local-is-emb`.
- **Q1** Sojakova–van Doorn–Rijke §4–7, without the nested induction of §6:
  - `elementary-number-theory/dependent-universal-property-natural-numbers`
    (ℕ-recursion data is determined by its value at `0`, also for torsorial
    relations);
  - `fiberwise-colimits-dependent-sequential-diagrams` (`C k n y`, with
    `C (k+1) n y = C k (n+1) (a y)`; the descent data `B∞`);
  - `total-spaces-fiberwise-colimits-dependent-sequential-diagrams`
    (the main step of Theorem 5.1; the theorem itself is
    `up-total-cocone-fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram`
    in `coherent-families-of-cocones-under-fiber-sequential-diagrams`);
  - `points-sequential-diagrams` (`point-sequential-diagram A` is `(p , α)` with
    `α n : a (p n) ＝ p (n+1)`, and the dependent diagram `Bₙ y := (p n ＝ y)`).
  Theorem 7.4 and Corollary 7.5 (identity types and loop spaces of sequential
  colimits) and cofinality are not used by the final goal and are not in the
  library.
- **B4** (all in `synthetic-homotopy-theory/`):
  - `power-maps-circle` (`power-int-𝕊¹`, `map-torus-𝕊¹ s n`, and
    `unit-map-torus-𝕊¹ n` for `[1 , n]`), `powers-of-loops`
    (`power-int-add-Ω`), `multiplication-circle`
    (`coherence-unit-laws-mul-𝕊¹`).
  - `finite-seifert-types`: `finite-Seifert-type p q r` by three successive
    fillings of `pants-graph × 𝕊¹`; `up-second-filling-finite-Seifert-type`
    (the second filling is a pushout of `𝕊¹ <- 𝕊¹ -> 𝕊¹` along
    `t ↦ [1 , p] (base , t)` and `t ↦ [1 , q] (base , t)`).
  - `cartesian-products-of-pushouts` (`- × Y` preserves pushouts).
  - `inversion-mapping-torus-circle`: `K`, `inverted-free-loop Z`
    (`(z , r , j)` with `(r ∙ j) ∙ r ＝ j`), the equivalence
    `ev-inverted-free-loop-inversion-mapping-torus-𝕊¹`, its naturality, and
    the point and loops `r`, `j` of `K`.
  - `double-mobius-band`: `pair-of-free-loops-with-equal-squares Z`, its
    universal property for any pushout of two degree-two maps of the circle,
    the natural equivalence to inverted free loops, and the equivalence
    `map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ : P → K`.
  - `maps-out-of-torus`: `Eq-pair-of-loops-map-torus F z ω₁ ω₂`, postcomposition,
    change of base point, `shear-torus` (`(u , v) ↦ (v , u · v)`) and its effect
    `(ω₁ , ω₂) ↦ (ω₂ , ω₁ ∙ ω₂)`, the loops of `map-torus-𝕊¹`.
  - `finite-seifert-type-2-2-4`: the third boundary torus in the second filling
    has loops `((x ∙ y)⁻¹ , xᵖ)`;
    `up-inversion-mapping-torus-finite-Seifert-type-2-2-4`: the third filling
    is a pushout of `f` and `g`, with `f : 𝕊¹ × 𝕊¹ → K` of loops
    `(j ∙ j , r)` and `g : 𝕊¹ × 𝕊¹ → 𝕊¹` of loops `(loop⁴ , loop)`.

- **T3** `fracture-square-telescopes-degree-maps-3-sphere`:
  `cone-fracture-square-telescope-degree-map-sphere-3` (the cone
  `(η₃ , η₂ , α₃ ∙h inv-htpy α₂)` over `j₃ = map-telescope-degree-map-sphere-3
  2 3` and `j₂ = map-telescope-degree-map-sphere-3 3 2`),
  `is-pullback-cone-fracture-square-telescope-degree-map-sphere-3`.
- **B5** `total-space-three-sheeted-cover-finite-seifert-type-2-3-4`:
  `map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4`
  (the equivalence `θ : M(2,2,4) → Σ M(2,3,4) Q`, the cogap of
  `cocone-finite-Seifert-type-2-2-4-total-space-…`, which has the universal
  property `up-cocone-…` on the defining span of `M(2,2,4)`),
  `map-three-sheeted-cover-finite-Seifert-type-2-3-4` (`p := pr1 ∘ θ`) and
  `htpy-third-filling-circle-map-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  (t : 𝕊¹) → p (inr (inr t)) ＝ inr (inr t)`. The equivalence of spans is
  `sheared-map-product-𝕊¹ β χ'` on `pants-graph × 𝕊¹`
  (`map-pants-graph-reduced-…` sends the two loops to `b⁻¹ a⁻¹` and `a`;
  `winding-map-pants-graph` sends them to `loop` and `refl`), two transposed
  shears on the first torus and the identity elsewhere. `maps-out-of-torus`
  gained `transposed-shear-torus` (`(u , v) ↦ (u , v · u)`) with
  `Eq-pair-of-loops-map-torus-comp-transposed-shear-torus`
  (`(ω₁ , ω₂) ↦ (ω₁ ∙ ω₂ , ω₂)`).
- **Q2** `sequential-colimits-of-connected-types`
  (`is-connected-sequential-colimit`) and, for pullbacks:
  - `fiberwise-cocones-under-dependent-sequential-diagrams`: a fiberwise cocone
    under `B` over a cocone `c` with vertex `P : X → 𝒰` is maps
    `Bₙ y → P (iₙ y)` with `tr P (Hₙ y) (j z) ＝ j (b z)`; its total cocone lies
    on `Σ X P`. If the total cocone is a colimit, postcomposition
    `((x : X) → P x → P' x) → fiberwise cocones on P'` is an equivalence, so
    fiberwise colimits are unique
    (`map-universal-property-fiberwise-cocone-dependent-sequential-diagram`).
  - `coherent-families-of-cocones-under-fiber-sequential-diagrams`: colimiting
    cocones `L n y` under the fiber diagrams with vertices `P (iₙ y)` and
    identifications `tr P (Hₙ y) ∘ (L n y)[1] ＝ L (n + 1) (aₙ y)` make the total
    cocone a colimit (from Theorem 5.1, for `P` in the universe of `B`). The
    standard family carries such data
    (`fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram`).
  - `base-change-fiberwise-colimits-total-sequential-diagrams`: for fiberwise
    colimits `P` of `G` and `Q` of `D`, the family `(x , p) ↦ Q x` is the
    fiberwise colimit of `(y , g) ↦ Dₙ y` over `Σ A G`.
  - `fibers-of-maps-sequential-colimits`: `fiber-hom-sequential-diagram f`, and
    `fiber f∞` is its fiberwise colimit (any colimiting cocones, any `f∞` with
    a homotopy of cocones `K`).
  - `pullbacks-sequential-colimits`:
    `standard-pullback-hom-sequential-diagram f g`,
    `cocone-standard-pullback-map-cocone-hom-sequential-diagram` on
    `standard-pullback f∞ g∞` and
    `up-cocone-standard-pullback-map-cocone-hom-sequential-diagram`. The legs
    are `(x , y , p) ↦ (i x , i y , (K x ∙ ap i p) ∙ inv (K' y ∙ refl))` by
    `refl` (`compute-map-cocone-…`).
  Added to the library files: `universal-property-sequential-colimit-htpy-cocone-sequential-diagram`,
  `htpy-cocone-map-map-cocone-hom-sequential-diagram`,
  `up-map-cocone-equiv-sequential-diagram`.
- **Q4** `power-local-sequential-colimits`:
  `is-equiv-power-nat-Ω-sequential-colimit-pointed-endomap` (for
  `d : X →∗ X` with `h : map-Ω d ~ power-nat-Ω m X` and a colimit `T` of
  `sequential-diagram-pointed-endomap X d`, the power map is an equivalence on
  `Ω (T , i₀ x₀)`) and `is-power-local-sequential-colimit-pointed-endomap` (if
  `X` is 0-connected, `T` is `m`-local). Supporting files:
  - `sequential-colimits-of-null-homotopic-maps` (contractible colimit, by a
    zigzag with the unit diagram);
  - `zigzags-dependent-sequential-diagrams` (a zigzag of dependent diagrams
    restricts to zigzags of fiber sequential diagrams);
  - `sequential-colimits-morphisms-homotopic-to-transition-maps` (the telescope
    lemma: if loops commute in every `Aₙ`, a morphism `f : A → A[1]` with
    `fₙ ~ aₙ` and arbitrary naturality squares induces an equivalence);
  - `powers-of-parallel-identifications` (`power-nat-parallel-Id m ρ σ` is
    `(σ ∙ ρ⁻¹)ᵐ ∙ ρ`, defined for `ρ σ : x ＝ z` with free end point);
  - `powers-of-parallel-identifications-sequential-colimits`
    (`Σ (Σ X (x₀ ＝_)) (λ s → x₀ ＝ pr1 s)` is the colimit of the same types at
    the stages, and the relative power map is induced by the stagewise one:
    `htpy-cocone-map-power-nat-parallel-Id-point-sequential-colimit`).
  Added to `coherent-families-…`:
  `equiv-fiberwise-colimit-fiberwise-cocone-dependent-sequential-diagram` (the
  fiber `P (iₙ y)` of a fiberwise colimit is the standard colimit of the fiber
  sequential diagram).

- **B1** `cofibers-of-maps` (`is-equiv-ev-point-cofiber-is-local`),
  `real-projective-plane` (`real-projective-plane :=
  cofiber (power-int-𝕊¹ (int-ℕ 2))`,
  `is-equiv-ev-point-real-projective-plane-is-power-local`), and the double
  cover:
  - `flattening-lemma-circle` (`is-equiv-ev-flattening-𝕊¹ P Z`: maps
    `Σ 𝕊¹ P → Z` are maps `f : P base → Z` with `f ~ f ∘ tr P loop`);
  - `connected-double-covers-circle`: for `P` over `𝕊¹` with
    `e : Fin 2 ≃ P base` and `tr P loop ∘ e ~ e ∘ succ`, the total space has the
    universal property of the circle, `compute-total-space-connected-double-cover-𝕊¹
    : 𝕊¹ ≃ Σ 𝕊¹ P`, and `pr1` corresponds to `power-int-𝕊¹ 2`;
  - `fiber-cofiber-construction`: for `κ : T → B` and `b : B`, a family over
    `cofiber (inclusion-fiber' κ {b})` with fibers `b ＝ κ t` and `b ＝ b`, total
    space `fiber' κ b * (b ＝ b)`, and `k`-truncated fibers if `B` is
    `k+1`-truncated;
  - `double-cover-real-projective-plane`: `double-cover-real-projective-plane :
    ℝP² → UU (lsuc lzero)` with set fibers,
    `compute-total-space-double-cover-real-projective-plane : sphere 2 ≃ Σ ℝP² _`,
    `map-double-cover-real-projective-plane : sphere 2 → ℝP²` and
    `is-0-map-map-double-cover-real-projective-plane`.
  Added to library files: `commutative-join` (`joins-of-types`),
  `is-equiv-Eq-ev-free-loop-universal-property-circle`
  (`universal-property-circle`: a map sending a universal free loop to a
  universal free loop is an equivalence).

- **D4** `degree-maps-3-sphere`: `degree-pointed-map-sphere-3 m` is the double
  suspension of `pointed-map-power-nat-sphere-1 m` (the circle power map
  conjugated by `pointed-equiv-sphere-1-circle`);
  `eq-comp-degree-pointed-map-sphere-3` (`deg u ∘∗ deg v ＝ deg (u *ℕ v)`),
  `eq-id-degree-pointed-map-sphere-3`,
  `eq-power-pointed-mul-degree-pointed-map-sphere-3` (`deg m ＝ P_m^μ` for every
  unital pointed `μ`), `compute-map-Ω-degree-pointed-map-sphere-3`
  (`map-Ω (deg m) ~ power-nat-Ω m`). All are identifications of pointed maps,
  proved with `eq-htpy-double-transpose-sphere-3`: pointed endomaps of `S³`
  with homotopic double transposes `S¹ →∗ Ω²S³` are equal. Added:
  `double-transpose-suspension-loop-adjunction` with naturality
  (`suspension-loop-space-adjunction`), `htpy-eq-map-Ω-loop-𝕊¹`
  (`homotopies-maps-out-of-circle`).

- **B2** `hopf-construction` (for `μ : A → A → A` with `μ a` and `x ↦ μ x b`
  equivalences: `family-hopf-construction μ L : suspension A → UU`, fibers `A`
  over the poles, `compute-total-space-hopf-construction : A * A ≃ Σ _ _`) and
  `hopf-fibration` (`mul-sphere-1`, `hopf-fibration : sphere 2 → UU lzero`,
  `compute-total-space-hopf-fibration : sphere 3 ≃ Σ (sphere 2) hopf-fibration`,
  `hopf-map`, `compute-north-hopf-fibration : hopf-fibration north ≃ 𝕊¹`,
  `compute-fiber-hopf-map`, `is-1-type-hopf-fibration`,
  `is-1-truncated-map-hopf-map`). Added `is-equiv-mul-𝕊¹`, `is-equiv-mul-𝕊¹'`
  to `multiplication-circle`.

- **B3** `2-truncation-real-projective-plane`:
  `trunc-2-real-projective-plane` (`P_2`),
  `family-fiber-unit-trunc-2-real-projective-plane := fiber unit-trunc`
  (`A_2`), its total space `≃ ℝP²`, `map-sphere-3-real-projective-plane`
  (double cover after Hopf map, 1-truncated),
  `point-trunc-2-real-projective-plane` (`a_2`) and
  `equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane`
  (`f_2 : S³ ≃ A_2 a_2`). The general statement is in
  `foundation/truncated-maps-on-connected-types`: for a `k`-truncated map `f`
  on a `(k+1)`-connected type, `fiber f b ≃ ‖f a ＝ b‖ₖ` and
  `A ≃ fiber unit-trunc (unit-trunc (f a))`. Only the existence of `f_2` is
  used later; it is not tracked on points.

- **B5a** `three-sheeted-cover-finite-seifert-type-2-3-4`:
  - `three-sheeted-cover-pants-graph` (`Q_W`, by univalence and
    `up-bouquet-structure-pants-graph`), its chart
    `equiv-chart-three-sheeted-cover-pants-graph : Fin 3 ≃ Q_W *` with
    monodromies `transposition-zero-one-Fin-3` (first loop) and
    `cycle-zero-two-one-Fin-3` (second loop); `W̃ :=
    total-space-three-sheeted-cover-pants-graph` with
    `bouquet-structure-total-space-three-sheeted-cover-pants-graph` (loops
    `ξ₁ ξ₂ ξ₃ ξ₄` at `v₀`, indexed by `(unit + unit) + (unit + unit)` as
    `inl (inl *)`, `inl (inr *)`, `inr (inl *)`, `inr (inr *)`) and its universal
    property.
  - `three-sheeted-cover-finite-Seifert-type-2-3-4` (`Q`, from
    `descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4`: `Q_W ∘ pr1` on
    the left, `Q_W ∘ ∂ᵢ` on the filling circles, glued by
    `equiv-reindexing-family-of-sets-𝕊¹-map-torus`), with
    `is-set-…` and `mere-equiv-Fin-3-…`.
  - `cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4` and
    `up-cocone-total-space-…`: `Σ C Q` is the pushout of
    `W̃ × 𝕊¹ ← ((𝕋 + 𝕋) + 𝕋) + (𝕋 + 𝕋) → ((𝕊¹ + 𝕊¹) + 𝕊¹) + (𝕊¹ + 𝕊¹)`. The
    summands are in the order `A₀ , A₂ , B₀ , C₁ , C₀` (not `C₀ , C₁`). The
    left map is `boundary-map-total-space-three-sheeted-cover-pants-graph × id`
    and the right map has the rows `[1,1]`, `[1,2]`, `[1,1]` (as
    `unit-map-torus-𝕊¹`) and `[-3,2]`, `[-3,4]` (as `map-torus-𝕊¹`).
    `has-free-loop-{first,…,fifth}-boundary-map-total-space-…`: the five
    boundary maps have the free loops `ξ₁`, `ξ₃`, `ξ₄ ∙ ξ₂`,
    `ξ₄⁻¹ ∙ (ξ₃⁻¹ ∙ ξ₁⁻¹)`, `ξ₂⁻¹` at `v₀`.
  - `htpy-cocone-map-pr1-cocone-total-space-…`: `pr1 : Σ C Q → C` is the map
    of pushouts of the morphism of spans `(pr1 ∘ i , pr1 ∘ j , pr1 ∘ k)` to the
    defining span of `C`, for the chart equivalences `i j k`
    (`map-{domain,codomain,spanning-type}-equiv-span-total-space-…`). The
    projections of the circle charts have the free loops `loop²`, `loop`,
    `loop³` (`has-free-loop-pr1-…` in `three-sheeted-covers-circle`).
  Supporting files, all general:
  `foundation/identifications-total-spaces-families-of-sets`
  (`eq-eq-ap-pr1-family-of-sets`), `sections-families-of-sets-torus`,
  `reindexing-families-of-sets-circle-along-torus-maps`,
  `total-spaces-reindexing-families-of-sets-circle-along-torus-maps`,
  `dependent-universal-property-bouquets-of-circles` (also the flattening
  lemma for bouquet structures), `total-spaces-families-over-bouquets-of-circles`
  (vertices and edges of the total space of a family with a chart),
  `free-loops-of-maps-out-of-circle` (`has-free-loop-map-𝕊¹`),
  `three-sheeted-covers-circle`, `three-sheeted-covers-bouquets-of-two-circles`,
  `base-change-families-maps-out-of-circle`,
  `boundary-circles-three-sheeted-covers-bouquets-of-two-circles`,
  `homotopies-maps-out-of-torus` (`htpy-Eq-pair-of-loops-map-torus`: two maps
  from the torus into a 1-type with the same pair of loops are homotopic),
  `fillings-three-sheeted-covers-circle` (with
  `Eq-pair-of-loops-unit-map-torus-𝕊¹`),
  `projection-flattening-lemma-pushouts`,
  `univalent-combinatorics/permutations-standard-3-element-type`,
  `dependent-universal-property-Fin-3`.

- **B5b** `three-fillings-total-space-three-sheeted-cover-finite-seifert-type-2-3-4`:
  - `reduced-total-space-three-sheeted-cover-pants-graph` (`U`, the pushout of
    `W̃ ← (1 + 1) × 𝕊¹ → 1 + 1` along the circles of `A₀`, `B₀`), with
    `map-reduced-…` (`q : W̃ → U`),
    `bouquet-structure-reduced-…` (index `unit + unit`, base `q v₀`, loops
    `a := ap q ξ₃`, `b := ap q ξ₄`), `up-bouquet-structure-reduced-…` and
    `is-1-type-product-reduced-…-𝕊¹`.
  - `winding-map-total-space-three-sheeted-cover-pants-graph` (`χ : W̃ → 𝕊¹`,
    `ξ₁ , ξ₂ ↦ loop`, `ξ₃ , ξ₄ ↦ refl`) with
    `Eq-bouquet-structure-winding-map-…` (base path `p` and the four squares).
  - `left-map-span-three-fillings-…` is `ρ ∘ f ∘ e ∘ inr`, where
    `ρ (w , t) = (q w , χ w · t)`
    (`inclusion-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹`),
    `f` is the left map of B5a and `e` reorders the five tori;
    `right-map-span-three-fillings-…` is `([-3 , 2] + [1 , 2]) + [-3 , 4]`
    (tori in the order `C₁ , A₂ , C₀`);
    `cocone-three-fillings-…` on `Σ C Q` and `up-cocone-three-fillings-…`.
  - `htpy-vertical-map-cocone-three-fillings-…`: the inclusion of the three
    circles is `j ∘ inclusion-three-circles-codomain-span-…`, for the vertical
    map `j` of the cocone of B5a; the third circle goes to `inr (inr t)`.
  - `Eq-pair-of-loops-{first,second,third}-torus-left-map-span-three-fillings-…`:
    at `(q v₀ , base)` the first loops are `eq-pair (inv b ∙ inv a) (inv loop)`,
    `eq-pair a refl`, `eq-pair b (inv loop)` and the second loops are
    `eq-pair refl loop`.
  - `eq-refl-ap-map-reduced-…` (`ap q ξ₁ ＝ refl`, `ap q (ξ₄ ∙ ξ₂) ＝ refl`) and
    `eq-inv-ap-map-reduced-…` (`ap q ξ₄ ＝ inv (ap q ξ₂)`).
  General files: `unit-fillings-products-with-circle`
  (`cocone-unit-filling-product-𝕊¹`, `up-…`: for `∂ : I × 𝕊¹ → V`, a pushout `U`
  of `V ← I × 𝕊¹ → I` and `χ : V → 𝕊¹` with `χ ∘ ∂ ~ pr2`, the pushout of
  `V × 𝕊¹ ← (I × 𝕊¹) × 𝕊¹ → I × 𝕊¹` along `∂ × id` and `(i , u , t) ↦
  (i , u · t)` is `U × 𝕊¹`, with inclusion `sheared-map-product-𝕊¹ q χ`;
  `Eq-pair-of-loops-sheared-map-product-𝕊¹`: the pair of loops of
  `(u , t) ↦ (g (∂' u) , χ (∂' u) · t)` from squares for `g` and `χ` on the free
  loop of `∂'`), `attaching-disks-along-maps-out-of-circle`
  (`equiv-eq-refl-ap-loop-cocone-family-of-maps-𝕊¹`;
  `up-bouquet-structure-cocone-family-of-generators-bouquet-structure`: coning
  off the generators indexed by `I` of a bouquet indexed by `I + B` gives a
  bouquet indexed by `B`). Changed: `pushouts-of-coproducts-of-spans` now takes
  one left map `f : S₁ + S₂ → X` and has
  `right-summand-cocone-coproduct-span` with
  `up-right-summand-cocone-coproduct-span'` and
  `htpy-vertical-map-right-summand-cocone-coproduct-span` (detaching the first
  summand of a pushout of a coproduct span). Added
  `equiv-eq-refl-is-null-homotopic-has-free-loop-map-𝕊¹`
  (`free-loops-of-maps-out-of-circle`), `Eq-bouquet-structure`,
  `Eq-eq-bouquet-structure` (`universal-property-bouquets-of-circles`).

- **B10** `inversion-family-circle` and `circle-bundle-real-projective-plane`:
  - `is-involution-inv-𝕊¹` (with its value at the base point), `equiv-inv-𝕊¹`;
    `inversion-family-𝕊¹` (`D`, fiber `𝕊¹`, monodromy `inv-𝕊¹`) with its chart;
    `map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ : K → Σ 𝕊¹ D`,
    an equivalence, which sends the inverted free loop `(* , r , j)` of `K` to
    `(vertex base , ap vertex loop , base-loop-total-space-inversion-family-𝕊¹)`;
    `is-1-type-total-space-inversion-family-𝕊¹`.
  - `circle-bundle-real-projective-plane : real-projective-plane → UU lzero`
    (descent data: `D` on the circle, `𝕊¹` on the point, glued by
    `u⁴ · (τ u)⁻¹` for the trivialization `τ` of `D ∘ power-int-𝕊¹ 2`),
    `equiv-total-space-circle-bundle-real-projective-plane :
    finite-Seifert-type-2-2-4 ≃ Σ ℝP² _` (through the third filling and B4's
    span `K <- 𝕊¹ × 𝕊¹ -> 𝕊¹`), `map-circle-bundle-real-projective-plane` (`q`),
    `mere-equiv-𝕊¹-circle-bundle-real-projective-plane`,
    `equiv-fiber-map-circle-bundle-real-projective-plane : fiber q x ≃ Fam x`.
  - `htpy-third-filling-circle-map-circle-bundle-real-projective-plane`
    (`q (inr (inr t)) ＝ point-real-projective-plane`).
  Added general lemmas: `coherence-square-ap-map-Σ-map-base-eq-pair-Σ` and
  `compute-eq-pair-Σ-concat` (`base-change-families-maps-out-of-circle`),
  `is-equiv-eq-cofork-map-universal-property-coequalizer`,
  `Eq-pair-of-loops-unit-map-torus-𝕊¹'` (for `(u , t) ↦ uⁿ · t`).

- **B11** `2-truncation-finite-seifert-type-2-2-4`:
  `is-1-type-trunc-two-finite-Seifert-type-2-2-4`, from
  `is-1-type-trunc-two-total-space-circle-bundle-real-projective-plane`. In the
  total space `A'` of the circle bundle, with `j` the right inclusion of
  `cocone-total-space-circle-bundle-real-projective-plane` (the inclusion of
  the fiber over the point of `ℝP²`, `j t ≐ (pt , ε t)` for
  `equiv-fiber-point-circle-bundle-real-projective-plane`):
  `is-refl-power-eight-fiber-loop-…` (`(ap j loop)⁸ ＝ refl`),
  `loop-fiber-point-…` (`(ap ε loop)⁸`, nontrivial, trivial in `A'`),
  `is-0-connected-total-space-circle-bundle-real-projective-plane`. General
  files:
  - `connecting-maps-loop-spaces-dependent-pair-types`: for `P : B → 𝒰`, `b₀`,
    `a₀`: `connecting-map-Ω-Σ` (`∂ p := tr P p a₀`),
    `equiv-fiber-ap-connecting-map-Ω²-Σ : Ω² (Σ B P) ≃ fiber (ap ∂) refl`,
    `is-equiv-map-fiber-inclusion-connecting-map-Ω-Σ`,
    `double-loop-is-trivial-ap-inclusion-fiber` with its computation
    (`ap (pair b₀) l ＝ refl` gives `α` with `ap ∂ α ＝ l`), and the two
    directions between "`Ω² (Σ B P)` is 0-connected" and "`ap ∂ α ＝ refl`
    implies `‖α ＝ refl‖`".
  - `elementary-number-theory/linear-maps-integers` (`compute-linear-map-ℤ`:
    `g (succ k) ＝ c + g k` implies `g k ＝ k · c + g 0`).
  - `winding-numbers-loops-circle`: `winding-number-Ω-𝕊¹`, an additive
    equivalence `Ω 𝕊¹ → ℤ` with value `1` at `loop-𝕊¹`.
  - `additive-maps-loop-spaces-integers`: `is-additive-map-Ω-ℤ`,
    `compute-power-int-is-additive-map-Ω-ℤ`,
    `is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ` (the kernel of an additive
    map `ψ` is merely trivial if `ψ` is nonzero somewhere and some additive
    `φ` has merely trivial kernel).
  - `0-connected-double-loop-spaces-families-of-circles`:
    `is-0-connected-Ω²-Σ-family-of-circles` (criterion for `Ω² (Σ B P)` to be
    0-connected, from a 0-truncated `c : S → B`, a pointed map
    `Ω (S , s₀) →∗ 𝕊¹` with merely trivial kernel on double loops, an
    equivalence `P (c s₀) ≃ 𝕊¹` and a nontrivial loop of the fiber that is
    trivial in the total space).
  - `connecting-map-hopf-fibration`:
    `pointed-map-connecting-map-hopf-fibration : Ω S² →∗ 𝕊¹` and
    `is-mere-eq-refl-is-refl-map-Ω-connecting-map-hopf-fibration`.
  - `types-with-0-connected-double-loop-spaces`:
    `is-1-type-trunc-two-is-0-connected-Ω²` and
    `equiv-trunc-one-trunc-two-is-1-type-trunc-two`.
  Added `is-0-connected-real-projective-plane` (`real-projective-plane`).

- **P1** `pushouts-of-coproducts-of-spans`: for pushout cocones `c₁` under
  `X ← S₁ → Y₁` and `c₂` under `P ← S₂ → Y₂` (left map `i ∘ f₂`),
  `cocone-coproduct-span` is a cocone under
  `X ← S₁ + S₂ → Y₁ + Y₂` (`rec-coproduct f₁ f₂`, `map-coproduct g₁ g₂`) and
  `up-cocone-coproduct-span` its universal property. The inclusions are
  `k ∘ i` and `[k ∘ j₁ , j₂]` by definition. `finite-seifert-types` now defines
  `finite-Seifert-type p q r` as the pushout of
  `pants-graph × 𝕊¹ ← (T + T) + T → (𝕊¹ + 𝕊¹) + 𝕊¹`; the old type is
  `third-filling-finite-Seifert-type p q r`, with
  `compute-third-filling-finite-Seifert-type : M ≃ third filling` and its
  value on `inr`.

- **W1**
  - `group-theory/reduced-words`: letters `A + A`, `reduced-word-of-length A n`
    defined by recursion on `n` together with the predicate "starts with `y`",
    `reduced-word A := Σ ℕ _`, and for decidable equality
    `equiv-decomposition-reduced-word d y : N y + N (inv y) ≃ reduced-word A`
    (a word does not start with `y`, or is `y` prepended to a word not starting
    with `inv y`).
  - `bouquets-of-circles`: `bouquet-of-circles A := suspension (A + unit)`,
    `loop-bouquet-of-circles`, the family of reduced words (descent data with
    `equiv-mul-generator-reduced-word`),
    `is-torsorial-family-reduced-word-bouquet-of-circles`,
    `equiv-family-reduced-word-Id-base-bouquet-of-circles` and
    `is-1-type-bouquet-of-circles d`.
  - `universal-property-bouquets-of-circles`: `bouquet-structure A X`
    (`(x , l : A → x ＝ x)`), `universal-property-bouquet-of-circles s`,
    uniqueness (`equiv-universal-property-bouquet-of-circles`),
    `up-bouquet-of-circles`, `up-bouquet-structure-𝕊¹` (index `unit`),
    `wedge-bouquet-structure s t` on `X ∨∗ Y` (index `A + B`) with
    `up-wedge-bouquet-structure`, `is-1-type-universal-property-bouquet-of-circles`
    and its product with `𝕊¹`.
  - `finite-seifert-types`: `bouquet-structure-pants-graph` (its loops are the
    first two loops of the pants graph).

- **E1** `pointed-maps-connected-types`
  (`is-set-pointed-map-is-connected-is-trunc k A B`: pointed maps from a
  `k+1`-connected type to a `k+2`-truncated type form a set) and
  `looping-pointed-maps`:
  - `equiv-fiber-pointed-map-Ω X Y α : fiber pointed-map-Ω α ≃
    ((a : X) → equivariant-map-based-Id X Y α a)`, for all pointed `X`, `Y`;
  - `is-contr-fiber-pointed-map-Ω-is-equivariant` (if `X` is 0-connected,
    `Ω X →∗ Ω Y` is a set and `α q ＝ α (q ∙ p) ∙ (α p)⁻¹` as pointed maps);
  - `is-equiv-pointed-map-Ω-is-0-connected` (`X`, `Ω X` 0-connected and
    `Ω X →∗ Ω Y` a set);
  - `mul-hom-Ω X Y` (maps `Ω X → Ω Y` preserving concatenation) and
    `is-equiv-mul-hom-Ω-pointed-map` (`X` 0-connected, `Y` a 1-type);
  - `mul-hom-iterated-Ω n X Y := mul-hom-Ω (iterated-loop-space' n X)
    (iterated-loop-space' n Y)`, where `iterated-loop-space'` (in
    `iterated-loop-spaces`, with `pointed-map-iterated-loop-space'`) recurses
    on the inside, `Ω'ⁿ⁺¹ A := Ω'ⁿ (Ω A)`, and the pointed mapping theorem
    `equiv-mul-hom-iterated-Ω-pointed-map n X Y : (X →∗ Y) ≃
    mul-hom-iterated-Ω n X Y` for `X` `n`-connected and `Y` `n+1`-truncated
    (levels `truncation-level-ℕ`), in independent universes.

- **E2** `eilenberg-mac-lane-spaces-abelian-groups`, for `A : Ab l`, indexed
  from zero: `eilenberg-mac-lane-space-Ab A n : Pointed-Type (lsuc l)` is
  `K(A , n+1)` (torsors for `n = 0`, then `trunc-Pointed-Type` of the
  suspension), with `is-connected-…`, `is-trunc-…`,
  `pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n : Ω K(n+1) ≃∗ K(n)`,
  `equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n :
  Ω (Ωⁿ K(n)) ≃ A` with `preserves-mul-map-Ω-iterated-loop-space-…`;
  `pointed-map-hom-eilenberg-mac-lane-space-Ab A B f n` with `compute-map-Ω-…`,
  `naturality-pointed-equiv-Ω-…` (compatibility with looping, also as
  `htpy-naturality-…`); recognition
  `pointed-equiv-eilenberg-mac-lane-space-is-connected n X A H τ μ :
  X ≃∗ K(A , n+1)` for `n`-connected `X` and `τ : Ω (Ωⁿ X) ≃ A` mapping
  concatenation to addition (no truncation hypothesis is needed).
  Pointed homotopies between pointed maps into `K` follow from homotopies by `cavallos-trick-H-Space'`.
  Supporting files: `banded-types` (`banded-type X`,
  `has-merely-central-loops-Pointed-Type`, `pointed-equiv-Ω-banded-type`),
  `truncated-suspensions-loop-spaces`
  (`pointed-equiv-Ω-trunc-suspension-delooping`),
  `pointed-maps-realizing-homomorphisms-abelian-groups`
  (`pointed-map-hom-Ab-iterated-Ω`, for any pointed types with presented top
  loop groups), `structured-types/truncations-pointed-types`,
  `foundation/sections-families-of-sets-0-connected-types`. Added to the
  library: `iterated-loop-spaces` (`preserves-comp-…` for
  `pointed-map-iterated-loop-space'`, `is-equiv-map-Ω-…`,
  `is-1-type-iterated-loop-space'`), `looping-pointed-maps`
  (`eq-pointed-map-htpy-map-Ω-pointed-map-iterated-loop-space'`,
  `is-equiv-is-equiv-map-Ω-pointed-map-iterated-loop-space'`),
  `0-connected-types` (`is-trunc-succ-is-trunc-Id-is-0-connected`),
  `connected-types` (`is-connected-type-trunc-succ-is-connected`),
  `pointed-equivalences` (`is-pointed-equiv-is-equiv-precomp-pointed-map`).
- **I1** `negation-2-sphere`: `neg-sphere-1`, `neg-sphere-2` (iterated
  `negation-suspension` of `neg-sphere-0`), `is-involution-neg-sphere-2`,
  `reflection-sphere-2`, `reflection-sphere-3` (`negation-suspension id`, the
  underlying map of `reflection-suspension`), `htpy-neg-reflection-sphere-2`,
  `conjugation-sphere-3`, `htpy-conjugation-sphere-3` (conjugation `~ Σ R₂`),
  `neg-sphere-3` and `htpy-neg-reflection-conjugation-sphere-3`
  (`n₃ ~ R₃ ∘ Σ n₂`). In `conjugation-and-negation-suspensions`:
  `htpy-negation-reflection-conjugation`, `htpy-negation-suspension`,
  `htpy-conjugation-suspension`.
- **H1** (all in `synthetic-homotopy-theory/`):
  - `loop-spaces-function-types`: `function-Pointed-Type X Y` (defined in
    `structured-types/dependent-products-pointed-types`),
    `map-Ω-precomp-function-Pointed-Type h Y`,
    `map-Ω-postcomp-function-Pointed-Type X φ`, their compatibilities,
    `commutative-concat-Ω-function-Pointed-Type`.
  - `mayer-vietoris-sequences`, for a pushout cocone `c` on `X` under
    `A <- S -> B` and pointed `Y`: `difference-map-Ω-mayer-vietoris`,
    `connecting-map-Ω-mayer-vietoris f g c Y up-c : Ω (S → Ω Y) → Ω (X → Y)`,
    additivity, `δ ∘ d` and the difference of the restrictions are trivial,
    loops in the kernel of a map have a preimage under the preceding map
    (constructed from an identification with `refl`), and
    naturality in `Y →∗ Y'` and in morphisms of spans (hypothesis: a
    `htpy-cocone` from `cocone-map c' m` to `comp-cocone-hom-span …`, as B5a
    provides), assuming loops of the codomain commute.
  - `loop-spaces-dependent-pair-types-with-sections` and
    `loop-spaces-function-types-products-with-circle`:
    the equivalence `Ω (X → Y) × Ω (X → Ω Y) → Ω (X × 𝕊¹ → Y)`,
    `(β , φ) ↦ (β ∘ pr1) ∙ ℓ φ`, additive and natural in `X` and `Y`.
  - `cocycles-with-coefficients-in-abelian-groups`:
    `cocycle-Ab X A n := Ω (X → eilenberg-mac-lane-space-Ab A n)` (`Zⁿ`, not
    truncated), `map-precomp-cocycle-Ab`, `map-hom-cocycle-Ab`,
    `equiv-map-cocycle-Ab-{zero,succ}` (comparison with maps into `A` and
    `K(A , n)`), `connecting-map-cocycle-Ab : Zⁿ(S) → Zⁿ⁺¹(X)` and
    `equiv-cocycle-Ab-product-𝕊¹ : Zⁿ⁺¹(X) × Zⁿ(X) ≃ Zⁿ⁺¹(X × 𝕊¹)` with
    additivity, exactness (constructed preimages) and naturality.
  - `set-truncations-loop-spaces`: `group-trunc-Ω A`, `ab-trunc-Ω A H` for
    commutative concatenation, `hom-group-trunc-Ω A B φ μ`,
    `compute-mul-trunc-Ω`, `compute-inv-trunc-Ω`.
  - `cohomology-with-coefficients-in-abelian-groups`:
    `cohomology-Ab X A n : Ab` on `║ cocycle-Ab X A n ║₀`,
    `class-cocycle-Ab`, `hom-precomp-cohomology-Ab`, `hom-hom-cohomology-Ab`,
    `difference-map-cohomology-Ab f g A n a b = g* b - f* a`,
    `hom-connecting-cohomology-Ab : hom-Ab (Hⁿ S) (Hⁿ⁺¹ X)`, each with a
    `compute-class-…` lemma; `equiv-trunc-map-cohomology-Ab-succ`
    (`Hⁿ⁺¹(X) ≃ ║ X → K(A , n) ║₀` in the library's indexing); exactness
    (`is-zero-…` and `exists-…`, the latter valued in propositional
    truncations; the restrictions of `δ` are not computed);
    `naturality-hom-connecting-map-cohomology-Ab`,
    `naturality-precomp-connecting-map-cohomology-Ab`;
    `equiv-cohomology-Ab-product-𝕊¹ : Hⁿ⁺¹(X) × Hⁿ(X) ≃ Hⁿ⁺¹(X × 𝕊¹)` with
    `preserves-add-…`, `naturality-precomp-…`, `naturality-hom-…`.
  - Added to the library: `functoriality-loop-spaces`
    (`htpy-map-Ω-htpy-commutative-concat`, `is-refl-map-Ω-htpy-const`,
    `ap-tr-type-Ω`), `double-loop-spaces` (`compute-ap-inv-right-unit-Ω²`),
    `cocones-under-spans` (`cocone-map-comp-cocone-hom-span`),
    `eilenberg-mac-lane-spaces-abelian-groups`
    (`commutative-concat-Ω-eilenberg-mac-lane-space-Ab`),
    `foundation/functoriality-set-truncation`
    (`compute-unit-binary-map-trunc-Set`, `coherence-square-map-trunc-Set`).

- **B7** `pushout-real-projective-plane-finite-seifert-type-2-3-4`:
  `pushout-real-projective-plane-finite-Seifert-type-2-3-4` (`E`, the pushout
  of `map-circle-bundle-real-projective-plane` and
  `map-three-sheeted-cover-finite-Seifert-type-2-3-4`, with `inl-…`, `inr-…`,
  `glue-…`, `point-…`),
  `is-null-homotopic-map-is-1-type-pushout-…` (every map into a 1-type).
  No presentation of a fundamental group is used.
  Supporting:
  - `null-homotopic-maps-out-of-pushouts`: for a pushout cocone and
    `φ : X → D`, `htpy-const-map-cocone`,
    `is-null-homotopic-map-cocone-is-connected-left-map` (left map
    `k`-connected, `D` `(k+1)`-truncated: `φ` is null-homotopic if `φ ∘ j` is)
    and `is-null-homotopic-map-cocone-is-0-connected` (`S` pointed and
    0-connected, `D` a 1-type: `φ` is null-homotopic if `φ ∘ i` and `φ ∘ j`
    are).
  - `null-homotopic-maps-finite-seifert-types-2-3`:
    `coherence-power-int-loops-second-filling-finite-Seifert-type p q`
    (`xᵖ ∙ γ ＝ γ ∙ yᑫ` in the second filling) and
    `is-null-homotopic-map-finite-Seifert-type-2-3 r T g N` (a map
    `M(2,3,r) → D` into a 1-type is null-homotopic if it is on the third
    filling circle; also for the third filling).
  - Added to library files: `is-null-homotopic-map-left-comp`, `-htpy`,
    `is-refl-ap-loop-is-null-homotopic-map`
    (`foundation/null-homotopic-maps`), `coherence-change-of-base-Id`
    (`double-mobius-band`), `is-refl-{left,right}-loop-is-null-homotopic-map-torus`
    (`homotopies-maps-out-of-torus`),
    `is-0-connected-map-map-circle-bundle-real-projective-plane`
    (`2-truncation-finite-seifert-type-2-2-4`).

- **B8** `pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4`:
  - `P_3`: `pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4`,
    the pushout of `map-trunc-circle-bundle-real-projective-plane :
    ‖A‖₁ → ‖ℝP²‖₂` (`‖q‖₂` after `‖A‖₁ ≃ ‖A‖₂`) and
    `map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4 : ‖A‖₁ → ‖C‖₁`.
  - `A_3`: `family-fiber-pushout-trunc-…`; `E_3`:
    `total-space-family-fiber-pushout-trunc-…`, with
    `equiv-total-space-family-fiber-pushout-trunc-… :
    pushout-real-projective-plane-finite-Seifert-type-2-3-4 ≃ E_3` (the
    `cogap` of `cocone-total-space-family-fiber-pushout-trunc-…`, which has
    `universal-property-pushout-total-space-family-fiber-pushout-trunc-…`).
  - `ι`: `inl-pushout-trunc-…`; `r_p`:
    `equiv-inl-family-fiber-pushout-trunc-… x :
    family-fiber-unit-trunc-2-real-projective-plane x ≃ A_3 (ι x)`; `a_3`:
    `point-pushout-trunc-…` (`ι a_2` by definition); `f_3`:
    `equiv-sphere-3-family-fiber-pushout-trunc-…` (`r_{a_2} ∘ f_2` by
    definition); `b_3`: `point-total-space-family-fiber-pushout-trunc-…`.
  Supporting:
  - `foundation/truncated-maps-on-connected-types`:
    `is-equiv-is-trunc-map-is-connected` (a `k`-truncated map between
    `(k+1)`-connected types is an equivalence) and
    `is-fiberwise-equiv-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone`
    (a square with `(k+1)`-connected vertical maps into `(k+1)`-types over a
    `k`-truncated map is cartesian).
  - `families-of-fibers-over-pushouts`: for a morphism of spans whose maps on
    fibers are equivalences, `equifibered-span-diagram-fiber-hom-span`,
    `cocone-total-space-family-fiber-hom-span` and
    `universal-property-pushout-total-space-family-fiber-hom-span` (the total
    space of a family over the pushout of the lower span with these fibers is
    a pushout of the upper span).
  - Added to library files: `family-cocone-equifibered-span-diagram`,
    `equiv-family-cocone-equifibered-span-diagram` (`descent-pushouts`),
    `equiv-equifibered-span-diagram-equiv-descent-data-pushout`
    (`equivalences-equifibered-span-diagrams`),
    `is-2-connected-map-unit-trunc-one-is-1-type-trunc-two`
    (`types-with-0-connected-double-loop-spaces`),
    `is-1-truncated-map-map-circle-bundle-real-projective-plane`
    (`circle-bundle-real-projective-plane`),
    `is-0-map-map-three-sheeted-cover-finite-Seifert-type-2-3-4`
    (`total-space-three-sheeted-cover-finite-seifert-type-2-3-4`).

- **H2** (`Γ := cohomology-Ab 𝕊¹ A 1`):
  - `cohomology-circle`: `equiv-first-cohomology-Ab-𝕊¹ A : type-Ab A ≃ Γ` with
    `preserves-add-map-first-cohomology-Ab-𝕊¹` and
    `naturality-hom-map-first-cohomology-Ab-𝕊¹ A B φ` (any two universe levels);
    `Hⁿ⁺²(𝕊¹) = 0`; `compute-map-precomp-cohomology-Ab-power-int-𝕊¹` (`tᵏ` acts
    by `k` on `Γ`).
  - `cohomology-connected-types`: `ev-point-cohomology-Ab-zero A x`, additive,
    natural in `A`, an equivalence for `X = unit`.
  - `cohomology-real-projective-plane`: `inl* : H¹(ℝP²) → Γ` is injective with
    image the elements `x` with `2x ＝ 0`;
    `connecting-map-cohomology-Ab-real-projective-plane A : Γ → H²(ℝP²)` is a
    surjective homomorphism with kernel `2Γ` (it is not opaque; wrap it if a
    check that applies it to `zero-Ab` is slow); `Hⁿ⁺³(ℝP²) = 0`. Naturality in
    `A` follows from `coherence-square-map-hom-map-precomp-cohomology-Ab` and
    `naturality-hom-connecting-map-cohomology-Ab`.
  - `cohomology-finite-seifert-types`, for all `p q r`:
    `coordinates-cohomology-Ab-finite-Seifert-type p q r A : H¹(M) → Γ⁶`
    (injective, image the kernel of
    `difference-integer-linear-expression-finite-Seifert-type p q r`, natural
    in `A`); the opaque `map-presentation-second-cohomology-Ab-finite-Seifert-type
    : Γ⁶ → H²(M)` (surjective, additive, kernel the image of the difference
    expression, natural in `A`);
    `is-contr-cohomology-Ab-succ-succ-succ-succ-finite-Seifert-type`.
  - `third-cohomology-group-finite-seifert-types`, for all `p q r`:
    `map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A a b c`
    (`δ` of the class with coordinates `a b c` on the three tori; opaque,
    surjective, additive, zero when `a + b + c ＝ 0`) and the surjective
    homomorphism `hom-third-cohomology-Ab-finite-Seifert-type : Γ → H³(M)`.
  - `reduced-presentations-cohomology-finite-seifert-types`: from tuples of
    integer linear expressions and `refl`-checked coefficient identities, reduced
    coordinates on `H¹` and reduced presentations of `H²`.
  - `cohomology-finite-seifert-type-2-2-4`, `…-2-3-4`:
    `coordinates-first-cohomology-Ab-finite-Seifert-type-2-b-4 A` (restriction to
    the exceptional circles of order two: injective, with values the tuples with
    `2x ＝ 0`; `Γ²` for `b = 2`, `Γ` for `b = 3`, where it is also onto) and
    `map-presentation-second-cohomology-Ab-finite-Seifert-type-2-b-4 A`
    (surjective, kernel the tuples `2x`; additive for `b = 2`), each with
    `naturality-hom-…`. For `b = 2` the presentation sends `(a , b)` to the class
    of `(0,0,0,a,0,b)` in `Γ⁶`, for `b = 3` it sends `b` to `(0,0,0,0,0,b)`.
  - `group-theory/integer-linear-expressions-abelian-groups`: the normalizer
    (`ev-tuple-integer-linear-expression`, substitution, coefficient identities
    by `refl`, additivity, compatibility with homomorphisms).

  Statements are given as maps with injectivity, surjectivity and kernel, not
  as group isomorphisms with `Γ[2]` or `Γ/2Γ`.

- **H3** `cohomology-pushout-real-projective-plane-finite-seifert-type-2-3-4`,
  for `E := pushout-real-projective-plane-finite-Seifert-type-2-3-4` and
  `E_3 := total-space-family-fiber-pushout-trunc-…` (B8):
  - `is-contr-cohomology-Ab-two-… A` for every `A : Ab l`, and
    `is-contr-cohomology-Ab-three-… A H`, `is-contr-cohomology-Ab-four-… A H`
    for `H : is-equiv (multiple-Ab A 3)`; each for `E` (suffix
    `-pushout-real-projective-plane-finite-Seifert-type-2-3-4`) and for `E_3`
    (suffix `-total-space-family-fiber-pushout-trunc-…`). Also
    `is-contr-cohomology-Ab-one-pushout-… A`.
  - The difference maps `difference-map-cohomology-Ab-pushout-… A n`:
    `is-surjective-difference-map-cohomology-Ab-{one,two,three}-…` and
    `is-zero-is-zero-difference-map-cohomology-Ab-{two,three}-…`.
  Supporting:
  - `third-cohomology-group-three-sheeted-cover-finite-seifert-type-2-3-4`:
    for `pr1 : Σ M(2,3,4) Q → M(2,3,4)` on `H³`, under
    `is-equiv (multiple-Ab Γ 3)`: trivial kernel and surjectivity.
  - `restriction-first-cohomology-classes-along-loops`: `ρ l : H¹(X) → Γ` for
    a loop `l`, additive in `l`; classes on a finite bouquet with prescribed
    restrictions exist merely.
  - `group-theory/integer-matrices-of-odd-determinant-abelian-groups`,
    `elementary-number-theory/parity-integers`: a 2×2 integer matrix that
    reflects evenness has odd determinant; adjugate formulas modulo `2`.
  - `group-theory/abelian-groups-isomorphic-to-standard-cyclic-groups`,
    `group-theory/homomorphisms-standard-cyclic-group-of-order-two-abelian-groups`:
    generators of groups isomorphic to `ℤ` or `ℤ/k`; the homomorphism
    `ℤ/2 → A` at an element with `2a ＝ 0`.
  - Core additions: `is-contr-cohomology-Ab-succ-is-merely-null-homotopic-map`,
    `is-zero-is-zero-map-hom-cohomology-Ab-two-is-injective` (an injective
    `φ : A → B` is injective on `H²` of a type whose maps into 1-types are
    merely null-homotopic; `cohomology-connected-types`),
    `is-1-truncated-map-map-hom-eilenberg-mac-lane-space-Ab-one`,
    `is-contr-cohomology-Ab-succ-is-surjective-is-injective-difference-map`,
    `naturality-hom-difference-map-cohomology-Ab`,
    `is-equiv-multiple-first-cohomology-Ab-𝕊¹`,
    `compute-map-hom-integer-multiple-first-cohomology-Ab-𝕊¹`.

- **H4** `D_n(X)` is `is-projective-connected-types-Level l k X` with
  `k = n − 1` as a truncation level
  (`foundation/projectivity-for-connected-types`: every family of
  `k`-connected types in `UU l` over `X` merely has a section; closed under
  `succ-𝕋`, equivalences, coproducts; contractible types for `k+1`).
  `projectivity-of-pushouts-for-connected-types`:
  `is-projective-connected-types-pushout` (the pushout rule),
  `-product-𝕊¹`, `-𝕊¹`. `projectivity-of-finite-seifert-types-for-connected-types`:
  `M(p,q,r)` for `k+4`. `projectivity-of-pushout-real-projective-plane-finite-seifert-type-2-3-4-for-connected-types`:
  `ℝP²` for `k+3`, `E` and `E_3` for `k+5`
  (`is-projective-connected-types-total-space-family-fiber-pushout-trunc-… l
  neg-two-𝕋` is `D_4(E_3)`). Finite sets and the pushout `𝕊¹ ≃ 1 ⊔_{S⁰} 1`
  are not used: the circle is handled by its induction principle.

- **B9**
  `maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4-into-power-local-types`:
  `is-equiv-ev-point-is-power-local-total-space-family-fiber-pushout-trunc-… Z L :
  is-equiv (ev-point' b₃ {Z})` for `Z : UU l` with `L : is-power-local 3 Z`,
  for every `l`. Also `is-null-homotopic-map-is-1-type-total-space-…` (maps
  `E_3 → D` into 1-types). General theorem, in
  `null-homotopic-maps-into-power-local-types`, for `X : UU l1`, `m n : ℕ`
  and hypotheses at level `l1 ⊔ l2`: `N` (maps from `X` into 1-types are
  merely null-homotopic), `V` (`Hᵏ⁺²(X ; A)` is contractible for `k < n` and
  `A` with `is-equiv (multiple-Ab A m)`), `D` (`X` is projective for
  `n`-connected types):
  `is-merely-null-homotopic-map-is-power-local` (every map into an
  `m`-power-local type is merely null-homotopic) and
  `is-equiv-ev-point-is-power-local m n X x₀ N V D Z L`.
  Supporting:
  - `truncations-of-power-local-types`: `is-power-local-type-trunc-succ`.
  - `power-local-types`: `is-power-local-is-contr`, `-Id`, `-fiber`,
    `-iterated-loop-space'`.
  - `eilenberg-mac-lane-spaces-connected-truncated-types`:
    `ab-trunc-Ω-iterated-loop-space'-succ n X` (the group of `(n+2)`-fold
    loops), `pointed-equiv-eilenberg-mac-lane-space-is-connected-is-trunc`
    (`X ≃∗ K(A , n+2)` for `(n+1)`-connected `(n+2)`-truncated `X`),
    `is-equiv-multiple-ab-trunc-Ω-iterated-loop-space'-succ`.
  - `foundation/action-on-identifications-units-of-truncations`:
    `is-connected-map-ap-unit-trunc`. `set-truncations-loop-spaces`:
    `is-equiv-multiple-ab-trunc-Ω`. `cohomology-connected-types`:
    `is-merely-null-homotopic-map-is-contr-cohomology-Ab-succ`.

- **S3**
  `sections-families-power-local-types-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4`,
  for `B : E_3 → UU l`:
  `is-equiv-ev-point-family-is-power-local-total-space-family-fiber-pushout-trunc-… :
  is-power-local 3 (B b₃) → is-equiv (ev-point b₃ {P = B})` and
  `is-equiv-ev-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane :
  is-power-local 2 (B b₃) → is-equiv (ev-point b₂ {P = B ∘ j})`. Only the
  fiber at the base point is assumed local. New notions:
  `total-space-family-fiber-unit-trunc-2-real-projective-plane` (`E_2`), its
  point `b₂` and
  `is-equiv-ev-point-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane`
  (in `2-truncation-real-projective-plane`);
  `map-total-space-inl-family-fiber-pushout-trunc-…` (`j : E_2 → E_3`, with
  `j b₂ ≐ b₃`; in the B8 file). General lemmas:
  `is-equiv-ev-point-lift-simply-connected-cover-universe x₀ B h K L`
  (`simply-connected-cover-universe`) and
  `foundation/evaluation-of-functions-at-points`
  (`htpy-const-is-equiv-ev-point`, `is-equiv-ev-point-is-equiv-ev-point`,
  `is-equiv-ev-point-equiv`).

- **S4** General: `compatible-pair-maps j g`
  (`standard-pullback (precomp j Y) (postcomp B g)`, triples
  `(t , s , t ∘ j ＝ g ∘ s)`), `restriction-compatible-pair-maps f j g`
  (`c ↦ s ∘ f`), `is-equiv-restriction-compatible-pair-maps` (for `f ⊥ g`
  and `Y` local at `j ∘ f`) and
  `htpy-horizontal-map-htpy-restriction-compatible-pair-maps`
  (`orthogonal-factorization-systems/restrictions-of-compatible-pairs-of-maps`);
  `is-local-point-is-equiv-ev-point`,
  `is-local-map-equiv-fiber-Σ-is-equiv-ev-point` (`types-local-at-maps`);
  `is-equiv-restriction-compatible-pair-maps-inclusion-telescope-degree-map-sphere-3
  f j H K L` (fracture square file; `T₂`, `T₆` local at `f`, `T₃` local at
  `j ∘ f`). Instances in
  `compatible-pairs-of-maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4`:
  a module over families `G`, `G'` on `E_2`, `E_3`, equivalences
  `ρ x : G x ≃ G' (j x)` and `e : N ≃ G b₂`, with maps
  `map-point-family-… : N → Σ E_2 G`, `map-Σ-family-… : Σ E_2 G → Σ E_3 G'` and
  `is-equiv-restriction-compatible-pair-maps-family-…`; then `n = 0`
  (`…-total-space-family-fiber-unit-trunc-2-real-projective-plane`, along
  `point b₂`), `n = 1` (`…-unary-family-…`, `N = S³`) and `n = 2`
  (`…-binary-family-…`, `N = S³ × S³`).

- **S5** `difference-operation-3-sphere`: `compatible-pair-difference-sphere-3`
  (the inverse image of `id` under restriction, `n = 1`),
  `map-Σ-difference-sphere-3` (`d`), `map-Σ-telescope-difference-sphere-3`
  (`t`), `coherence-square-map-Σ-difference-sphere-3`, `difference-sphere-3`
  (`D x y = d ((a₂ , f₂ x) , f₂ y)`), `left-unit-law-difference-sphere-3`,
  `diagonal-law-difference-sphere-3` (compare the diagonal pair with the
  constant pair, `n = 0`).
- **S6** `third-law-difference-operation-3-sphere`:
  `difference-telescope-degree-map-sphere-3` (`D₃`, by extending along `η₃`
  twice), `compute-difference-telescope-degree-map-sphere-3`, the two
  compatible pairs over the binary families and
  `third-law-difference-sphere-3`.
- **S7** `structured-types/difference-operations` (for `D` on a 0-connected
  type with `D e y ＝ y`: `is-equiv-difference-operation`,
  `mul-difference-operation`, unit laws, `associative-mul-difference-operation`)
  and `associative-multiplication-3-sphere` (`associative-mul-sphere-3`, unit
  laws, `associative-associative-mul-sphere-3`,
  `sphere-3-associative-Noncoherent-H-Space`, `sphere-3-associative-H-Space`).
- **I2** `inverse-laws-associative-multiplication-3-sphere`:
  `right-inverse-law-reflection-associative-mul-sphere-3`,
  `right-inverse-law-conjugation-associative-mul-sphere-3`. General lemmas in
  `suspension-loop-space-adjunction`:
  `compute-constant-transpose-suspension-loop-adjunction`,
  `eq-constant-mul-reflection-suspension` (`x ↦ μ (f x) (f (r x))` is the
  constant pointed map) and `eq-constant-mul-suspension-reflection-suspension`
  (the same for `Σr` on a double suspension).
- **I3** `cayley-dickson-imaginaroid-2-sphere`:
  `conjugation-law-associative-mul-sphere-3`,
  `htpy-reflection-conjugation-sphere-3`, `htpy-neg-sphere-3-id`,
  `right-negation-law-associative-mul-sphere-3`,
  `associative-cayley-dickson-imaginaroid-sphere-2`.
- **F1** `multiplication-7-sphere`: `noncoherent-h-space-structure-sphere-7`,
  `sphere-7-Noncoherent-H-Space`.
- **F2** `h-space-7-sphere`: the final theorem
  `coherent-unital-mul-sphere-7 :
  coherent-unital-mul-Pointed-Type (sphere-Pointed-Type 7)` and
  `sphere-7-H-Space = make-H-Space (sphere-Pointed-Type 7) …`.

## Next step

None: every layer of `DAG.md` is done and the final theorem type-checks
(`agda src/synthetic-homotopy-theory/h-space-7-sphere.lagda.md`). No postulates
were added to the library.

## Notes

- Cohomology `cohomology-Ab X A n` is the abelian group on
  `║ cocycle-Ab X A n ║₀`; the user rejected untruncated cohomology on
  2026-12-22.
- Eilenberg–Mac Lane spaces are defined for abelian groups only and
  `eilenberg-mac-lane-space-Ab A n` is `K(A , n+1)`.
- Changes are staged, not committed.
