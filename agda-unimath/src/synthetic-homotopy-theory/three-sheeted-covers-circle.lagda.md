# Three-sheeted covers of the circle

```agda
module synthetic-homotopy-theory.three-sheeted-covers-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.precomposition-functions
open import foundation.transport-along-identifications
open import foundation.unit-type
open import foundation.universal-property-coproduct-types
open import foundation.universal-property-equivalences
open import foundation.universal-property-unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-circle

open import univalent-combinatorics.permutations-standard-3-element-type
open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.universal-property-standard-finite-types
```

</details>

## Idea

Consider a type family `P` over the
[circle](synthetic-homotopy-theory.circle.md) equipped with an
[equivalence](foundation-core.equivalences.md) `e : Fin 3 ≃ P base` under which
transport along the loop is a permutation `π` of `Fin 3`. By the
[flattening lemma](synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles.md)
the total space `Σ 𝕊¹ P` has three vertices `vᵢ := (base , e i)` and three
edges `vᵢ ＝ v_(π i)` over the loop of the circle, and it is freely generated
by them.

- If `π` is the transposition `(0 1)`, then `Σ 𝕊¹ P` is the
  [coproduct](foundation-core.coproduct-types.md) of two circles: the first
  consists of the two edges between `v₀` and `v₁`, the second of the edge at
  `v₂`. The projection `Σ 𝕊¹ P → 𝕊¹` has degree two on the first circle and
  degree one on the second.
- If `π` is the 3-cycle `(0 2 1)`, then `Σ 𝕊¹ P` is a circle consisting of the
  three edges `v₀ ＝ v₂ ＝ v₁ ＝ v₀`, and the projection has degree three.

## Definitions

### Types with the universal property of two circles

```agda
module _
  {l1 : Level} {Y : UU l1} (α β : free-loop Y)
  where

  ev-pair-of-free-loops :
    {l2 : Level} (Z : UU l2) → (Y → Z) → free-loop Z × free-loop Z
  pr1 (ev-pair-of-free-loops Z k) = ev-free-loop α Z k
  pr2 (ev-pair-of-free-loops Z k) = ev-free-loop β Z k

  universal-property-two-circles : UUω
  universal-property-two-circles =
    {l : Level} (Z : UU l) → is-equiv (ev-pair-of-free-loops Z)
```

## Properties

### A type with the universal property of two circles is a coproduct of two circles

```agda
module _
  {l1 : Level} {Y : UU l1} (α β : free-loop Y)
  (f g : 𝕊¹ → Y)
  (E : has-free-loop-map-𝕊¹ f α) (E' : has-free-loop-map-𝕊¹ g β)
  where

  htpy-ev-pair-of-free-loops-precomp-rec-coproduct :
    {l2 : Level} (Z : UU l2) →
    ( map-product
      ( ev-free-loop free-loop-𝕊¹ Z)
      ( ev-free-loop free-loop-𝕊¹ Z)) ∘
    ( ev-inl-inr (λ _ → Z)) ∘
    ( precomp (rec-coproduct f g) Z) ~
    ev-pair-of-free-loops α β Z
  htpy-ev-pair-of-free-loops-precomp-rec-coproduct Z k =
    eq-pair
      ( map-inv-is-equiv
        ( is-equiv-Eq-eq-free-loop
          ( ev-free-loop free-loop-𝕊¹ Z (k ∘ f))
          ( ev-free-loop α Z k))
        ( has-free-loop-comp-map-𝕊¹ k f E))
      ( map-inv-is-equiv
        ( is-equiv-Eq-eq-free-loop
          ( ev-free-loop free-loop-𝕊¹ Z (k ∘ g))
          ( ev-free-loop β Z k))
        ( has-free-loop-comp-map-𝕊¹ k g E'))

  abstract
    is-equiv-rec-coproduct-universal-property-two-circles :
      universal-property-two-circles α β → is-equiv (rec-coproduct f g)
    is-equiv-rec-coproduct-universal-property-two-circles up =
      is-equiv-is-equiv-precomp
        ( rec-coproduct f g)
        ( λ Z →
          is-equiv-right-factor
            ( ( map-product
                ( ev-free-loop free-loop-𝕊¹ Z)
                ( ev-free-loop free-loop-𝕊¹ Z)) ∘
              ( ev-inl-inr (λ _ → Z)))
            ( precomp (rec-coproduct f g) Z)
            ( is-equiv-comp _ _
              ( universal-property-coproduct Z)
              ( is-equiv-map-product _ _
                ( universal-property-𝕊¹ Z)
                ( universal-property-𝕊¹ Z)))
            ( is-equiv-htpy _
              ( htpy-ev-pair-of-free-loops-precomp-rec-coproduct Z)
              ( up Z)))
```

### Three points with identifications `z₀ ＝ z₁`, `z₁ ＝ z₀` and `z₂ ＝ z₂` are two free loops

```agda
module _
  {l : Level} (Z : UU l)
  where

  triple-fixed-by-transposition-zero-one : UU l
  triple-fixed-by-transposition-zero-one =
    Σ ( Z × (Z × Z))
      ( λ t →
        ( pr1 t ＝ pr1 (pr2 t)) ×
        ( ( pr1 (pr2 t) ＝ pr1 t) × (pr2 (pr2 t) ＝ pr2 (pr2 t))))

  pair-of-free-loops-triple-fixed-by-transposition-zero-one :
    triple-fixed-by-transposition-zero-one → free-loop Z × free-loop Z
  pair-of-free-loops-triple-fixed-by-transposition-zero-one
    ((z₀ , z₁ , z₂) , (p₀ , p₁ , p₂)) =
    ((z₀ , p₀ ∙ p₁) , (z₂ , p₂))

  triple-fixed-by-transposition-zero-one-pair-of-free-loops :
    free-loop Z × free-loop Z → triple-fixed-by-transposition-zero-one
  triple-fixed-by-transposition-zero-one-pair-of-free-loops
    ((z , l) , (z' , l')) =
    ((z , z , z') , (refl , l , l'))

  is-retraction-triple-fixed-by-transposition-zero-one-pair-of-free-loops :
    triple-fixed-by-transposition-zero-one-pair-of-free-loops ∘
    pair-of-free-loops-triple-fixed-by-transposition-zero-one ~
    id
  is-retraction-triple-fixed-by-transposition-zero-one-pair-of-free-loops
    ((z₀ , .z₀ , z₂) , (refl , p₁ , p₂)) =
    refl

  is-equiv-pair-of-free-loops-triple-fixed-by-transposition-zero-one :
    is-equiv pair-of-free-loops-triple-fixed-by-transposition-zero-one
  is-equiv-pair-of-free-loops-triple-fixed-by-transposition-zero-one =
    is-equiv-is-invertible
      ( triple-fixed-by-transposition-zero-one-pair-of-free-loops)
      ( refl-htpy)
      ( is-retraction-triple-fixed-by-transposition-zero-one-pair-of-free-loops)

  triple-fixed-by-transposition-zero-one-fixed-map :
    fixed-map-family-of-maps (λ (_ : unit) → transposition-zero-one-Fin-3) Z →
    triple-fixed-by-transposition-zero-one
  triple-fixed-by-transposition-zero-one-fixed-map =
    map-Σ _
      ( ev-zero-one-two-Fin-3 (λ _ → Z))
      ( λ g K →
        ev-zero-one-two-Fin-3
          ( λ i → g i ＝ g (transposition-zero-one-Fin-3 i))
          ( K star))

  abstract
    is-equiv-triple-fixed-by-transposition-zero-one-fixed-map :
      is-equiv triple-fixed-by-transposition-zero-one-fixed-map
    is-equiv-triple-fixed-by-transposition-zero-one-fixed-map =
      is-equiv-map-Σ _
        ( dependent-universal-property-Fin-3 (λ _ → Z))
        ( λ g →
          is-equiv-comp _ _
            ( dependent-universal-property-unit
              ( λ _ → (i : Fin 3) → g i ＝ g (transposition-zero-one-Fin-3 i)))
            ( dependent-universal-property-Fin-3
              ( λ i → g i ＝ g (transposition-zero-one-Fin-3 i))))
```

### Three points with identifications `z₀ ＝ z₂`, `z₁ ＝ z₀` and `z₂ ＝ z₁` are a free loop

```agda
module _
  {l : Level} (Z : UU l)
  where

  triple-fixed-by-cycle-zero-two-one : UU l
  triple-fixed-by-cycle-zero-two-one =
    Σ ( Z × (Z × Z))
      ( λ t →
        ( pr1 t ＝ pr2 (pr2 t)) ×
        ( ( pr1 (pr2 t) ＝ pr1 t) × (pr2 (pr2 t) ＝ pr1 (pr2 t))))

  free-loop-triple-fixed-by-cycle-zero-two-one :
    triple-fixed-by-cycle-zero-two-one → free-loop Z
  free-loop-triple-fixed-by-cycle-zero-two-one
    ((z₀ , z₁ , z₂) , (p₀ , p₁ , p₂)) =
    (z₀ , (p₀ ∙ p₂) ∙ p₁)

  triple-fixed-by-cycle-zero-two-one-free-loop :
    free-loop Z → triple-fixed-by-cycle-zero-two-one
  triple-fixed-by-cycle-zero-two-one-free-loop (z , l) =
    ((z , z , z) , (refl , l , refl))

  is-retraction-triple-fixed-by-cycle-zero-two-one-free-loop :
    triple-fixed-by-cycle-zero-two-one-free-loop ∘
    free-loop-triple-fixed-by-cycle-zero-two-one ~
    id
  is-retraction-triple-fixed-by-cycle-zero-two-one-free-loop
    ((z₀ , .z₀ , .z₀) , (refl , p₁ , refl)) =
    refl

  is-equiv-free-loop-triple-fixed-by-cycle-zero-two-one :
    is-equiv free-loop-triple-fixed-by-cycle-zero-two-one
  is-equiv-free-loop-triple-fixed-by-cycle-zero-two-one =
    is-equiv-is-invertible
      ( triple-fixed-by-cycle-zero-two-one-free-loop)
      ( refl-htpy)
      ( is-retraction-triple-fixed-by-cycle-zero-two-one-free-loop)

  triple-fixed-by-cycle-zero-two-one-fixed-map :
    fixed-map-family-of-maps (λ (_ : unit) → cycle-zero-two-one-Fin-3) Z →
    triple-fixed-by-cycle-zero-two-one
  triple-fixed-by-cycle-zero-two-one-fixed-map =
    map-Σ _
      ( ev-zero-one-two-Fin-3 (λ _ → Z))
      ( λ g K →
        ev-zero-one-two-Fin-3
          ( λ i → g i ＝ g (cycle-zero-two-one-Fin-3 i))
          ( K star))

  abstract
    is-equiv-triple-fixed-by-cycle-zero-two-one-fixed-map :
      is-equiv triple-fixed-by-cycle-zero-two-one-fixed-map
    is-equiv-triple-fixed-by-cycle-zero-two-one-fixed-map =
      is-equiv-map-Σ _
        ( dependent-universal-property-Fin-3 (λ _ → Z))
        ( λ g →
          is-equiv-comp _ _
            ( dependent-universal-property-unit
              ( λ _ → (i : Fin 3) → g i ＝ g (cycle-zero-two-one-Fin-3 i)))
            ( dependent-universal-property-Fin-3
              ( λ i → g i ＝ g (cycle-zero-two-one-Fin-3 i))))
```

### Three-sheeted covers of the circle whose monodromy is a transposition

```agda
module _
  {l1 : Level} (P : 𝕊¹ → UU l1) (e : Fin 3 ≃ P base-𝕊¹)
  (H :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr P loop-𝕊¹))
  where

  vertex-total-space-transposition-cover-𝕊¹ : Fin 3 → Σ 𝕊¹ P
  vertex-total-space-transposition-cover-𝕊¹ =
    vertex-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → transposition-zero-one-Fin-3)
      ( λ _ → H)

  edge-total-space-transposition-cover-𝕊¹ :
    (i : Fin 3) →
    vertex-total-space-transposition-cover-𝕊¹ i ＝
    vertex-total-space-transposition-cover-𝕊¹ (transposition-zero-one-Fin-3 i)
  edge-total-space-transposition-cover-𝕊¹ =
    edge-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → transposition-zero-one-Fin-3)
      ( λ _ → H)
      ( star)

  compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹ :
    (i : Fin 3) →
    ap pr1 (edge-total-space-transposition-cover-𝕊¹ i) ＝ loop-𝕊¹
  compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹ =
    compute-ap-pr1-edge-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → transposition-zero-one-Fin-3)
      ( λ _ → H)
      ( star)

  double-free-loop-total-space-transposition-cover-𝕊¹ : free-loop (Σ 𝕊¹ P)
  pr1 double-free-loop-total-space-transposition-cover-𝕊¹ =
    vertex-total-space-transposition-cover-𝕊¹ (zero-Fin 2)
  pr2 double-free-loop-total-space-transposition-cover-𝕊¹ =
    edge-total-space-transposition-cover-𝕊¹ (zero-Fin 2) ∙
    edge-total-space-transposition-cover-𝕊¹ (one-Fin 2)

  single-free-loop-total-space-transposition-cover-𝕊¹ : free-loop (Σ 𝕊¹ P)
  pr1 single-free-loop-total-space-transposition-cover-𝕊¹ =
    vertex-total-space-transposition-cover-𝕊¹ (neg-one-Fin 2)
  pr2 single-free-loop-total-space-transposition-cover-𝕊¹ =
    edge-total-space-transposition-cover-𝕊¹ (neg-one-Fin 2)

  htpy-ev-pair-of-free-loops-total-space-transposition-cover-𝕊¹ :
    {l2 : Level} (Z : UU l2) →
    ev-pair-of-free-loops
      ( double-free-loop-total-space-transposition-cover-𝕊¹)
      ( single-free-loop-total-space-transposition-cover-𝕊¹)
      ( Z) ~
    ( pair-of-free-loops-triple-fixed-by-transposition-zero-one Z) ∘
    ( triple-fixed-by-transposition-zero-one-fixed-map Z) ∘
    ( ev-vertex-edge-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → transposition-zero-one-Fin-3)
      ( λ _ → H)
      ( Z))
  htpy-ev-pair-of-free-loops-total-space-transposition-cover-𝕊¹ Z k =
    eq-pair
      ( eq-pair-eq-fiber
        ( ap-concat k
          ( edge-total-space-transposition-cover-𝕊¹ (zero-Fin 2))
          ( edge-total-space-transposition-cover-𝕊¹ (one-Fin 2))))
      ( refl)

  abstract
    universal-property-two-circles-total-space-transposition-cover-𝕊¹ :
      universal-property-two-circles
        ( double-free-loop-total-space-transposition-cover-𝕊¹)
        ( single-free-loop-total-space-transposition-cover-𝕊¹)
    universal-property-two-circles-total-space-transposition-cover-𝕊¹ Z =
      is-equiv-htpy _
        ( htpy-ev-pair-of-free-loops-total-space-transposition-cover-𝕊¹ Z)
        ( is-equiv-comp _ _
          ( is-equiv-ev-vertex-edge-total-space-family-bouquet-structure
            ( bouquet-structure-𝕊¹)
            ( P)
            ( e)
            ( λ _ → transposition-zero-one-Fin-3)
            ( λ _ → H)
            ( Z)
            ( up-bouquet-structure-𝕊¹))
          ( is-equiv-comp _ _
            ( is-equiv-triple-fixed-by-transposition-zero-one-fixed-map Z)
            ( is-equiv-pair-of-free-loops-triple-fixed-by-transposition-zero-one
              ( Z))))

  double-map-total-space-transposition-cover-𝕊¹ : 𝕊¹ → Σ 𝕊¹ P
  double-map-total-space-transposition-cover-𝕊¹ =
    map-apply-universal-property-𝕊¹
      ( base-free-loop double-free-loop-total-space-transposition-cover-𝕊¹)
      ( loop-free-loop double-free-loop-total-space-transposition-cover-𝕊¹)

  single-map-total-space-transposition-cover-𝕊¹ : 𝕊¹ → Σ 𝕊¹ P
  single-map-total-space-transposition-cover-𝕊¹ =
    map-apply-universal-property-𝕊¹
      ( base-free-loop single-free-loop-total-space-transposition-cover-𝕊¹)
      ( loop-free-loop single-free-loop-total-space-transposition-cover-𝕊¹)

  map-compute-total-space-transposition-cover-𝕊¹ : 𝕊¹ + 𝕊¹ → Σ 𝕊¹ P
  map-compute-total-space-transposition-cover-𝕊¹ =
    rec-coproduct
      ( double-map-total-space-transposition-cover-𝕊¹)
      ( single-map-total-space-transposition-cover-𝕊¹)

  is-equiv-map-compute-total-space-transposition-cover-𝕊¹ :
    is-equiv map-compute-total-space-transposition-cover-𝕊¹
  is-equiv-map-compute-total-space-transposition-cover-𝕊¹ =
    is-equiv-rec-coproduct-universal-property-two-circles
      ( double-free-loop-total-space-transposition-cover-𝕊¹)
      ( single-free-loop-total-space-transposition-cover-𝕊¹)
      ( double-map-total-space-transposition-cover-𝕊¹)
      ( single-map-total-space-transposition-cover-𝕊¹)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( universal-property-two-circles-total-space-transposition-cover-𝕊¹)

  compute-ap-pr1-double-loop-total-space-transposition-cover-𝕊¹ :
    ap pr1 (loop-free-loop double-free-loop-total-space-transposition-cover-𝕊¹) ＝
    loop-𝕊¹ ∙ loop-𝕊¹
  compute-ap-pr1-double-loop-total-space-transposition-cover-𝕊¹ =
    ( ap-concat pr1
      ( edge-total-space-transposition-cover-𝕊¹ (zero-Fin 2))
      ( edge-total-space-transposition-cover-𝕊¹ (one-Fin 2))) ∙
    ( ap-binary
      ( _∙_)
      ( compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹ (zero-Fin 2))
      ( compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹ (one-Fin 2)))

  has-free-loop-pr1-single-map-total-space-transposition-cover-𝕊¹ :
    has-free-loop-map-𝕊¹
      ( pr1 ∘ single-map-total-space-transposition-cover-𝕊¹)
      ( base-𝕊¹ , loop-𝕊¹)
  has-free-loop-pr1-single-map-total-space-transposition-cover-𝕊¹ =
    has-free-loop-eq-loop-map-𝕊¹
      ( pr1 ∘ single-map-total-space-transposition-cover-𝕊¹)
      ( compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹ (neg-one-Fin 2))
      ( has-free-loop-comp-map-𝕊¹ pr1
        ( single-map-total-space-transposition-cover-𝕊¹)
        ( has-free-loop-map-apply-universal-property-𝕊¹ _ _))
```

### Three-sheeted covers of the circle whose monodromy is a 3-cycle

```agda
module _
  {l1 : Level} (P : 𝕊¹ → UU l1) (e : Fin 3 ≃ P base-𝕊¹)
  (H :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr P loop-𝕊¹))
  where

  vertex-total-space-cycle-cover-𝕊¹ : Fin 3 → Σ 𝕊¹ P
  vertex-total-space-cycle-cover-𝕊¹ =
    vertex-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → cycle-zero-two-one-Fin-3)
      ( λ _ → H)

  edge-total-space-cycle-cover-𝕊¹ :
    (i : Fin 3) →
    vertex-total-space-cycle-cover-𝕊¹ i ＝
    vertex-total-space-cycle-cover-𝕊¹ (cycle-zero-two-one-Fin-3 i)
  edge-total-space-cycle-cover-𝕊¹ =
    edge-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → cycle-zero-two-one-Fin-3)
      ( λ _ → H)
      ( star)

  compute-ap-pr1-edge-total-space-cycle-cover-𝕊¹ :
    (i : Fin 3) → ap pr1 (edge-total-space-cycle-cover-𝕊¹ i) ＝ loop-𝕊¹
  compute-ap-pr1-edge-total-space-cycle-cover-𝕊¹ =
    compute-ap-pr1-edge-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → cycle-zero-two-one-Fin-3)
      ( λ _ → H)
      ( star)

  free-loop-total-space-cycle-cover-𝕊¹ : free-loop (Σ 𝕊¹ P)
  pr1 free-loop-total-space-cycle-cover-𝕊¹ =
    vertex-total-space-cycle-cover-𝕊¹ (zero-Fin 2)
  pr2 free-loop-total-space-cycle-cover-𝕊¹ =
    ( edge-total-space-cycle-cover-𝕊¹ (zero-Fin 2) ∙
      edge-total-space-cycle-cover-𝕊¹ (neg-one-Fin 2)) ∙
    ( edge-total-space-cycle-cover-𝕊¹ (one-Fin 2))

  htpy-ev-free-loop-total-space-cycle-cover-𝕊¹ :
    {l2 : Level} (Z : UU l2) →
    ev-free-loop free-loop-total-space-cycle-cover-𝕊¹ Z ~
    ( free-loop-triple-fixed-by-cycle-zero-two-one Z) ∘
    ( triple-fixed-by-cycle-zero-two-one-fixed-map Z) ∘
    ( ev-vertex-edge-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( P)
      ( e)
      ( λ _ → cycle-zero-two-one-Fin-3)
      ( λ _ → H)
      ( Z))
  htpy-ev-free-loop-total-space-cycle-cover-𝕊¹ Z k =
    eq-pair-eq-fiber
      ( ( ap-concat k
          ( edge-total-space-cycle-cover-𝕊¹ (zero-Fin 2) ∙
            edge-total-space-cycle-cover-𝕊¹ (neg-one-Fin 2))
          ( edge-total-space-cycle-cover-𝕊¹ (one-Fin 2))) ∙
        ( ap
          ( _∙ ap k (edge-total-space-cycle-cover-𝕊¹ (one-Fin 2)))
          ( ap-concat k
            ( edge-total-space-cycle-cover-𝕊¹ (zero-Fin 2))
            ( edge-total-space-cycle-cover-𝕊¹ (neg-one-Fin 2)))))

  abstract
    universal-property-circle-total-space-cycle-cover-𝕊¹ :
      universal-property-circle free-loop-total-space-cycle-cover-𝕊¹
    universal-property-circle-total-space-cycle-cover-𝕊¹ Z =
      is-equiv-htpy _
        ( htpy-ev-free-loop-total-space-cycle-cover-𝕊¹ Z)
        ( is-equiv-comp _ _
          ( is-equiv-ev-vertex-edge-total-space-family-bouquet-structure
            ( bouquet-structure-𝕊¹)
            ( P)
            ( e)
            ( λ _ → cycle-zero-two-one-Fin-3)
            ( λ _ → H)
            ( Z)
            ( up-bouquet-structure-𝕊¹))
          ( is-equiv-comp _ _
            ( is-equiv-triple-fixed-by-cycle-zero-two-one-fixed-map Z)
            ( is-equiv-free-loop-triple-fixed-by-cycle-zero-two-one Z)))

  map-compute-total-space-cycle-cover-𝕊¹ : 𝕊¹ → Σ 𝕊¹ P
  map-compute-total-space-cycle-cover-𝕊¹ =
    map-apply-universal-property-𝕊¹
      ( base-free-loop free-loop-total-space-cycle-cover-𝕊¹)
      ( loop-free-loop free-loop-total-space-cycle-cover-𝕊¹)

  is-equiv-map-compute-total-space-cycle-cover-𝕊¹ :
    is-equiv map-compute-total-space-cycle-cover-𝕊¹
  is-equiv-map-compute-total-space-cycle-cover-𝕊¹ =
    is-equiv-Eq-ev-free-loop-universal-property-circle
      ( free-loop-𝕊¹)
      ( map-compute-total-space-cycle-cover-𝕊¹)
      ( universal-property-𝕊¹)
      ( free-loop-total-space-cycle-cover-𝕊¹)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( universal-property-circle-total-space-cycle-cover-𝕊¹)

  compute-ap-pr1-loop-total-space-cycle-cover-𝕊¹ :
    ap pr1 (loop-free-loop free-loop-total-space-cycle-cover-𝕊¹) ＝
    (loop-𝕊¹ ∙ loop-𝕊¹) ∙ loop-𝕊¹
  compute-ap-pr1-loop-total-space-cycle-cover-𝕊¹ =
    ( ap-concat pr1
      ( edge-total-space-cycle-cover-𝕊¹ (zero-Fin 2) ∙
        edge-total-space-cycle-cover-𝕊¹ (neg-one-Fin 2))
      ( edge-total-space-cycle-cover-𝕊¹ (one-Fin 2))) ∙
    ( ap-binary
      ( _∙_)
      ( ( ap-concat pr1
          ( edge-total-space-cycle-cover-𝕊¹ (zero-Fin 2))
          ( edge-total-space-cycle-cover-𝕊¹ (neg-one-Fin 2))) ∙
        ( ap-binary
          ( _∙_)
          ( compute-ap-pr1-edge-total-space-cycle-cover-𝕊¹ (zero-Fin 2))
          ( compute-ap-pr1-edge-total-space-cycle-cover-𝕊¹ (neg-one-Fin 2))))
      ( compute-ap-pr1-edge-total-space-cycle-cover-𝕊¹ (one-Fin 2)))

  has-free-loop-pr1-map-compute-total-space-cycle-cover-𝕊¹ :
    has-free-loop-map-𝕊¹
      ( pr1 ∘ map-compute-total-space-cycle-cover-𝕊¹)
      ( base-𝕊¹ , (loop-𝕊¹ ∙ loop-𝕊¹) ∙ loop-𝕊¹)
  has-free-loop-pr1-map-compute-total-space-cycle-cover-𝕊¹ =
    has-free-loop-eq-loop-map-𝕊¹
      ( pr1 ∘ map-compute-total-space-cycle-cover-𝕊¹)
      ( compute-ap-pr1-loop-total-space-cycle-cover-𝕊¹)
      ( has-free-loop-comp-map-𝕊¹ pr1
        ( map-compute-total-space-cycle-cover-𝕊¹)
        ( has-free-loop-map-apply-universal-property-𝕊¹ _ _))
```
