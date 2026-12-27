# Three-sheeted covers of bouquets of two circles

```agda
module synthetic-homotopy-theory.three-sheeted-covers-bouquets-of-two-circles where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.unit-type
open import foundation.universal-property-coproduct-types
open import foundation.universal-property-unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles

open import univalent-combinatorics.coproduct-types
open import univalent-combinatorics.finite-types
open import univalent-combinatorics.permutations-standard-3-element-type
open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.universal-property-standard-finite-types
```

</details>

## Idea

Let `X` be a type with a
[bouquet structure](synthetic-homotopy-theory.universal-property-bouquets-of-circles.md)
`(x₀ , a , b)` of two loops that satisfies the universal property of the
bouquet of circles. Consider a type family `Q` over `X` equipped with an
[equivalence](foundation-core.equivalences.md) `e : Fin 3 ≃ Q x₀` under which
transport along `a` is the transposition `(0 1)` and transport along `b` is the
3-cycle `(0 2 1)`.

By the
[flattening lemma](synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles.md),
the total space `Σ X Q` is the graph with vertices `v₀`, `v₁`, `v₂` and edges

```text
  a₀ : v₀ ＝ v₁    a₁ : v₁ ＝ v₀    a₂ : v₂ ＝ v₂
  b₀ : v₀ ＝ v₂    b₁ : v₁ ＝ v₀    b₂ : v₂ ＝ v₁,
```

where the edges `aᵢ` lie over `a` and the edges `bᵢ` lie over `b`. Contracting
the edges `a₀` and `b₀` shows that `Σ X Q` has the universal property of the
bouquet of four circles, with the loops

```text
  ξ₁ := a₀ ∙ a₁    ξ₂ := a₀ ∙ b₁    ξ₃ := (b₀ ∙ a₂) ∙ b₀⁻¹    ξ₄ := (b₀ ∙ b₂) ∙ a₀⁻¹
```

at `v₀`.

## Definitions

### The permutations of the sheets

```agda
permutation-three-sheeted-cover-bouquet-of-two-circles :
  unit + unit → Fin 3 → Fin 3
permutation-three-sheeted-cover-bouquet-of-two-circles (inl star) =
  transposition-zero-one-Fin-3
permutation-three-sheeted-cover-bouquet-of-two-circles (inr star) =
  cycle-zero-two-one-Fin-3
```

### The index type of the four loops

```agda
index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles : UU lzero
index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles =
  (unit + unit) + (unit + unit)

is-finite-index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles :
  is-finite index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles
is-finite-index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles =
  is-finite-coproduct
    ( is-finite-coproduct is-finite-unit is-finite-unit)
    ( is-finite-coproduct is-finite-unit is-finite-unit)
```

### Three points with six identifications between them form a bouquet structure of four loops

```agda
module _
  {l : Level} (Z : UU l)
  where

  triple-fixed-by-transposition-and-cycle : UU l
  triple-fixed-by-transposition-and-cycle =
    Σ ( Z × (Z × Z))
      ( λ t →
        ( ( pr1 t ＝ pr1 (pr2 t)) ×
          ( ( pr1 (pr2 t) ＝ pr1 t) × (pr2 (pr2 t) ＝ pr2 (pr2 t)))) ×
        ( ( pr1 t ＝ pr2 (pr2 t)) ×
          ( ( pr1 (pr2 t) ＝ pr1 t) × (pr2 (pr2 t) ＝ pr1 (pr2 t)))))

  loop-triple-fixed-by-transposition-and-cycle :
    (t : triple-fixed-by-transposition-and-cycle) →
    index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles →
    pr1 (pr1 t) ＝ pr1 (pr1 t)
  loop-triple-fixed-by-transposition-and-cycle
    ( t , (a₀ , a₁ , a₂) , (b₀ , b₁ , b₂)) (inl (inl star)) =
    a₀ ∙ a₁
  loop-triple-fixed-by-transposition-and-cycle
    ( t , (a₀ , a₁ , a₂) , (b₀ , b₁ , b₂)) (inl (inr star)) =
    a₀ ∙ b₁
  loop-triple-fixed-by-transposition-and-cycle
    ( t , (a₀ , a₁ , a₂) , (b₀ , b₁ , b₂)) (inr (inl star)) =
    (b₀ ∙ a₂) ∙ inv b₀
  loop-triple-fixed-by-transposition-and-cycle
    ( t , (a₀ , a₁ , a₂) , (b₀ , b₁ , b₂)) (inr (inr star)) =
    (b₀ ∙ b₂) ∙ inv a₀

  bouquet-structure-triple-fixed-by-transposition-and-cycle :
    triple-fixed-by-transposition-and-cycle →
    bouquet-structure
      ( index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles)
      ( Z)
  pr1 (bouquet-structure-triple-fixed-by-transposition-and-cycle t) =
    pr1 (pr1 t)
  pr2 (bouquet-structure-triple-fixed-by-transposition-and-cycle t) =
    loop-triple-fixed-by-transposition-and-cycle t

  triple-fixed-by-transposition-and-cycle-bouquet-structure :
    bouquet-structure
      ( index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles)
      ( Z) →
    triple-fixed-by-transposition-and-cycle
  triple-fixed-by-transposition-and-cycle-bouquet-structure (z , L) =
    ( ( z , z , z) ,
      ( refl , L (inl (inl star)) , L (inr (inl star))) ,
      ( refl , L (inl (inr star)) , L (inr (inr star))))

  is-section-triple-fixed-by-transposition-and-cycle-bouquet-structure :
    bouquet-structure-triple-fixed-by-transposition-and-cycle ∘
    triple-fixed-by-transposition-and-cycle-bouquet-structure ~
    id
  is-section-triple-fixed-by-transposition-and-cycle-bouquet-structure
    ( z , L) =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ where
          (inl (inl star)) → refl
          (inl (inr star)) → refl
          (inr (inl star)) → right-unit
          (inr (inr star)) → right-unit))

  is-retraction-triple-fixed-by-transposition-and-cycle-bouquet-structure :
    triple-fixed-by-transposition-and-cycle-bouquet-structure ∘
    bouquet-structure-triple-fixed-by-transposition-and-cycle ~
    id
  is-retraction-triple-fixed-by-transposition-and-cycle-bouquet-structure
    ( (z₀ , .z₀ , .z₀) , (refl , a₁ , a₂) , (refl , b₁ , b₂)) =
    ap-binary
      ( λ x y → ((z₀ , z₀ , z₀) , (refl , a₁ , x) , (refl , b₁ , y)))
      ( right-unit)
      ( right-unit)

  is-equiv-bouquet-structure-triple-fixed-by-transposition-and-cycle :
    is-equiv bouquet-structure-triple-fixed-by-transposition-and-cycle
  is-equiv-bouquet-structure-triple-fixed-by-transposition-and-cycle =
    is-equiv-is-invertible
      ( triple-fixed-by-transposition-and-cycle-bouquet-structure)
      ( is-section-triple-fixed-by-transposition-and-cycle-bouquet-structure)
      ( is-retraction-triple-fixed-by-transposition-and-cycle-bouquet-structure)

  triple-fixed-by-transposition-and-cycle-fixed-map :
    fixed-map-family-of-maps
      ( permutation-three-sheeted-cover-bouquet-of-two-circles)
      ( Z) →
    triple-fixed-by-transposition-and-cycle
  triple-fixed-by-transposition-and-cycle-fixed-map =
    map-Σ _
      ( ev-zero-one-two-Fin-3 (λ _ → Z))
      ( λ g K →
        ( ev-zero-one-two-Fin-3
          ( λ i → g i ＝ g (transposition-zero-one-Fin-3 i))
          ( K (inl star))) ,
        ( ev-zero-one-two-Fin-3
          ( λ i → g i ＝ g (cycle-zero-two-one-Fin-3 i))
          ( K (inr star))))

  abstract
    is-equiv-triple-fixed-by-transposition-and-cycle-fixed-map :
      is-equiv triple-fixed-by-transposition-and-cycle-fixed-map
    is-equiv-triple-fixed-by-transposition-and-cycle-fixed-map =
      is-equiv-map-Σ _
        ( dependent-universal-property-Fin-3 (λ _ → Z))
        ( λ g →
          is-equiv-comp
            ( map-product
              ( ( ev-zero-one-two-Fin-3
                  ( λ i → g i ＝ g (transposition-zero-one-Fin-3 i))) ∘
                ( ev-star
                  ( λ _ →
                    (i : Fin 3) → g i ＝ g (transposition-zero-one-Fin-3 i))))
              ( ( ev-zero-one-two-Fin-3
                  ( λ i → g i ＝ g (cycle-zero-two-one-Fin-3 i))) ∘
                ( ev-star
                  ( λ _ →
                    (i : Fin 3) → g i ＝ g (cycle-zero-two-one-Fin-3 i)))))
            ( ev-inl-inr
              ( λ a →
                g ~
                g ∘ permutation-three-sheeted-cover-bouquet-of-two-circles a))
            ( dependent-universal-property-coproduct
              ( λ a →
                g ~
                g ∘ permutation-three-sheeted-cover-bouquet-of-two-circles a))
            ( is-equiv-map-product _ _
              ( is-equiv-comp _ _
                ( dependent-universal-property-unit _)
                ( dependent-universal-property-Fin-3 _))
              ( is-equiv-comp _ _
                ( dependent-universal-property-unit _)
                ( dependent-universal-property-Fin-3 _))))
```

### The vertices, edges and loops of the total space

```agda
module _
  {l1 l2 : Level} {X : UU l1} (s : bouquet-structure (unit + unit) X)
  (Q : X → UU l2) (e : Fin 3 ≃ Q (base-bouquet-structure s))
  (Ha :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inl star))))
  (Hb :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inr star))))
  where

  coherence-square-three-sheeted-cover-bouquet-of-two-circles :
    (a : unit + unit) →
    coherence-square-maps
      ( permutation-three-sheeted-cover-bouquet-of-two-circles a)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s a))
  coherence-square-three-sheeted-cover-bouquet-of-two-circles (inl star) = Ha
  coherence-square-three-sheeted-cover-bouquet-of-two-circles (inr star) = Hb

  vertex-total-space-three-sheeted-cover-bouquet-of-two-circles :
    Fin 3 → Σ X Q
  vertex-total-space-three-sheeted-cover-bouquet-of-two-circles =
    vertex-total-space-family-bouquet-structure s Q e
      ( permutation-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)

  first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles :
    (i : Fin 3) →
    vertex-total-space-three-sheeted-cover-bouquet-of-two-circles i ＝
    vertex-total-space-three-sheeted-cover-bouquet-of-two-circles
      ( transposition-zero-one-Fin-3 i)
  first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles =
    edge-total-space-family-bouquet-structure s Q e
      ( permutation-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)
      ( inl star)

  second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles :
    (i : Fin 3) →
    vertex-total-space-three-sheeted-cover-bouquet-of-two-circles i ＝
    vertex-total-space-three-sheeted-cover-bouquet-of-two-circles
      ( cycle-zero-two-one-Fin-3 i)
  second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles =
    edge-total-space-family-bouquet-structure s Q e
      ( permutation-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)
      ( inr star)

  compute-ap-pr1-first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles :
    (i : Fin 3) →
    ap pr1
      ( first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles i) ＝
    loop-bouquet-structure s (inl star)
  compute-ap-pr1-first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles =
    compute-ap-pr1-edge-total-space-family-bouquet-structure s Q e
      ( permutation-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)
      ( inl star)

  compute-ap-pr1-second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles :
    (i : Fin 3) →
    ap pr1
      ( second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles i) ＝
    loop-bouquet-structure s (inr star)
  compute-ap-pr1-second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles =
    compute-ap-pr1-edge-total-space-family-bouquet-structure s Q e
      ( permutation-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)
      ( inr star)

  triple-fixed-by-transposition-and-cycle-total-space-three-sheeted-cover-bouquet-of-two-circles :
    triple-fixed-by-transposition-and-cycle (Σ X Q)
  triple-fixed-by-transposition-and-cycle-total-space-three-sheeted-cover-bouquet-of-two-circles =
    ( ( vertex-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( zero-Fin 2)) ,
      ( vertex-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( one-Fin 2)) ,
      ( vertex-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( neg-one-Fin 2))) ,
    ( ( first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( zero-Fin 2)) ,
      ( first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( one-Fin 2)) ,
      ( first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( neg-one-Fin 2))) ,
    ( ( second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( zero-Fin 2)) ,
      ( second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( one-Fin 2)) ,
      ( second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        ( neg-one-Fin 2)))

  bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles :
    bouquet-structure
      ( index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles)
      ( Σ X Q)
  bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles =
    bouquet-structure-triple-fixed-by-transposition-and-cycle
      ( Σ X Q)
      ( triple-fixed-by-transposition-and-cycle-total-space-three-sheeted-cover-bouquet-of-two-circles)
```

## Properties

### The total space has the universal property of the bouquet of four circles

```agda
  module _
    {l3 : Level} (Z : UU l3) (k : Σ X Q → Z)
    (let a = first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles)
    (let b = second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles)
    where

    htpy-loop-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles :
      ( x :
        index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles) →
      ap k
        ( loop-bouquet-structure
          ( bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles)
          ( x)) ＝
      loop-triple-fixed-by-transposition-and-cycle Z
        ( triple-fixed-by-transposition-and-cycle-fixed-map Z
          ( ev-vertex-edge-total-space-family-bouquet-structure s Q e
            ( permutation-three-sheeted-cover-bouquet-of-two-circles)
            ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)
            ( Z)
            ( k)))
        ( x)
    htpy-loop-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
      ( inl (inl star)) =
      ap-concat k (a (zero-Fin 2)) (a (one-Fin 2))
    htpy-loop-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
      ( inl (inr star)) =
      ap-concat k (a (zero-Fin 2)) (b (one-Fin 2))
    htpy-loop-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
      ( inr (inl star)) =
      ( ap-concat k
        ( b (zero-Fin 2) ∙ a (neg-one-Fin 2))
        ( inv (b (zero-Fin 2)))) ∙
      ( ap-binary
        ( _∙_)
        ( ap-concat k (b (zero-Fin 2)) (a (neg-one-Fin 2)))
        ( ap-inv k (b (zero-Fin 2))))
    htpy-loop-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
      ( inr (inr star)) =
      ( ap-concat k
        ( b (zero-Fin 2) ∙ b (neg-one-Fin 2))
        ( inv (a (zero-Fin 2)))) ∙
      ( ap-binary
        ( _∙_)
        ( ap-concat k (b (zero-Fin 2)) (b (neg-one-Fin 2)))
        ( ap-inv k (a (zero-Fin 2))))

  htpy-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles :
    {l3 : Level} (Z : UU l3) →
    ev-bouquet-structure
      ( bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles)
      ( Z) ~
    ( bouquet-structure-triple-fixed-by-transposition-and-cycle Z) ∘
    ( triple-fixed-by-transposition-and-cycle-fixed-map Z) ∘
    ( ev-vertex-edge-total-space-family-bouquet-structure s Q e
      ( permutation-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)
      ( Z))
  htpy-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
    Z k =
    eq-pair-eq-fiber
      ( eq-htpy
        ( htpy-loop-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
          ( Z)
          ( k)))

  abstract
    up-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles :
      universal-property-bouquet-of-circles s →
      universal-property-bouquet-of-circles
        ( bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles)
    up-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
      up-s Z =
      is-equiv-htpy _
        ( htpy-ev-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
          ( Z))
        ( is-equiv-comp _ _
          ( is-equiv-ev-vertex-edge-total-space-family-bouquet-structure s Q e
            ( permutation-three-sheeted-cover-bouquet-of-two-circles)
            ( coherence-square-three-sheeted-cover-bouquet-of-two-circles)
            ( Z)
            ( up-s))
          ( is-equiv-comp _ _
            ( is-equiv-triple-fixed-by-transposition-and-cycle-fixed-map Z)
            ( is-equiv-bouquet-structure-triple-fixed-by-transposition-and-cycle
              ( Z))))
```
