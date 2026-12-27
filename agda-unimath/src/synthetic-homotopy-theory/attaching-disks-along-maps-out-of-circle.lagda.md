# Attaching disks along maps out of the circle

```agda
module synthetic-homotopy-theory.attaching-disks-along-maps-out-of-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.homotopy-induction
open import foundation.identity-types
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.type-theoretic-principle-of-choice
open import foundation.universal-property-coproduct-types
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a family of maps `∂ᵢ : 𝕊¹ → V` out of the
[circle](synthetic-homotopy-theory.circle.md), indexed by `i : I`. The
[pushout](synthetic-homotopy-theory.pushouts.md) `U` of the span

```text
         ∂            pr1
  V <------- I × 𝕊¹ -------> I
```

is obtained from `V` by attaching a disk along every circle `∂ᵢ`. If `∂ᵢ`
[has the free loop](synthetic-homotopy-theory.free-loops-of-maps-out-of-circle.md)
`(xᵢ , wᵢ)`, then a map `U → Z` is a map `f : V → Z` equipped with
[identifications](foundation-core.identity-types.md) `ap f wᵢ ＝ refl`.

Suppose that `V` has the
[universal property of the bouquet of circles](synthetic-homotopy-theory.universal-property-bouquets-of-circles.md)
indexed by a [coproduct](foundation-core.coproduct-types.md) `I + B`, and that
the loops `wᵢ` are the generators indexed by `I`. Then `U` has the universal
property of the bouquet of circles indexed by `B`, with the images of the
generators indexed by `B` as its loops.

## Properties

### Cocones under the span of a family of maps out of the circle

```agda
module _
  {l1 l2 : Level} {I : UU l1} {V : UU l2} (∂ : I × 𝕊¹ → V)
  (x : I → V) (w : (i : I) → x i ＝ x i)
  (E : (i : I) → has-free-loop-map-𝕊¹ (λ u → ∂ (i , u)) (x i , w i))
  {l3 : Level} (Z : UU l3)
  where

  equiv-eq-refl-ap-loop-cocone-family-of-maps-𝕊¹ :
    cocone ∂ pr1 Z ≃ Σ (V → Z) (λ f → (i : I) → ap f (w i) ＝ refl)
  equiv-eq-refl-ap-loop-cocone-family-of-maps-𝕊¹ =
    equiv-tot
      ( λ f →
        ( equiv-Π-equiv-family
          ( λ i →
            equiv-eq-refl-is-null-homotopic-has-free-loop-map-𝕊¹
              ( λ u → f (∂ (i , u)))
              ( has-free-loop-comp-map-𝕊¹ f (λ u → ∂ (i , u)) (E i)))) ∘e
        ( inv-distributive-Π-Σ) ∘e
        ( equiv-tot (λ c → equiv-ev-pair)))
```

### Bouquet structures indexed by a coproduct with trivial loops on the left summand

```agda
module _
  {l1 l2 l3 : Level} (I : UU l1) (B : UU l2) (Z : UU l3)
  where

  right-summand-bouquet-structure :
    bouquet-structure (I + B) Z → bouquet-structure B Z
  right-summand-bouquet-structure (z , L) = (z , L ∘ inr)

  right-summand-bouquet-structure-eq-refl-left-summand :
    Σ ( bouquet-structure (I + B) Z)
      ( λ σ → (i : I) → loop-bouquet-structure σ (inl i) ＝ refl) →
    bouquet-structure B Z
  right-summand-bouquet-structure-eq-refl-left-summand (σ , r) =
    right-summand-bouquet-structure σ

  module _
    (z : Z)
    where

    is-equiv-pr2-pr1-eq-refl-pair-of-families-of-loops :
      is-equiv
        ( λ ( t :
              Σ ( (I → z ＝ z) × (B → z ＝ z))
                ( λ KM → pr1 KM ~ (λ _ → refl))) →
          pr2 (pr1 t))
    is-equiv-pr2-pr1-eq-refl-pair-of-families-of-loops =
      is-equiv-is-invertible
        ( λ M → (((λ _ → refl) , M) , refl-htpy))
        ( refl-htpy)
        ( λ ((K , M) , r) →
          ap
            ( λ t → ((pr1 t , M) , pr2 t))
            ( eq-is-contr
              ( is-torsorial-htpy' (λ _ → refl))
              { (λ _ → refl) , refl-htpy}
              { K , r}))

    is-equiv-right-summand-family-of-loops-eq-refl-left-summand :
      is-equiv
        ( λ ( t :
              Σ ( I + B → z ＝ z)
                ( λ L → (i : I) → L (inl i) ＝ refl)) →
          pr1 t ∘ inr)
    is-equiv-right-summand-family-of-loops-eq-refl-left-summand =
      is-equiv-comp
        ( λ ( t :
              Σ ( (I → z ＝ z) × (B → z ＝ z))
                ( λ KM → pr1 KM ~ (λ _ → refl))) →
          pr2 (pr1 t))
        ( map-Σ
          ( λ KM → pr1 KM ~ (λ _ → refl))
          ( ev-inl-inr (λ _ → z ＝ z))
          ( λ L → id))
        ( is-equiv-map-Σ
          ( λ KM → pr1 KM ~ (λ _ → refl))
          ( universal-property-coproduct (z ＝ z))
          ( λ L → is-equiv-id))
        ( is-equiv-pr2-pr1-eq-refl-pair-of-families-of-loops)

  abstract
    is-equiv-right-summand-bouquet-structure-eq-refl-left-summand :
      is-equiv right-summand-bouquet-structure-eq-refl-left-summand
    is-equiv-right-summand-bouquet-structure-eq-refl-left-summand =
      is-equiv-comp
        ( tot (λ z t → pr1 t ∘ inr))
        ( map-associative-Σ)
        ( is-equiv-map-associative-Σ)
        ( is-equiv-tot-is-fiberwise-equiv
          ( is-equiv-right-summand-family-of-loops-eq-refl-left-summand))
```

### Attaching disks along generators of a bouquet of circles

```agda
module _
  {l1 l2 l3 l4 : Level} {I : UU l1} {B : UU l2} {V : UU l3} {U : UU l4}
  (s : bouquet-structure (I + B) V)
  (∂ : I × 𝕊¹ → V)
  (E :
    (i : I) →
    has-free-loop-map-𝕊¹
      ( λ u → ∂ (i , u))
      ( base-bouquet-structure s , loop-bouquet-structure s (inl i)))
  (c : cocone ∂ pr1 U)
  where

  bouquet-structure-cocone-family-of-generators-bouquet-structure :
    bouquet-structure B U
  bouquet-structure-cocone-family-of-generators-bouquet-structure =
    right-summand-bouquet-structure I B U
      ( ev-bouquet-structure s U (horizontal-map-cocone ∂ pr1 c))

  map-bouquet-structure-cocone-family-of-generators-bouquet-structure :
    {l : Level} (Z : UU l) → cocone ∂ pr1 Z → bouquet-structure B Z
  map-bouquet-structure-cocone-family-of-generators-bouquet-structure Z =
    ( right-summand-bouquet-structure-eq-refl-left-summand I B Z) ∘
    ( map-Σ
      ( λ σ → (i : I) → loop-bouquet-structure σ (inl i) ＝ refl)
      ( ev-bouquet-structure s Z)
      ( λ f → id)) ∘
    ( map-equiv
      ( equiv-eq-refl-ap-loop-cocone-family-of-maps-𝕊¹ ∂
        ( λ _ → base-bouquet-structure s)
        ( λ i → loop-bouquet-structure s (inl i))
        ( E)
        ( Z)))

  abstract
    up-bouquet-structure-cocone-family-of-generators-bouquet-structure :
      universal-property-bouquet-of-circles s →
      universal-property-pushout ∂ pr1 c →
      universal-property-bouquet-of-circles
        ( bouquet-structure-cocone-family-of-generators-bouquet-structure)
    up-bouquet-structure-cocone-family-of-generators-bouquet-structure
      up-s up-c Z =
      is-equiv-htpy
        ( map-bouquet-structure-cocone-family-of-generators-bouquet-structure
            ( Z) ∘
          cocone-map ∂ pr1 c)
        ( λ h →
          ap
            ( right-summand-bouquet-structure I B Z)
            ( htpy-ev-bouquet-structure-precomp s
              ( horizontal-map-cocone ∂ pr1 c)
              ( Z)
              ( h)))
        ( is-equiv-comp
          ( map-bouquet-structure-cocone-family-of-generators-bouquet-structure
            ( Z))
          ( cocone-map ∂ pr1 c)
          ( up-c Z)
          ( is-equiv-comp
            ( right-summand-bouquet-structure-eq-refl-left-summand I B Z)
            ( ( map-Σ
                ( λ σ → (i : I) → loop-bouquet-structure σ (inl i) ＝ refl)
                ( ev-bouquet-structure s Z)
                ( λ f → id)) ∘
              ( map-equiv
                ( equiv-eq-refl-ap-loop-cocone-family-of-maps-𝕊¹ ∂
                  ( λ _ → base-bouquet-structure s)
                  ( λ i → loop-bouquet-structure s (inl i))
                  ( E)
                  ( Z))))
            ( is-equiv-comp
              ( map-Σ
                ( λ σ → (i : I) → loop-bouquet-structure σ (inl i) ＝ refl)
                ( ev-bouquet-structure s Z)
                ( λ f → id))
              ( map-equiv
                ( equiv-eq-refl-ap-loop-cocone-family-of-maps-𝕊¹ ∂
                  ( λ _ → base-bouquet-structure s)
                  ( λ i → loop-bouquet-structure s (inl i))
                  ( E)
                  ( Z)))
              ( is-equiv-map-equiv
                ( equiv-eq-refl-ap-loop-cocone-family-of-maps-𝕊¹ ∂
                  ( λ _ → base-bouquet-structure s)
                  ( λ i → loop-bouquet-structure s (inl i))
                  ( E)
                  ( Z)))
              ( is-equiv-map-Σ
                ( λ σ → (i : I) → loop-bouquet-structure σ (inl i) ＝ refl)
                ( up-s Z)
                ( λ f → is-equiv-id)))
            ( is-equiv-right-summand-bouquet-structure-eq-refl-left-summand
              ( I)
              ( B)
              ( Z))))
```
