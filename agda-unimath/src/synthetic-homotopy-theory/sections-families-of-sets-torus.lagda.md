# Sections of families of sets over the torus

```agda
module synthetic-homotopy-theory.sections-families-of-sets-torus where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
```

</details>

## Idea

Let `S` be a family of [sets](foundation-core.sets.md) over the torus `𝕊¹ × 𝕊¹`.
An element `s₀ : S (base , base)` extends to a section of `S` as soon as it is
fixed by [transport](foundation-core.transport-along-identifications.md) along
the loop of each of the two [circles](synthetic-homotopy-theory.circle.md).
Indeed, by the dependent universal property of the circle `s₀` extends to a
section `σ` of `u ↦ S (u , base)`, and `σ u` is fixed by transport along the
loop of the second circle for every `u`, because this is a
[proposition](foundation-core.propositions.md) that holds at the base point.

## Definitions

```agda
module _
  {l : Level} (S : 𝕊¹ × 𝕊¹ → UU l) (H : (x : 𝕊¹ × 𝕊¹) → is-set (S x))
  (s₀ : S (base-𝕊¹ , base-𝕊¹))
  (α : tr (λ u → S (u , base-𝕊¹)) loop-𝕊¹ s₀ ＝ s₀)
  (β : tr (λ t → S (base-𝕊¹ , t)) loop-𝕊¹ s₀ ＝ s₀)
  where

  left-section-family-of-sets-torus : (u : 𝕊¹) → S (u , base-𝕊¹)
  left-section-family-of-sets-torus =
    function-apply-dependent-universal-property-𝕊¹
      ( λ u → S (u , base-𝕊¹))
      ( s₀)
      ( α)

  compute-base-left-section-family-of-sets-torus :
    left-section-family-of-sets-torus base-𝕊¹ ＝ s₀
  compute-base-left-section-family-of-sets-torus =
    base-dependent-universal-property-𝕊¹ (λ u → S (u , base-𝕊¹)) s₀ α

  abstract
    loop-left-section-family-of-sets-torus :
      (u : 𝕊¹) →
      tr (λ t → S (u , t)) loop-𝕊¹ (left-section-family-of-sets-torus u) ＝
      left-section-family-of-sets-torus u
    loop-left-section-family-of-sets-torus =
      apply-dependent-universal-property-is-0-connected
        ( base-𝕊¹)
        ( is-0-connected-𝕊¹)
        ( λ u →
          Id-Prop
            ( S (u , base-𝕊¹) , H (u , base-𝕊¹))
            ( tr
              ( λ t → S (u , t))
              ( loop-𝕊¹)
              ( left-section-family-of-sets-torus u))
            ( left-section-family-of-sets-torus u))
        ( ( ap
            ( tr (λ t → S (base-𝕊¹ , t)) loop-𝕊¹)
            ( compute-base-left-section-family-of-sets-torus)) ∙
          ( β) ∙
          ( inv compute-base-left-section-family-of-sets-torus))

  section-family-of-sets-torus : (x : 𝕊¹ × 𝕊¹) → S x
  section-family-of-sets-torus (u , t) =
    function-apply-dependent-universal-property-𝕊¹
      ( λ t' → S (u , t'))
      ( left-section-family-of-sets-torus u)
      ( loop-left-section-family-of-sets-torus u)
      ( t)

  compute-base-section-family-of-sets-torus :
    section-family-of-sets-torus (base-𝕊¹ , base-𝕊¹) ＝ s₀
  compute-base-section-family-of-sets-torus =
    ( base-dependent-universal-property-𝕊¹
      ( λ t → S (base-𝕊¹ , t))
      ( left-section-family-of-sets-torus base-𝕊¹)
      ( loop-left-section-family-of-sets-torus base-𝕊¹)) ∙
    ( compute-base-left-section-family-of-sets-torus)
```
