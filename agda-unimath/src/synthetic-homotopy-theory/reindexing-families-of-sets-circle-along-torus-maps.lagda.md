# Reindexing families of sets over the circle along maps from the torus

```agda
module synthetic-homotopy-theory.reindexing-families-of-sets-circle-along-torus-maps where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.constant-type-families
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.sections-families-of-sets-torus
```

</details>

## Idea

Let `P` be a family of [sets](foundation-core.sets.md) over the
[circle](synthetic-homotopy-theory.circle.md), and let `F : 𝕊¹ × 𝕊¹ → 𝕊¹` be a
map with
[pair of loops](synthetic-homotopy-theory.maps-out-of-torus.md) `(ω₁ , ω₂)` at
the base point. Suppose that transport in `P` along `ω₁` is transport along the
loop of the circle, and that transport along `ω₂` is the identity. Then there
is a family of [equivalences](foundation-core.equivalences.md)

```text
  P u ≃ P (F (u , t))
```

indexed by the torus, whose value at the base point is transport along the
identification `base ＝ F (base , base)`. Indeed, the maps `P u → P (F (u , t))`
form a family of sets over the torus, so by the
[elimination principle of the torus into sets](synthetic-homotopy-theory.sections-families-of-sets-torus.md)
it suffices to check that this transport is compatible with the two loops.

## Definitions

### A lemma on transport along conjugate loops

```agda
module _
  {l1 l2 : Level} {A : UU l1} (P : A → UU l2)
  where

  coherence-tr-inv-coherence-square-loops :
    {x y : A} (e : y ＝ x) (l : x ＝ x) (l' : y ＝ y) (ω : x ＝ x) →
    l' ∙ e ＝ e ∙ ω → tr P ω ~ tr P l →
    (b : P x) → tr P l' (tr P (inv e) b) ＝ tr P (inv e) (tr P l b)
  coherence-tr-inv-coherence-square-loops refl l l' ω s K b =
    ap (λ q → tr P q b) (inv right-unit ∙ s) ∙ K b
```

### The family of maps

```agda
module _
  {l : Level} (P : 𝕊¹ → UU l) (H : (x : 𝕊¹) → is-set (P x))
  (F : 𝕊¹ × 𝕊¹ → 𝕊¹) {ω₁ ω₂ : base-𝕊¹ ＝ base-𝕊¹}
  (E : Eq-pair-of-loops-map-torus F base-𝕊¹ ω₁ ω₂)
  (K₁ : tr P ω₁ ~ tr P loop-𝕊¹) (K₂ : tr P ω₂ ~ id)
  where

  map-base-reindexing-family-of-sets-𝕊¹-map-torus :
    P base-𝕊¹ → P (F (base-𝕊¹ , base-𝕊¹))
  map-base-reindexing-family-of-sets-𝕊¹-map-torus = tr P (inv (pr1 E))

  map-reindexing-family-of-sets-𝕊¹-map-torus :
    (x : 𝕊¹ × 𝕊¹) → P (pr1 x) → P (F x)
  map-reindexing-family-of-sets-𝕊¹-map-torus =
    section-family-of-sets-torus
      ( λ x → P (pr1 x) → P (F x))
      ( λ x → is-set-function-type (H (F x)))
      ( map-base-reindexing-family-of-sets-𝕊¹-map-torus)
      ( map-equiv
        ( compute-dependent-identification-function-type
          ( P)
          ( λ u → P (F (u , base-𝕊¹)))
          ( loop-𝕊¹)
          ( map-base-reindexing-family-of-sets-𝕊¹-map-torus)
          ( map-base-reindexing-family-of-sets-𝕊¹-map-torus))
        ( λ b →
          ( inv
            ( substitution-law-tr P (left-circle-map-torus F) loop-𝕊¹)) ∙
          ( coherence-tr-inv-coherence-square-loops P
            ( pr1 E)
            ( loop-𝕊¹)
            ( ap (left-circle-map-torus F) loop-𝕊¹)
            ( ω₁)
            ( pr1 (pr2 E))
            ( K₁)
            ( b))))
      ( map-equiv
        ( compute-dependent-identification-function-type
          ( λ _ → P base-𝕊¹)
          ( λ t → P (F (base-𝕊¹ , t)))
          ( loop-𝕊¹)
          ( map-base-reindexing-family-of-sets-𝕊¹-map-torus)
          ( map-base-reindexing-family-of-sets-𝕊¹-map-torus))
        ( λ b →
          ( inv
            ( substitution-law-tr P (right-circle-map-torus F) loop-𝕊¹)) ∙
          ( coherence-tr-inv-coherence-square-loops P
            ( pr1 E)
            ( refl)
            ( ap (right-circle-map-torus F) loop-𝕊¹)
            ( ω₂)
            ( pr2 (pr2 E))
            ( K₂)
            ( b)) ∙
          ( ap
            ( map-base-reindexing-family-of-sets-𝕊¹-map-torus)
            ( inv (tr-constant-type-family loop-𝕊¹ b)))))

  compute-base-map-reindexing-family-of-sets-𝕊¹-map-torus :
    map-reindexing-family-of-sets-𝕊¹-map-torus (base-𝕊¹ , base-𝕊¹) ＝
    map-base-reindexing-family-of-sets-𝕊¹-map-torus
  compute-base-map-reindexing-family-of-sets-𝕊¹-map-torus =
    compute-base-section-family-of-sets-torus
      ( λ x → P (pr1 x) → P (F x))
      ( λ x → is-set-function-type (H (F x)))
      ( map-base-reindexing-family-of-sets-𝕊¹-map-torus)
      ( _)
      ( _)

  abstract
    is-equiv-map-reindexing-family-of-sets-𝕊¹-map-torus :
      (x : 𝕊¹ × 𝕊¹) → is-equiv (map-reindexing-family-of-sets-𝕊¹-map-torus x)
    is-equiv-map-reindexing-family-of-sets-𝕊¹-map-torus =
      apply-dependent-universal-property-is-0-connected
        ( base-𝕊¹ , base-𝕊¹)
        ( is-0-connected-product 𝕊¹ 𝕊¹ is-0-connected-𝕊¹ is-0-connected-𝕊¹)
        ( λ x → is-equiv-Prop (map-reindexing-family-of-sets-𝕊¹-map-torus x))
        ( is-equiv-htpy
          ( map-base-reindexing-family-of-sets-𝕊¹-map-torus)
          ( htpy-eq compute-base-map-reindexing-family-of-sets-𝕊¹-map-torus)
          ( is-equiv-tr P (inv (pr1 E))))

  equiv-reindexing-family-of-sets-𝕊¹-map-torus :
    (x : 𝕊¹ × 𝕊¹) → P (pr1 x) ≃ P (F x)
  pr1 (equiv-reindexing-family-of-sets-𝕊¹-map-torus x) =
    map-reindexing-family-of-sets-𝕊¹-map-torus x
  pr2 (equiv-reindexing-family-of-sets-𝕊¹-map-torus x) =
    is-equiv-map-reindexing-family-of-sets-𝕊¹-map-torus x
```
