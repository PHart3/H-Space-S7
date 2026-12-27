# Maps from the total space over the pushout of the truncations of the real projective plane and `M(2,3,4)` into `3`-power-local types

```agda
module synthetic-homotopy-theory.maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4-into-power-local-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.propositional-truncations
open import foundation.truncation-levels
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.multiples-of-elements-abelian-groups

open import synthetic-homotopy-theory.cohomology-pushout-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.null-homotopic-maps-into-power-local-types
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.projectivity-of-pushout-real-projective-plane-finite-seifert-type-2-3-4-for-connected-types
open import synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
```

</details>

## Idea

Let `E₃` be the total space of the family of fibers over the
[pushout of the truncations](synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4.md)
of the real projective plane and `M(2,3,4)`. For every
[`3`-power-local type](synthetic-homotopy-theory.power-local-types.md) `Z`,
evaluation at the base point of `E₃` is an
[equivalence](foundation-core.equivalences.md)

```text
  (E₃ → Z) ≃ Z.
```

This is an instance of the theorem on
[null-homotopic maps into power-local types](synthetic-homotopy-theory.null-homotopic-maps-into-power-local-types.md):
maps from `E₃` into [1-types](foundation-core.1-types.md) are
[null-homotopic](foundation.null-homotopic-maps.md), the
[cohomology groups](synthetic-homotopy-theory.cohomology-pushout-real-projective-plane-finite-seifert-type-2-3-4.md)
`H²(E₃ ; A)`, `H³(E₃ ; A)` and `H⁴(E₃ ; A)` are trivial if multiplication by `3`
on `A` is an equivalence, and `E₃` is
[projective for `3`-connected types](synthetic-homotopy-theory.projectivity-of-pushout-real-projective-plane-finite-seifert-type-2-3-4-for-connected-types.md).

## Properties

### Maps from `E₃` into 1-types are null-homotopic

```agda
module _
  {l : Level} {D : UU l} (T : is-1-type D)
  (φ :
    total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 →
    D)
  where

  is-null-homotopic-map-is-1-type-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
    is-null-homotopic-map φ
  is-null-homotopic-map-is-1-type-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
    ( center-is-null-homotopic-map H ,
      λ y →
      ( ap
        ( φ)
        ( inv
          ( is-section-map-inv-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
            ( y)))) ∙
      ( contraction-is-null-homotopic-map H
        ( map-inv-equiv
          ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          ( y))))
    where
    H :
      is-null-homotopic-map
        ( φ ∘
          map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
    H =
      is-null-homotopic-map-is-1-type-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        ( T)
        ( φ ∘
          map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
```

### The cohomology groups `Hᵏ⁺²(E₃ ; A)` are trivial for `k < 3` if multiplication by `3` on `A` is an equivalence

```agda
is-contr-cohomology-Ab-succ-succ-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  {l : Level} (k : ℕ) → leq-ℕ (succ-ℕ k) 3 →
  (A : Ab l) → is-equiv (multiple-Ab A 3) →
  is-contr
    ( type-cohomology-Ab
      ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( A)
      ( succ-ℕ (succ-ℕ k)))
is-contr-cohomology-Ab-succ-succ-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
  zero-ℕ p A H =
  is-contr-cohomology-Ab-two-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( A)
is-contr-cohomology-Ab-succ-succ-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
  (succ-ℕ zero-ℕ) p A H =
  is-contr-cohomology-Ab-three-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( A)
    ( H)
is-contr-cohomology-Ab-succ-succ-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
  (succ-ℕ (succ-ℕ zero-ℕ)) p A H =
  is-contr-cohomology-Ab-four-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( A)
    ( H)
```

### Evaluation at the base point of `E₃` is an equivalence on maps into `3`-power-local types

```agda
module _
  {l : Level} (Z : UU l) (L : is-power-local 3 Z)
  where

  abstract
    is-equiv-ev-point-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-equiv
        ( ev-point'
          ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          { Z})
    is-equiv-ev-point-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-equiv-ev-point-is-power-local 3 3
        ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( λ W T g →
          unit-trunc-Prop
            ( is-null-homotopic-map-is-1-type-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
              ( T)
              ( g)))
        ( is-contr-cohomology-Ab-succ-succ-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( is-projective-connected-types-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
          ( l)
          ( neg-two-𝕋))
        ( Z)
        ( L)
```
