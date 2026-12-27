# Sections of families of power-local types over the pushout of the truncations of the real projective plane and `M(2,3,4)`

```agda
module synthetic-homotopy-theory.sections-families-power-local-types-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda

open import foundation.equivalences
open import foundation.function-types
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import synthetic-homotopy-theory.2-truncation-real-projective-plane
open import synthetic-homotopy-theory.maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4-into-power-local-types
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.simply-connected-cover-universe
```

</details>

## Idea

Let `E₃` be the total space of the family of fibers over the
[pushout of the truncations](synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4.md)
of the real projective plane and `M(2,3,4)`, with base point `b₃`, and let `E₂`
be the total space of the family of fibers of the unit of the
[2-truncation of the real projective plane](synthetic-homotopy-theory.2-truncation-real-projective-plane.md),
with base point `b₂` and the map `j : E₂ → E₃`. Consider a type family `B` over
`E₃`.

- If `B b₃` is
  [`3`-power-local](synthetic-homotopy-theory.power-local-types.md), then
  evaluation at `b₃` is an [equivalence](foundation-core.equivalences.md)
  `((x : E₃) → B x) ≃ B b₃`.
- If `B b₃` is `2`-power-local, then evaluation at `b₂` is an equivalence
  `((x : E₂) → B (j x)) ≃ B b₃`.

Indeed, every map from `E₃` into a [1-type](foundation-core.1-types.md) is
[null-homotopic](foundation.null-homotopic-maps.md), so that `B` and its
restriction along `j` lift to the
[simply connected cover of the universe](synthetic-homotopy-theory.simply-connected-cover-universe.md)
at `B b₃`. This cover is power-local, and evaluation at the base points is an
equivalence on maps into power-local types.

## Properties

### The 1-truncations of the fibers of a family over `E₃` are equal

```agda
module _
  {l : Level}
  (B :
    total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 →
    UU l)
  where

  eq-unit-trunc-family-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
    ( x :
      total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4) →
    unit-trunc {k = one-𝕋} (B x) ＝
    unit-trunc
      ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
  eq-unit-trunc-family-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    x =
    ( contraction-is-null-homotopic-map H x) ∙
    ( inv
      ( contraction-is-null-homotopic-map H
        ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)))
    where
    H : is-null-homotopic-map (unit-trunc {k = one-𝕋} ∘ B)
    H =
      is-null-homotopic-map-is-1-type-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
        ( is-trunc-type-trunc)
        ( unit-trunc ∘ B)
```

### Evaluation at the base point of `E₃` is an equivalence on sections of families of `3`-power-local types

```agda
  abstract
    is-equiv-ev-point-family-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-power-local 3
        ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)) →
      is-equiv
        ( ev-point
          ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          { P = B})
    is-equiv-ev-point-family-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
      L =
      is-equiv-ev-point-lift-simply-connected-cover-universe
        ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( B)
        ( eq-unit-trunc-family-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( is-equiv-ev-point-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
          ( simply-connected-cover-universe
            ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)))
          ( is-power-local-simply-connected-cover-universe 3
            ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
            ( L)))
        ( is-equiv-ev-point-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
          ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( L))
```

### Evaluation at the base point of `E₂` is an equivalence on sections of families of `2`-power-local types that extend to `E₃`

```agda
    is-equiv-ev-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane :
      is-power-local 2
        ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)) →
      is-equiv
        ( ev-point
          ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
          { P =
            B ∘
            map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4})
    is-equiv-ev-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
      L =
      is-equiv-ev-point-lift-simply-connected-cover-universe
        ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( B ∘
          map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( eq-unit-trunc-family-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
          map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( is-equiv-ev-point-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
          ( simply-connected-cover-universe
            ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)))
          ( is-power-local-simply-connected-cover-universe 2
            ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
            ( L)))
        ( is-equiv-ev-point-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
          ( B ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( L))
```
