# The 2-truncation of the real projective plane

```agda
module synthetic-homotopy-theory.2-truncation-real-projective-plane where
```

<details><summary>Imports</summary>

```agda

open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.evaluation-of-functions-at-points
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.truncated-maps
open import foundation.truncated-maps-on-connected-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import synthetic-homotopy-theory.double-cover-real-projective-plane
open import synthetic-homotopy-theory.hopf-fibration
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.real-projective-plane
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

Consider the [2-truncation](foundation.truncations.md) `‖ℝP²‖₂` of the
[real projective plane](synthetic-homotopy-theory.real-projective-plane.md) and
the family of [fibers](foundation-core.fibers-of-maps.md) of its unit
`ℝP² → ‖ℝP²‖₂`. The total space of this family is `ℝP²`.

The composite `S³ → S² → ℝP²` of the
[Hopf map](synthetic-homotopy-theory.hopf-fibration.md) and the
[double cover](synthetic-homotopy-theory.double-cover-real-projective-plane.md)
is a 1-truncated map on a 2-connected type. Hence the fiber of the unit of the
2-truncation at the image of the base point of the
[3-sphere](synthetic-homotopy-theory.spheres.md) is
[equivalent](foundation-core.equivalences.md) to the 3-sphere.

## Definitions

### The 2-truncation of the real projective plane and the family of fibers of its unit

```agda
trunc-2-real-projective-plane : UU lzero
trunc-2-real-projective-plane = type-trunc two-𝕋 real-projective-plane

family-fiber-unit-trunc-2-real-projective-plane :
  trunc-2-real-projective-plane → UU lzero
family-fiber-unit-trunc-2-real-projective-plane = fiber unit-trunc

total-space-family-fiber-unit-trunc-2-real-projective-plane : UU lzero
total-space-family-fiber-unit-trunc-2-real-projective-plane =
  Σ ( trunc-2-real-projective-plane)
    ( family-fiber-unit-trunc-2-real-projective-plane)

equiv-total-family-fiber-unit-trunc-2-real-projective-plane :
  total-space-family-fiber-unit-trunc-2-real-projective-plane ≃
  real-projective-plane
equiv-total-family-fiber-unit-trunc-2-real-projective-plane =
  equiv-total-fiber unit-trunc
```

### The map from the 3-sphere to the real projective plane

```agda
map-sphere-3-real-projective-plane : sphere 3 → real-projective-plane
map-sphere-3-real-projective-plane =
  map-double-cover-real-projective-plane ∘ hopf-map

is-1-truncated-map-map-sphere-3-real-projective-plane :
  is-trunc-map one-𝕋 map-sphere-3-real-projective-plane
is-1-truncated-map-map-sphere-3-real-projective-plane =
  is-trunc-map-comp one-𝕋
    ( map-double-cover-real-projective-plane)
    ( hopf-map)
    ( is-trunc-map-succ-is-trunc-map zero-𝕋
      ( is-0-map-map-double-cover-real-projective-plane))
    ( is-1-truncated-map-hopf-map)
```

### The base point of the 2-truncation of the real projective plane

```agda
point-sphere-3-real-projective-plane : real-projective-plane
point-sphere-3-real-projective-plane =
  map-sphere-3-real-projective-plane (north-sphere 3)

point-trunc-2-real-projective-plane : trunc-2-real-projective-plane
point-trunc-2-real-projective-plane =
  unit-trunc point-sphere-3-real-projective-plane
```

## Properties

### The fiber of the unit of the 2-truncation of the real projective plane at the base point is the 3-sphere

```agda
equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane :
  sphere 3 ≃
  family-fiber-unit-trunc-2-real-projective-plane
    ( point-trunc-2-real-projective-plane)
equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane =
  equiv-fiber-unit-trunc-is-trunc-map-is-connected one-𝕋
    ( map-sphere-3-real-projective-plane)
    ( north-sphere 3)
    ( is-1-truncated-map-map-sphere-3-real-projective-plane)
    ( is-connected-sphere 3)
```

### The base point of the total space of the family of fibers

```agda
point-total-space-family-fiber-unit-trunc-2-real-projective-plane :
  total-space-family-fiber-unit-trunc-2-real-projective-plane
point-total-space-family-fiber-unit-trunc-2-real-projective-plane =
  ( point-trunc-2-real-projective-plane ,
    map-equiv
      ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
      ( north-sphere 3))
```

### Evaluation at the base point of the total space is an equivalence on maps into `2`-power-local types

```agda
module _
  {l : Level} (Z : UU l) (H : is-power-local 2 Z)
  where

  is-equiv-ev-point-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane :
    is-equiv
      ( ev-point'
        ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        { Z})
  is-equiv-ev-point-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane =
    is-equiv-ev-point-equiv
      ( equiv-total-family-fiber-unit-trunc-2-real-projective-plane)
      ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( is-equiv-ev-point-is-equiv-ev-point
        ( point-real-projective-plane)
        ( is-equiv-ev-point-real-projective-plane-is-power-local Z H)
        ( map-equiv
          ( equiv-total-family-fiber-unit-trunc-2-real-projective-plane)
          ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)))
```
