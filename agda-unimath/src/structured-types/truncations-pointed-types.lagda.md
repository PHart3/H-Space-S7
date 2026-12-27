# Truncations of pointed types

```agda
module structured-types.truncations-pointed-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.functoriality-dependent-pair-types
open import foundation.identity-types
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types
open import structured-types.precomposition-pointed-maps
```

</details>

## Idea

The [`k`-truncation](foundation.truncations.md) of a
[pointed type](structured-types.pointed-types.md) `A` is pointed by the image
of the base point, and its unit is a
[pointed map](structured-types.pointed-maps.md). For every pointed
`k`-truncated type `B`, precomposition by the unit is an
[equivalence](foundation-core.equivalences.md)

```text
  (‖A‖ₖ →∗ B) ≃ (A →∗ B).
```

## Definitions

```agda
module _
  {l : Level} (k : 𝕋) (A : Pointed-Type l)
  where

  trunc-Pointed-Type : Pointed-Type l
  pr1 trunc-Pointed-Type = type-trunc k (type-Pointed-Type A)
  pr2 trunc-Pointed-Type = unit-trunc (point-Pointed-Type A)

  unit-pointed-map-trunc-Pointed-Type : A →∗ trunc-Pointed-Type
  pr1 unit-pointed-map-trunc-Pointed-Type = unit-trunc
  pr2 unit-pointed-map-trunc-Pointed-Type = refl
```

## Properties

### The universal property of the truncation of a pointed type

```agda
module _
  {l1 l2 : Level} (k : 𝕋) (A : Pointed-Type l1) (B : Pointed-Type l2)
  (H : is-trunc k (type-Pointed-Type B))
  where

  abstract
    is-equiv-precomp-unit-pointed-map-trunc-Pointed-Type :
      is-equiv
        ( precomp-pointed-map (unit-pointed-map-trunc-Pointed-Type k A) B)
    is-equiv-precomp-unit-pointed-map-trunc-Pointed-Type =
      is-equiv-map-Σ
        ( λ g → g (point-Pointed-Type A) ＝ point-Pointed-Type B)
        ( is-truncation-trunc (type-Pointed-Type B , H))
        ( λ f → is-equiv-id)

  equiv-precomp-unit-pointed-map-trunc-Pointed-Type :
    (trunc-Pointed-Type k A →∗ B) ≃ (A →∗ B)
  pr1 equiv-precomp-unit-pointed-map-trunc-Pointed-Type =
    precomp-pointed-map (unit-pointed-map-trunc-Pointed-Type k A) B
  pr2 equiv-precomp-unit-pointed-map-trunc-Pointed-Type =
    is-equiv-precomp-unit-pointed-map-trunc-Pointed-Type
```
