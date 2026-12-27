# Pointed maps out of connected types

```agda
module synthetic-homotopy-theory.pointed-maps-connected-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.connected-maps
open import foundation.connected-types
open import foundation.constant-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.precomposition-dependent-functions
open import foundation.sets
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.unit-type
open import foundation.universal-property-unit-type
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types
```

</details>

## Idea

Consider a [pointed type](structured-types.pointed-types.md) `A` that is
`k+1`-[connected](foundation.connected-types.md) and a pointed type `B` that is
`k+2`-[truncated](foundation-core.truncated-types.md). Then the type of
[pointed maps](structured-types.pointed-maps.md) `A →∗ B` is a
[set](foundation-core.sets.md). Indeed, the inclusion of the base point of `A`
is a `k`-[connected map](foundation.connected-maps.md), so precomposition by it
is a `0`-truncated map on functions into `B`, and the type of pointed maps is
its fiber at the base point of `B`.

## Properties

### The inclusion of a point of a `k+1`-connected type is a `k`-connected map

```agda
module _
  {l : Level} (k : 𝕋) {A : UU l} (H : is-connected (succ-𝕋 k) A) (a : A)
  where

  is-connected-map-point-is-connected : is-connected-map k (point a)
  is-connected-map-point-is-connected x =
    is-connected-equiv
      ( compute-fiber-point a x)
      ( is-connected-eq-is-connected H)
```

### Pointed maps from a `k+1`-connected type into a `k+2`-truncated type form a set

```agda
module _
  {l1 l2 : Level} (k : 𝕋) (A : Pointed-Type l1) (B : Pointed-Type l2)
  (H : is-connected (succ-𝕋 k) (type-Pointed-Type A))
  (K : is-trunc (succ-𝕋 (succ-𝕋 k)) (type-Pointed-Type B))
  where

  abstract
    is-set-pointed-map-is-connected-is-trunc : is-set (A →∗ B)
    is-set-pointed-map-is-connected-is-trunc =
      is-set-equiv
        ( fiber
          ( precomp-Π
            ( point (point-Pointed-Type A))
            ( λ _ → type-Pointed-Type B))
          ( point (point-Pointed-Type B)))
        ( equiv-tot
          ( λ f →
            inv-equiv
              ( equiv-ap
                ( equiv-universal-property-unit (type-Pointed-Type B))
                ( f ∘ point (point-Pointed-Type A))
                ( point (point-Pointed-Type B)))))
        ( is-trunc-map-precomp-Π-is-connected-map k zero-𝕋
          ( is-connected-map-point-is-connected k H (point-Pointed-Type A))
          ( λ _ → (type-Pointed-Type B , K))
          ( point (point-Pointed-Type B)))
```
