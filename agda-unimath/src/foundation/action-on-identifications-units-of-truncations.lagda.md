# The action on identifications of the units of truncations

```agda
module foundation.action-on-identifications-units-of-truncations where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.connected-maps
open import foundation.equivalences
open import foundation.identity-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels
```

</details>

## Idea

The
[action on identifications](foundation.action-on-identifications-functions.md)
of the unit `η : A → ║A║ₖ₊₁` of the
`k+1`-[truncation](foundation.truncations.md) of a type `A` is the composite of
the unit of the `k`-truncation and the equivalence

```text
  ║a ＝ x║ₖ ≃ (η a ＝ η x).
```

In particular, it is a `k`-[connected map](foundation.connected-maps.md).

## Properties

### The action on identifications of the unit of a truncation is the composite of a unit and the effectiveness equivalence

```agda
module _
  {l : Level} (k : 𝕋) {A : UU l} (a : A)
  where

  compute-map-effectiveness-trunc :
    {x : A} (p : a ＝ x) →
    map-effectiveness-trunc k a x (unit-trunc p) ＝ ap unit-trunc p
  compute-map-effectiveness-trunc refl = refl-effectiveness-trunc k a
```

### The action on identifications of the unit of the `k+1`-truncation is `k`-connected

```agda
module _
  {l : Level} (k : 𝕋) {A : UU l} (a x : A)
  where

  abstract
    is-connected-map-ap-unit-trunc :
      is-connected-map k (ap (unit-trunc {k = succ-𝕋 k}) {a} {x})
    is-connected-map-ap-unit-trunc =
      is-connected-map-htpy' k
        ( compute-map-effectiveness-trunc k a)
        ( is-connected-map-comp k
          ( is-connected-map-is-equiv
            ( is-equiv-map-equiv (effectiveness-trunc k a x)))
          ( is-connected-map-unit-trunc k))
```
