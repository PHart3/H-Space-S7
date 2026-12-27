# Standard pullbacks of pointed maps

```agda
module structured-types.standard-pullbacks-pointed-maps where
```

<details><summary>Imports</summary>

```agda
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.standard-pullbacks
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types
```

</details>

## Idea

The [standard pullback](foundation.standard-pullbacks.md) of two
[pointed maps](structured-types.pointed-maps.md) `f : A →∗ X` and `g : B →∗ X`
is a [pointed type](structured-types.pointed-types.md): its base point consists
of the base points of `A` and `B`, and the identification `f * ＝ * ＝ g *`. The
two projections are pointed maps.

## Definitions

```agda
module _
  {l1 l2 l3 : Level}
  {A : Pointed-Type l1} {B : Pointed-Type l2} {X : Pointed-Type l3}
  (f : A →∗ X) (g : B →∗ X)
  where

  type-standard-pullback-pointed-map : UU (l1 ⊔ l2 ⊔ l3)
  type-standard-pullback-pointed-map =
    standard-pullback (map-pointed-map f) (map-pointed-map g)

  point-standard-pullback-pointed-map : type-standard-pullback-pointed-map
  pr1 point-standard-pullback-pointed-map = point-Pointed-Type A
  pr1 (pr2 point-standard-pullback-pointed-map) = point-Pointed-Type B
  pr2 (pr2 point-standard-pullback-pointed-map) =
    preserves-point-pointed-map f ∙ inv (preserves-point-pointed-map g)

  standard-pullback-pointed-map : Pointed-Type (l1 ⊔ l2 ⊔ l3)
  pr1 standard-pullback-pointed-map = type-standard-pullback-pointed-map
  pr2 standard-pullback-pointed-map = point-standard-pullback-pointed-map

  vertical-pointed-map-standard-pullback-pointed-map :
    standard-pullback-pointed-map →∗ A
  pr1 vertical-pointed-map-standard-pullback-pointed-map =
    vertical-map-standard-pullback
  pr2 vertical-pointed-map-standard-pullback-pointed-map = refl

  horizontal-pointed-map-standard-pullback-pointed-map :
    standard-pullback-pointed-map →∗ B
  pr1 horizontal-pointed-map-standard-pullback-pointed-map =
    horizontal-map-standard-pullback
  pr2 horizontal-pointed-map-standard-pullback-pointed-map = refl
```
