# Evaluation of functions at points

```agda
module foundation.evaluation-of-functions-at-points where
```

<details><summary>Imports</summary>

```agda
open import foundation.constant-maps
open import foundation.diagonal-maps-of-types
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.precomposition-functions
open import foundation.universal-property-equivalences
open import foundation.universe-levels
```

</details>

## Idea

Consider types `X` and `Z` and a point `x : X`. If the evaluation map

```text
  ev-point' x : (X → Z) → Z
```

is an [equivalence](foundation-core.equivalences.md), then its inverse is the
[diagonal map](foundation.diagonal-maps-of-types.md) `Z → (X → Z)`. Hence every
map `X → Z` is constant, and evaluation at any other point of `X` is an
equivalence as well. The condition is invariant under equivalences of `X`.

## Properties

### If evaluation at a point is an equivalence, then the diagonal map is an equivalence

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Z : UU l2} (x : X)
  (H : is-equiv (ev-point' x {Z}))
  where

  is-equiv-diagonal-exponential-is-equiv-ev-point :
    is-equiv (diagonal-exponential Z X)
  is-equiv-diagonal-exponential-is-equiv-ev-point =
    is-equiv-right-factor
      ( ev-point' x)
      ( diagonal-exponential Z X)
      ( H)
      ( is-equiv-id)
```

### If evaluation at a point is an equivalence, then every map is constant

```agda
  htpy-const-is-equiv-ev-point : (f : X → Z) (y : X) → f x ＝ f y
  htpy-const-is-equiv-ev-point f =
    htpy-eq (is-injective-is-equiv H {const X (f x)} {f} refl)
```

### If evaluation at a point is an equivalence, then evaluation at every point is an equivalence

```agda
  is-equiv-ev-point-is-equiv-ev-point :
    (y : X) → is-equiv (ev-point' y {Z})
  is-equiv-ev-point-is-equiv-ev-point y =
    is-equiv-left-factor
      ( ev-point' y)
      ( diagonal-exponential Z X)
      ( is-equiv-id)
      ( is-equiv-diagonal-exponential-is-equiv-ev-point)
```

### Evaluation at a point is an equivalence if it is at the image of the point under an equivalence

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {Y : UU l2} {Z : UU l3} (e : X ≃ Y) (x : X)
  where

  is-equiv-ev-point-equiv :
    is-equiv (ev-point' (map-equiv e x) {Z}) → is-equiv (ev-point' x {Z})
  is-equiv-ev-point-equiv H =
    is-equiv-left-factor
      ( ev-point' x)
      ( precomp (map-equiv e) Z)
      ( H)
      ( is-equiv-precomp-equiv e Z)
```
