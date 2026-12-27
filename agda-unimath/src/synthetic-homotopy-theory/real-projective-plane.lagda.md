# The real projective plane

```agda
module synthetic-homotopy-theory.real-projective-plane where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.0-connected-types
open import foundation.connected-types
open import foundation.diagonal-maps-of-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.identity-types
open import foundation.propositions
open import foundation.sets
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cofibers-of-maps
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.power-maps-circle
```

</details>

## Idea

The
{{#concept "real projective plane" WD="real projective plane" WDID=Q732113 Agda=real-projective-plane}}
`ℝP²` is the [cofiber](synthetic-homotopy-theory.cofibers-of-maps.md) of the
[degree two map](synthetic-homotopy-theory.power-maps-circle.md) of the
[circle](synthetic-homotopy-theory.circle.md).

## Definitions

### The real projective plane

```agda
real-projective-plane : UU lzero
real-projective-plane = cofiber (power-int-𝕊¹ (int-ℕ 2))

inl-real-projective-plane : 𝕊¹ → real-projective-plane
inl-real-projective-plane = inl-cofiber (power-int-𝕊¹ (int-ℕ 2))

point-real-projective-plane : real-projective-plane
point-real-projective-plane = point-cofiber (power-int-𝕊¹ (int-ℕ 2))
```

## Properties

### Evaluation at the point of the real projective plane is an equivalence on maps into `2`-local types

```agda
module _
  {l : Level} (Z : UU l) (H : is-power-local 2 Z)
  where

  is-equiv-ev-point-real-projective-plane-is-power-local :
    is-equiv (ev-point-cofiber (power-int-𝕊¹ (int-ℕ 2)) Z)
  is-equiv-ev-point-real-projective-plane-is-power-local =
    is-equiv-ev-point-cofiber-is-local
      ( power-int-𝕊¹ (int-ℕ 2))
      ( Z)
      ( is-local-power-𝕊¹-is-power-local 2 Z H)
```

### The real projective plane is 0-connected

Indeed, every set is `2`-local, so every map from the real projective plane
into a set is constant.

```agda
is-0-connected-real-projective-plane : is-0-connected real-projective-plane
is-0-connected-real-projective-plane =
  is-connected-is-equiv-diagonal-exponential
    ( λ Z →
      is-equiv-right-factor
        ( ev-point-cofiber (power-int-𝕊¹ (int-ℕ 2)) (type-Set Z))
        ( diagonal-exponential (type-Set Z) real-projective-plane)
        ( is-equiv-ev-point-real-projective-plane-is-power-local
          ( type-Set Z)
          ( λ z →
            is-equiv-is-contr _
              ( is-proof-irrelevant-is-prop (is-set-type-Set Z z z) refl)
              ( is-proof-irrelevant-is-prop (is-set-type-Set Z z z) refl)))
        ( is-equiv-id))
```
