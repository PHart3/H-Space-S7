# The simply connected cover of the universe

```agda
module synthetic-homotopy-theory.simply-connected-cover-universe where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.0-maps
open import foundation.action-on-identifications-functions
open import foundation.connected-maps
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.embeddings
open import foundation.equivalences
open import foundation.evaluation-of-functions-at-points
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.fibers-of-maps
open import foundation.identity-types
open import foundation.propositional-maps
open import foundation.transport-along-identifications
open import foundation.truncated-maps
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.univalence
open import foundation.universe-levels

open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.power-local-types
```

</details>

## Idea

The
{{#concept "simply connected cover" Disambiguation="of the universe at a type" Agda=simply-connected-cover-universe}}
of the universe `𝒰` at a type `Y : 𝒰` is the
[fiber](foundation-core.fibers-of-maps.md) of the unit `𝒰 → ║𝒰║₁` of the
[1-truncation](foundation.truncations.md) at `Y`. It is the type of types `X`
equipped with an identification `|X|₁ ＝ |Y|₁`. It is
[1-connected](foundation.connected-types.md), and its projection to `𝒰` is a
[0-truncated map](foundation-core.truncated-maps.md). Hence its double loop
spaces are those of the universe.

If `Y` is
[`m`-local](synthetic-homotopy-theory.power-local-types.md), then so is the
simply connected cover of the universe at `Y`. Indeed, by
[univalence](foundation.univalence.md) the type `Y ＝ Y` embeds into the
`m`-local type `Y → Y`, so the power map `α ↦ αᵐ` is an equivalence on the
double loop space of the universe at `Y`.

## Definitions

```agda
module _
  {l : Level} (Y : UU l)
  where

  simply-connected-cover-universe : UU (lsuc l)
  simply-connected-cover-universe =
    fiber (unit-trunc {k = one-𝕋} {A = UU l}) (unit-trunc Y)

  point-simply-connected-cover-universe : simply-connected-cover-universe
  point-simply-connected-cover-universe = (Y , refl)

  type-simply-connected-cover-universe :
    simply-connected-cover-universe → UU l
  type-simply-connected-cover-universe = pr1
```

## Properties

### The simply connected cover of the universe is 1-connected

```agda
module _
  {l : Level} (Y : UU l)
  where

  is-1-connected-simply-connected-cover-universe :
    is-connected one-𝕋 (simply-connected-cover-universe Y)
  is-1-connected-simply-connected-cover-universe =
    is-connected-map-unit-trunc one-𝕋 (unit-trunc Y)

  is-0-connected-simply-connected-cover-universe :
    is-0-connected (simply-connected-cover-universe Y)
  is-0-connected-simply-connected-cover-universe =
    is-connected-is-connected-succ-𝕋 zero-𝕋
      ( is-1-connected-simply-connected-cover-universe)

  is-0-connected-Ω-simply-connected-cover-universe :
    is-0-connected
      ( type-Ω
        ( simply-connected-cover-universe Y ,
          point-simply-connected-cover-universe Y))
  is-0-connected-Ω-simply-connected-cover-universe =
    is-connected-eq-is-connected
      ( is-1-connected-simply-connected-cover-universe)
```

### The projection of the simply connected cover of the universe is an embedding on identity types

```agda
module _
  {l : Level} (Y : UU l)
  where

  is-0-map-type-simply-connected-cover-universe :
    is-0-map (type-simply-connected-cover-universe Y)
  is-0-map-type-simply-connected-cover-universe =
    is-trunc-map-pr1 zero-𝕋
      ( λ X → is-trunc-type-trunc (unit-trunc X) (unit-trunc Y))

  is-emb-ap-type-simply-connected-cover-universe :
    (x y : simply-connected-cover-universe Y) →
    is-emb (ap (type-simply-connected-cover-universe Y) {x} {y})
  is-emb-ap-type-simply-connected-cover-universe x y =
    is-emb-is-prop-map
      ( is-trunc-map-ap-is-trunc-map-succ neg-one-𝕋
        ( type-simply-connected-cover-universe Y)
        ( is-0-map-type-simply-connected-cover-universe)
        ( x)
        ( y))
```

### The identity types of the universe at power-local types are power-local

```agda
is-power-local-Id-universe :
  (m : ℕ) {l : Level} (Y : UU l) →
  is-power-local m Y → is-power-local m (Y ＝ Y)
is-power-local-Id-universe m Y H =
  is-power-local-equiv m
    ( equiv-univalence)
    ( is-power-local-is-emb m
      ( map-equiv)
      ( is-emb-map-equiv)
      ( is-power-local-function-type m Y H))
```

### The simply connected cover of the universe at a power-local type is power-local

```agda
module _
  (m : ℕ) {l : Level} (Y : UU l) (H : is-power-local m Y)
  where

  is-power-local-simply-connected-cover-universe :
    is-power-local m (simply-connected-cover-universe Y)
  is-power-local-simply-connected-cover-universe =
    is-power-local-is-equiv-power-nat-Ω²-is-0-connected-Ω m
      ( is-0-connected-simply-connected-cover-universe Y)
      ( point-simply-connected-cover-universe Y)
      ( is-0-connected-Ω-simply-connected-cover-universe Y)
      ( is-equiv-power-nat-Ω-is-equiv-ap m
        ( ap (type-simply-connected-cover-universe Y))
        ( refl)
        ( is-emb-ap-type-simply-connected-cover-universe Y
          ( point-simply-connected-cover-universe Y)
          ( point-simply-connected-cover-universe Y)
          ( refl)
          ( refl))
        ( is-power-local-Id-universe m Y H refl))
```

### Evaluation of sections of a family that lifts to the simply connected cover of the universe

Consider a family `B` over a type `X` with a point `x₀`, such that the map
`x ↦ |B x|₁` is constant. Then `B` lifts to the simply connected cover of the
universe at `B x₀`. If evaluation at `x₀` is an equivalence on maps from `X`
into this cover, then `B` is a constant family. Hence, if evaluation at `x₀` is
also an equivalence on maps `X → B x₀`, then evaluation at `x₀` is an
equivalence on sections of `B`.

```agda
module _
  {l1 l2 : Level} {X : UU l1} (x₀ : X) (B : X → UU l2)
  (h : (x : X) → unit-trunc {k = one-𝕋} (B x) ＝ unit-trunc (B x₀))
  (K : is-equiv (ev-point' x₀ {simply-connected-cover-universe (B x₀)}))
  (L : is-equiv (ev-point' x₀ {B x₀}))
  where

  eq-fiber-lift-simply-connected-cover-universe : (x : X) → B x₀ ＝ B x
  eq-fiber-lift-simply-connected-cover-universe x =
    ap
      ( type-simply-connected-cover-universe (B x₀))
      ( htpy-const-is-equiv-ev-point x₀ K (λ y → (B y , h y)) x)

  abstract
    is-equiv-ev-point-lift-simply-connected-cover-universe :
      is-equiv (ev-point x₀ {P = B})
    is-equiv-ev-point-lift-simply-connected-cover-universe =
      tr
        ( λ D → is-equiv (ev-point x₀ {P = D}))
        ( eq-htpy eq-fiber-lift-simply-connected-cover-universe)
        ( L)
```
