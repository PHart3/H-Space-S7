# Truncations of power-local types

```agda
module synthetic-homotopy-theory.truncations-of-power-local-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.action-on-identifications-units-of-truncations
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositions
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

The [truncations](foundation.truncations.md) of a
[power-local type](synthetic-homotopy-theory.power-local-types.md) are
power-local. Indeed, the type of loops of `║Z║ₖ₊₁` at the image of a point `z`
is the `k`-truncation of the type of loops of `Z` at `z`, and under this
equivalence the power map `ω ↦ ωᵐ` of `║Z║ₖ₊₁` is the truncation of the power
map of `Z`.

## Properties

### The power maps of truncations are truncations of power maps

```agda
module _
  (m : ℕ) {l : Level} (k : 𝕋) {Z : UU l} (z : Z)
  where

  abstract
    coherence-square-power-nat-Ω-map-effectiveness-trunc :
      ( power-nat-Ω m (type-trunc (succ-𝕋 k) Z , unit-trunc z) ∘
        map-effectiveness-trunc k z z) ~
      ( map-effectiveness-trunc k z z ∘ map-trunc k (power-nat-Ω m (Z , z)))
    coherence-square-power-nat-Ω-map-effectiveness-trunc =
      function-dependent-universal-property-trunc
        ( λ t →
          Id-Truncated-Type'
            ( Id-Truncated-Type
              ( trunc (succ-𝕋 k) Z)
              ( unit-trunc z)
              ( unit-trunc z))
            ( power-nat-Ω m
              ( type-trunc (succ-𝕋 k) Z , unit-trunc z)
              ( map-effectiveness-trunc k z z t))
            ( map-effectiveness-trunc k z z
              ( map-trunc k (power-nat-Ω m (Z , z)) t)))
        ( λ ω →
          ( ap
            ( power-nat-Ω m (type-trunc (succ-𝕋 k) Z , unit-trunc z))
            ( compute-map-effectiveness-trunc k z ω)) ∙
          ( inv
            ( map-power-nat-Ω m
              { A = (Z , z)}
              { B = (type-trunc (succ-𝕋 k) Z , unit-trunc z)}
              ( unit-trunc , refl)
              ( ω))) ∙
          ( inv
            ( compute-map-effectiveness-trunc k z
              ( power-nat-Ω m (Z , z) ω))) ∙
          ( inv
            ( ap
              ( map-effectiveness-trunc k z z)
              ( naturality-unit-trunc k (power-nat-Ω m (Z , z)) ω))))
```

### Truncations of power-local types are power-local

```agda
module _
  (m : ℕ) {l : Level} (k : 𝕋) {Z : UU l} (H : is-power-local m Z)
  where

  abstract
    is-power-local-type-trunc-succ :
      is-power-local m (type-trunc (succ-𝕋 k) Z)
    is-power-local-type-trunc-succ =
      function-dependent-universal-property-trunc
        ( λ w →
          truncated-type-Prop k
            ( is-equiv-Prop
              ( power-nat-Ω m (type-trunc (succ-𝕋 k) Z , w))))
        ( λ z →
          is-equiv-left-factor
            ( power-nat-Ω m (type-trunc (succ-𝕋 k) Z , unit-trunc z))
            ( map-effectiveness-trunc k z z)
            ( is-equiv-htpy
              ( map-effectiveness-trunc k z z ∘
                map-trunc k (power-nat-Ω m (Z , z)))
              ( coherence-square-power-nat-Ω-map-effectiveness-trunc m k z)
              ( is-equiv-comp
                ( map-effectiveness-trunc k z z)
                ( map-trunc k (power-nat-Ω m (Z , z)))
                ( is-equiv-map-equiv-trunc k (power-nat-Ω m (Z , z) , H z))
                ( is-equiv-map-equiv (effectiveness-trunc k z z))))
            ( is-equiv-map-equiv (effectiveness-trunc k z z)))
```
