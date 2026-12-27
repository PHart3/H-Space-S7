# Power maps of the circle

```agda
module synthetic-homotopy-theory.power-maps-circle where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.universe-levels

open import structured-types.pointed-maps

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

For every [integer](elementary-number-theory.integers.md) `k`, the
{{#concept "power map" Disambiguation="of the circle" Agda=power-int-𝕊¹}}
`z ↦ zᵏ` of the [circle](synthetic-homotopy-theory.circle.md) is the map
`𝕊¹ → 𝕊¹` that sends the base point to the base point and the loop to its
`k`-th [power](synthetic-homotopy-theory.powers-of-loops.md). It is also called
the map of degree `k`.

Combining two power maps with the
[multiplication of the circle](synthetic-homotopy-theory.multiplication-circle.md)
gives the maps `[s , n] : 𝕊¹ × 𝕊¹ → 𝕊¹` from the torus to the circle that send
`(u , t)` to `uˢ tⁿ`.

## Definitions

### The power maps of the circle

```agda
module _
  (k : ℤ)
  where

  power-int-𝕊¹ : 𝕊¹ → 𝕊¹
  power-int-𝕊¹ =
    map-apply-universal-property-𝕊¹
      ( base-𝕊¹)
      ( power-int-Ω k 𝕊¹-Pointed-Type loop-𝕊¹)

  compute-base-power-int-𝕊¹ : power-int-𝕊¹ base-𝕊¹ ＝ base-𝕊¹
  compute-base-power-int-𝕊¹ =
    base-universal-property-𝕊¹
      ( base-𝕊¹)
      ( power-int-Ω k 𝕊¹-Pointed-Type loop-𝕊¹)

  compute-loop-power-int-𝕊¹ :
    ap power-int-𝕊¹ loop-𝕊¹ ∙ compute-base-power-int-𝕊¹ ＝
    compute-base-power-int-𝕊¹ ∙ power-int-Ω k 𝕊¹-Pointed-Type loop-𝕊¹
  compute-loop-power-int-𝕊¹ =
    loop-universal-property-𝕊¹
      ( base-𝕊¹)
      ( power-int-Ω k 𝕊¹-Pointed-Type loop-𝕊¹)

  pointed-map-power-int-𝕊¹ : 𝕊¹-Pointed-Type →∗ 𝕊¹-Pointed-Type
  pointed-map-power-int-𝕊¹ = (power-int-𝕊¹ , compute-base-power-int-𝕊¹)
```

### The maps from the torus to the circle

```agda
map-torus-𝕊¹ : ℤ → ℤ → 𝕊¹ × 𝕊¹ → 𝕊¹
map-torus-𝕊¹ s n (u , t) = mul-𝕊¹ (power-int-𝕊¹ s u) (power-int-𝕊¹ n t)
```

The map `[1 , n]` is also given by the simpler formula `(u , t) ↦ u tⁿ`.

```agda
unit-map-torus-𝕊¹ : ℤ → 𝕊¹ × 𝕊¹ → 𝕊¹
unit-map-torus-𝕊¹ n (u , t) = mul-𝕊¹ u (power-int-𝕊¹ n t)
```

## Properties

### The power maps of the circle send the loop to its power

```agda
compute-conjugation-coherence-square-Ω :
  {l : Level} {X : UU l} {x y : X} (p : x ＝ y) (q : x ＝ x) (r : y ＝ y) →
  q ∙ p ＝ p ∙ r → tr-type-Ω p q ＝ r
compute-conjugation-coherence-square-Ω refl q r α = inv right-unit ∙ α

compute-map-Ω-power-int-𝕊¹ :
  (k : ℤ) →
  map-Ω (pointed-map-power-int-𝕊¹ k) loop-𝕊¹ ＝
  power-int-Ω k 𝕊¹-Pointed-Type loop-𝕊¹
compute-map-Ω-power-int-𝕊¹ k =
  compute-conjugation-coherence-square-Ω
    ( compute-base-power-int-𝕊¹ k)
    ( ap (power-int-𝕊¹ k) loop-𝕊¹)
    ( power-int-Ω k 𝕊¹-Pointed-Type loop-𝕊¹)
    ( compute-loop-power-int-𝕊¹ k)
```
