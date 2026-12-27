# Fillings of three-sheeted covers of the circle

```agda
module synthetic-homotopy-theory.fillings-three-sheeted-covers-circle where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import structured-types.pointed-types

open import synthetic-homotopy-theory.boundary-circles-three-sheeted-covers-bouquets-of-two-circles
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.three-sheeted-covers-circle
open import synthetic-homotopy-theory.total-spaces-reindexing-families-of-sets-circle-along-torus-maps

open import univalent-combinatorics.permutations-standard-3-element-type
open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

Let `P` be a
[three-sheeted cover](synthetic-homotopy-theory.three-sheeted-covers-circle.md)
of the [circle](synthetic-homotopy-theory.circle.md) whose fibers are
[sets](foundation-core.sets.md), and let `[s , n] : 𝕊¹ × 𝕊¹ → 𝕊¹` be a
[map from the torus to the circle](synthetic-homotopy-theory.power-maps-circle.md)
such that the `s`-th power of the monodromy of `P` is the monodromy and its
`n`-th power is the identity. Then `P` can be
[reindexed](synthetic-homotopy-theory.total-spaces-reindexing-families-of-sets-circle-along-torus-maps.md)
along `[s , n]`, which gives a map `Σ (𝕊¹ × 𝕊¹) (P ∘ pr1) → Σ 𝕊¹ P`. On a circle
of `Σ 𝕊¹ P` that covers the circle with degree `ℓ`, this map is the map
`[s , n/ℓ]` from the torus to the circle. We prove this for the five cases
that occur in the three-sheeted cover of the finite Seifert type `M(2,3,4)`:

| monodromy | `[s , n]`  | `ℓ` | `[s , n/ℓ]` |
| --------- | ---------- | --- | ----------- |
| `(0 1)`   | `[1 , 2]`  | 2   | `[1 , 1]`   |
| `(0 1)`   | `[1 , 2]`  | 1   | `[1 , 2]`   |
| `(0 2 1)` | `[1 , 3]`  | 3   | `[1 , 1]`   |
| `(0 1)`   | `[-3 , 4]` | 1   | `[-3 , 4]`  |
| `(0 1)`   | `[-3 , 4]` | 2   | `[-3 , 2]`  |

## Lemmas

### The pair of loops of the maps `[1 , n]` from the torus to the circle

```agda
Eq-pair-of-loops-unit-map-torus-𝕊¹ :
  (n : ℤ) →
  Eq-pair-of-loops-map-torus
    ( unit-map-torus-𝕊¹ n)
    ( base-𝕊¹)
    ( loop-𝕊¹)
    ( power-int-Ω n 𝕊¹-Pointed-Type loop-𝕊¹)
pr1 (Eq-pair-of-loops-unit-map-torus-𝕊¹ n) = compute-base-unit-map-torus-𝕊¹ n
pr1 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ n)) =
  ( inv (nat-htpy (compute-left-circle-unit-map-torus-𝕊¹ n) loop-𝕊¹)) ∙
  ( ap (compute-base-unit-map-torus-𝕊¹ n ∙_) (ap-id loop-𝕊¹))
pr2 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ n)) =
  compute-loop-right-circle-unit-map-torus-𝕊¹ n
```

### The power `ω⁻³` of a loop

```agda
module _
  {l : Level} (A : Pointed-Type l) (ω : type-Ω A)
  where

  right-inverse-law-power-int-neg-three-Ω :
    power-int-Ω (one-ℤ -ℤ int-ℕ 4) A ω ∙ ((ω ∙ ω) ∙ ω) ＝ refl
  right-inverse-law-power-int-neg-three-Ω =
    inv (power-int-add-Ω A ω (int-ℕ 3) (one-ℤ -ℤ int-ℕ 4))
```

### Lemmas on identifications

```agda
module _
  {l : Level} {Z : UU l}
  where

  eq-inv-right-inverse-Id :
    {x y : Z} (p : x ＝ y) (q : y ＝ x) → p ∙ q ＝ refl → p ＝ inv q
  eq-inv-right-inverse-Id p refl α = inv right-unit ∙ α

  coherence-square-inv-loops-Id :
    {x y : Z} (u : x ＝ x) (q : x ＝ y) (v : y ＝ y) →
    u ∙ q ＝ q ∙ v → inv u ∙ q ＝ q ∙ inv v
  coherence-square-inv-loops-Id u refl v α =
    right-unit ∙ ap inv (inv right-unit ∙ α)

  assoc-concat-three-squares-Id :
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : Z}
    (p₁ : x₀ ＝ x₁) (p₂ : x₁ ＝ x₂) (p₃ : x₂ ＝ x₃)
    (p₄ : x₃ ＝ x₄) (p₅ : x₄ ＝ x₅) (p₆ : x₅ ＝ x₆) →
    ((p₁ ∙ p₂) ∙ (p₃ ∙ p₄)) ∙ (p₅ ∙ p₆) ＝
    ((p₁ ∙ p₂) ∙ p₃) ∙ ((p₄ ∙ p₅) ∙ p₆)
  assoc-concat-three-squares-Id refl refl refl refl refl refl = refl

  assoc-concat-two-squares-Id :
    {x₀ x₁ x₂ x₃ x₄ : Z}
    (p₁ : x₀ ＝ x₁) (p₂ : x₁ ＝ x₂) (p₃ : x₂ ＝ x₃) (p₄ : x₃ ＝ x₄) →
    (p₁ ∙ p₂) ∙ (p₃ ∙ p₄) ＝ ((p₁ ∙ p₂) ∙ p₃) ∙ p₄
  assoc-concat-two-squares-Id refl refl refl refl = refl
```

### Maps of the circle with the free loop of the identity map

```agda
module _
  (ψ : 𝕊¹ → 𝕊¹) (E : has-free-loop-map-𝕊¹ ψ (base-𝕊¹ , loop-𝕊¹))
  where

  htpy-id-has-free-loop-map-𝕊¹ : ψ ~ id
  htpy-id-has-free-loop-map-𝕊¹ =
    htpy-has-free-loop-map-𝕊¹ ψ id
      ( base-𝕊¹ , loop-𝕊¹)
      ( E)
      ( refl , right-unit ∙ ap-id loop-𝕊¹)

  compute-base-htpy-id-has-free-loop-map-𝕊¹ :
    htpy-id-has-free-loop-map-𝕊¹ base-𝕊¹ ＝ pr1 E
  compute-base-htpy-id-has-free-loop-map-𝕊¹ =
    ( compute-base-htpy-has-free-loop-map-𝕊¹ ψ id
      ( base-𝕊¹ , loop-𝕊¹)
      ( E)
      ( refl , right-unit ∙ ap-id loop-𝕊¹)) ∙
    ( right-unit)

  coherence-square-ap-has-free-loop-id-map-𝕊¹ :
    (ω : base-𝕊¹ ＝ base-𝕊¹) → ap ψ ω ∙ pr1 E ＝ pr1 E ∙ ω
  coherence-square-ap-has-free-loop-id-map-𝕊¹ ω =
    tr
      ( λ r → ap ψ ω ∙ r ＝ r ∙ ω)
      ( ( compute-base-htpy-has-free-loop-map-𝕊¹ ψ id
          ( base-𝕊¹ , loop-𝕊¹)
          ( E)
          ( refl , right-unit ∙ ap-id loop-𝕊¹)) ∙
        ( right-unit))
      ( ( inv (nat-htpy htpy-id-has-free-loop-map-𝕊¹ ω)) ∙
        ( ap (htpy-id-has-free-loop-map-𝕊¹ base-𝕊¹ ∙_) (ap-id ω)))
```

### Powers of the monodromy

```agda
module _
  {l : Level} (P : 𝕊¹ → UU l)
  (I : tr P loop-𝕊¹ ∘ tr P loop-𝕊¹ ~ id)
  where

  compute-tr-power-two-is-involution-tr-loop-𝕊¹ :
    tr P (power-int-Ω (int-ℕ 2) 𝕊¹-Pointed-Type loop-𝕊¹) ~ id
  compute-tr-power-two-is-involution-tr-loop-𝕊¹ y =
    tr-concat loop-𝕊¹ loop-𝕊¹ y ∙ I y

  compute-tr-power-four-is-involution-tr-loop-𝕊¹ :
    tr P (power-int-Ω (int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹) ~ id
  compute-tr-power-four-is-involution-tr-loop-𝕊¹ y =
    ( tr-concat ((loop-𝕊¹ ∙ loop-𝕊¹) ∙ loop-𝕊¹) loop-𝕊¹ y) ∙
    ( ap
      ( tr P loop-𝕊¹)
      ( ( tr-concat (loop-𝕊¹ ∙ loop-𝕊¹) loop-𝕊¹ y) ∙
        ( ap
          ( tr P loop-𝕊¹)
          ( compute-tr-power-two-is-involution-tr-loop-𝕊¹ y)))) ∙
    ( I y)

  compute-tr-power-three-is-involution-tr-loop-𝕊¹ :
    tr P ((loop-𝕊¹ ∙ loop-𝕊¹) ∙ loop-𝕊¹) ~ tr P loop-𝕊¹
  compute-tr-power-three-is-involution-tr-loop-𝕊¹ y =
    ( tr-concat (loop-𝕊¹ ∙ loop-𝕊¹) loop-𝕊¹ y) ∙
    ( ap (tr P loop-𝕊¹) (compute-tr-power-two-is-involution-tr-loop-𝕊¹ y))

  compute-tr-power-neg-three-is-involution-tr-loop-𝕊¹ :
    tr P (power-int-Ω (one-ℤ -ℤ int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹) ~
    tr P loop-𝕊¹
  compute-tr-power-neg-three-is-involution-tr-loop-𝕊¹ y =
    ( inv
      ( I
        ( tr P (power-int-Ω (one-ℤ -ℤ int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹) y))) ∙
    ( ap
      ( tr P loop-𝕊¹)
      ( ( inv
          ( compute-tr-power-three-is-involution-tr-loop-𝕊¹
            ( tr P (power-int-Ω (one-ℤ -ℤ int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹) y))) ∙
        ( inv
          ( tr-concat
            ( power-int-Ω (one-ℤ -ℤ int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹)
            ( (loop-𝕊¹ ∙ loop-𝕊¹) ∙ loop-𝕊¹)
            ( y))) ∙
        ( ap
          ( λ r → tr P r y)
          ( right-inverse-law-power-int-neg-three-Ω 𝕊¹-Pointed-Type loop-𝕊¹))))

module _
  {l : Level} (P : 𝕊¹ → UU l)
  (I : tr P loop-𝕊¹ ∘ (tr P loop-𝕊¹ ∘ tr P loop-𝕊¹) ~ id)
  where

  compute-tr-power-three-is-cyclic-tr-loop-𝕊¹ :
    tr P (power-int-Ω (int-ℕ 3) 𝕊¹-Pointed-Type loop-𝕊¹) ~ id
  compute-tr-power-three-is-cyclic-tr-loop-𝕊¹ y =
    ( tr-concat (loop-𝕊¹ ∙ loop-𝕊¹) loop-𝕊¹ y) ∙
    ( ap (tr P loop-𝕊¹) (tr-concat loop-𝕊¹ loop-𝕊¹ y)) ∙
    ( I y)
```

### The monodromy of a three-sheeted cover is an involution or has order three

```agda
module _
  {l : Level} (P : 𝕊¹ → UU l) (e : Fin 3 ≃ P base-𝕊¹) (π : Fin 3 → Fin 3)
  (H :
    coherence-square-maps π (map-equiv e) (map-equiv e) (tr P loop-𝕊¹))
  where

  is-involution-tr-loop-chart-𝕊¹ :
    π ∘ π ~ id → tr P loop-𝕊¹ ∘ tr P loop-𝕊¹ ~ id
  is-involution-tr-loop-chart-𝕊¹ K y =
    ( ap
      ( tr P loop-𝕊¹ ∘ tr P loop-𝕊¹)
      ( inv (is-section-map-inv-equiv e y))) ∙
    ( ap (tr P loop-𝕊¹) (H (map-inv-equiv e y))) ∙
    ( H (π (map-inv-equiv e y))) ∙
    ( ap (map-equiv e) (K (map-inv-equiv e y))) ∙
    ( is-section-map-inv-equiv e y)

  is-cyclic-tr-loop-chart-𝕊¹ :
    π ∘ (π ∘ π) ~ id →
    tr P loop-𝕊¹ ∘ (tr P loop-𝕊¹ ∘ tr P loop-𝕊¹) ~ id
  is-cyclic-tr-loop-chart-𝕊¹ K y =
    ( ap
      ( tr P loop-𝕊¹ ∘ (tr P loop-𝕊¹ ∘ tr P loop-𝕊¹))
      ( inv (is-section-map-inv-equiv e y))) ∙
    ( ap (tr P loop-𝕊¹ ∘ tr P loop-𝕊¹) (H (map-inv-equiv e y))) ∙
    ( ap (tr P loop-𝕊¹) (H (π (map-inv-equiv e y)))) ∙
    ( H (π (π (map-inv-equiv e y)))) ∙
    ( ap (map-equiv e) (K (map-inv-equiv e y))) ∙
    ( is-section-map-inv-equiv e y)
```

## Theorems

### Fillings of three-sheeted covers whose monodromy is a transposition

```agda
module _
  {l : Level} (P : 𝕊¹ → UU l) (H : (x : 𝕊¹) → is-set (P x))
  (e : Fin 3 ≃ P base-𝕊¹)
  (K :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr P loop-𝕊¹))
  (let
    I =
      is-involution-tr-loop-chart-𝕊¹ P e transposition-zero-one-Fin-3 K
        is-involution-transposition-zero-one-Fin-3)
  (let χd = double-map-total-space-transposition-cover-𝕊¹ P e K)
  (let χs = single-map-total-space-transposition-cover-𝕊¹ P e K)
  (let
    Ld =
      loop-free-loop (double-free-loop-total-space-transposition-cover-𝕊¹ P e K))
  (let
    Ls =
      loop-free-loop (single-free-loop-total-space-transposition-cover-𝕊¹ P e K))
  (let
    Ed =
      has-free-loop-map-apply-universal-property-𝕊¹
        ( base-free-loop
          ( double-free-loop-total-space-transposition-cover-𝕊¹ P e K))
        ( Ld))
  (let
    Es =
      has-free-loop-map-apply-universal-property-𝕊¹
        ( base-free-loop
          ( single-free-loop-total-space-transposition-cover-𝕊¹ P e K))
        ( Ls))
  (let rd = compute-ap-pr1-double-loop-total-space-transposition-cover-𝕊¹ P e K)
  (let
    rs =
      compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹ P e K
        ( neg-one-Fin 2))
  (let l₀ = loop-𝕊¹)
  (let ν = power-int-Ω (one-ℤ -ℤ int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹)
  where

  htpy-square-unit-map-torus-two-double-map-transposition-cover-𝕊¹ :
    left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( unit-map-torus-𝕊¹ (int-ℕ 2))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( refl-htpy)
      ( compute-tr-power-two-is-involution-tr-loop-𝕊¹ P I)
      ( χd) ~
    χd ∘ unit-map-torus-𝕊¹ (int-ℕ 1)
  htpy-square-unit-map-torus-two-double-map-transposition-cover-𝕊¹ =
    htpy-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( unit-map-torus-𝕊¹ (int-ℕ 2))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( refl-htpy)
      ( compute-tr-power-two-is-involution-tr-loop-𝕊¹ P I)
      ( χd)
      ( Ed)
      ( unit-map-torus-𝕊¹ (int-ℕ 1))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 1))
      ( inv-tr
        ( λ r →
          ap (left-circle-map-torus (unit-map-torus-𝕊¹ (int-ℕ 2))) r ∙
          compute-base-unit-map-torus-𝕊¹ (int-ℕ 2) ＝
          compute-base-unit-map-torus-𝕊¹ (int-ℕ 2) ∙ r)
        ( rd)
        ( coherence-square-ap-concat-loop
          ( left-circle-map-torus (unit-map-torus-𝕊¹ (int-ℕ 2)))
          ( l₀)
          ( l₀)
          ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
          ( l₀)
          ( l₀)
          ( pr1 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))))
          ( pr1 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))))))
      ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χd Ed))
      ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χd Ed) ∙ ap (ap pr1 (pr1 Ed) ∙_) rd)

  htpy-square-unit-map-torus-two-single-map-transposition-cover-𝕊¹ :
    left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( unit-map-torus-𝕊¹ (int-ℕ 2))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( refl-htpy)
      ( compute-tr-power-two-is-involution-tr-loop-𝕊¹ P I)
      ( χs) ~
    χs ∘ unit-map-torus-𝕊¹ (int-ℕ 2)
  htpy-square-unit-map-torus-two-single-map-transposition-cover-𝕊¹ =
    htpy-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( unit-map-torus-𝕊¹ (int-ℕ 2))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( refl-htpy)
      ( compute-tr-power-two-is-involution-tr-loop-𝕊¹ P I)
      ( χs)
      ( Es)
      ( unit-map-torus-𝕊¹ (int-ℕ 2))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( inv-tr
        ( λ r →
          ap (left-circle-map-torus (unit-map-torus-𝕊¹ (int-ℕ 2))) r ∙
          compute-base-unit-map-torus-𝕊¹ (int-ℕ 2) ＝
          compute-base-unit-map-torus-𝕊¹ (int-ℕ 2) ∙ r)
        ( rs)
        ( pr1 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2)))))
      ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χs Es))
      ( coherence-square-ap-has-free-loop-id-map-𝕊¹
        ( pr1 ∘ χs)
        ( has-free-loop-eq-loop-map-𝕊¹
          ( pr1 ∘ χs)
          ( rs)
          ( has-free-loop-comp-map-𝕊¹ pr1 χs Es))
        ( l₀ ∙ l₀))

  htpy-square-map-torus-neg-three-four-single-map-transposition-cover-𝕊¹ :
    left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( compute-tr-power-neg-three-is-involution-tr-loop-𝕊¹ P I)
      ( compute-tr-power-four-is-involution-tr-loop-𝕊¹ P I)
      ( χs) ~
    χs ∘ map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)
  htpy-square-map-torus-neg-three-four-single-map-transposition-cover-𝕊¹ =
    htpy-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( compute-tr-power-neg-three-is-involution-tr-loop-𝕊¹ P I)
      ( compute-tr-power-four-is-involution-tr-loop-𝕊¹ P I)
      ( χs)
      ( Es)
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( inv-tr
        ( λ r →
          ap
            ( left-circle-map-torus
              ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)))
            ( r) ∙
          pr1 (Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)) ＝
          pr1 (Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)) ∙ ν)
        ( rs)
        ( pr1
          ( pr2
            ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)))))
      ( coherence-square-ap-has-free-loop-id-map-𝕊¹
        ( pr1 ∘ χs)
        ( has-free-loop-eq-loop-map-𝕊¹
          ( pr1 ∘ χs)
          ( rs)
          ( has-free-loop-comp-map-𝕊¹ pr1 χs Es))
        ( ν))
      ( coherence-square-ap-has-free-loop-id-map-𝕊¹
        ( pr1 ∘ χs)
        ( has-free-loop-eq-loop-map-𝕊¹
          ( pr1 ∘ χs)
          ( rs)
          ( has-free-loop-comp-map-𝕊¹ pr1 χs Es))
        ( power-int-Ω (int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹))

  coherence-square-power-neg-three-double-map-transposition-cover-𝕊¹ :
    ap (pr1 ∘ χd) ν ∙ ap pr1 (pr1 Ed) ＝ ap pr1 (pr1 Ed) ∙ (ν ∙ ν)
  coherence-square-power-neg-three-double-map-transposition-cover-𝕊¹ =
    ( ap
      ( λ r → ap (pr1 ∘ χd) r ∙ ap pr1 (pr1 Ed))
      ( eq-inv-right-inverse-Id ν ((l₀ ∙ l₀) ∙ l₀)
        ( right-inverse-law-power-int-neg-three-Ω 𝕊¹-Pointed-Type loop-𝕊¹))) ∙
    ( ap (_∙ ap pr1 (pr1 Ed)) (ap-inv (pr1 ∘ χd) ((l₀ ∙ l₀) ∙ l₀))) ∙
    ( coherence-square-inv-loops-Id
      ( ap (pr1 ∘ χd) ((l₀ ∙ l₀) ∙ l₀))
      ( ap pr1 (pr1 Ed))
      ( (ap pr1 Ld ∙ ap pr1 Ld) ∙ ap pr1 Ld)
      ( coherence-square-ap-concat-loop
        ( pr1 ∘ χd)
        ( l₀ ∙ l₀)
        ( l₀)
        ( ap pr1 (pr1 Ed))
        ( ap pr1 Ld ∙ ap pr1 Ld)
        ( ap pr1 Ld)
        ( coherence-square-ap-concat-loop
          ( pr1 ∘ χd)
          ( l₀)
          ( l₀)
          ( ap pr1 (pr1 Ed))
          ( ap pr1 Ld)
          ( ap pr1 Ld)
          ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χd Ed))
          ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χd Ed)))
        ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χd Ed)))) ∙
    ( ap
      ( ap pr1 (pr1 Ed) ∙_)
      ( ( ap
          ( inv)
          ( ( ap (λ r → (r ∙ r) ∙ r) rd) ∙
            ( assoc-concat-three-squares-Id l₀ l₀ l₀ l₀ l₀ l₀))) ∙
        ( distributive-inv-concat ((l₀ ∙ l₀) ∙ l₀) ((l₀ ∙ l₀) ∙ l₀)) ∙
        ( inv
          ( ap
            ( λ r → r ∙ r)
            ( eq-inv-right-inverse-Id ν ((l₀ ∙ l₀) ∙ l₀)
              ( right-inverse-law-power-int-neg-three-Ω
                ( 𝕊¹-Pointed-Type)
                ( loop-𝕊¹)))))))

  htpy-square-map-torus-neg-three-four-double-map-transposition-cover-𝕊¹ :
    left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( compute-tr-power-neg-three-is-involution-tr-loop-𝕊¹ P I)
      ( compute-tr-power-four-is-involution-tr-loop-𝕊¹ P I)
      ( χd) ~
    χd ∘ map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2)
  htpy-square-map-torus-neg-three-four-double-map-transposition-cover-𝕊¹ =
    htpy-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
      ( compute-tr-power-neg-three-is-involution-tr-loop-𝕊¹ P I)
      ( compute-tr-power-four-is-involution-tr-loop-𝕊¹ P I)
      ( χd)
      ( Ed)
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2))
      ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2))
      ( inv-tr
        ( λ r →
          ap
            ( left-circle-map-torus
              ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)))
            ( r) ∙
          pr1 (Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)) ＝
          pr1 (Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)) ∙
          (ν ∙ ν))
        ( rd)
        ( coherence-square-ap-concat-loop
          ( left-circle-map-torus
            ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)))
          ( l₀)
          ( l₀)
          ( pr1 (Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)))
          ( ν)
          ( ν)
          ( pr1
            ( pr2
              ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))))
          ( pr1
            ( pr2
              ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))))))
      ( coherence-square-power-neg-three-double-map-transposition-cover-𝕊¹)
      ( ( coherence-square-ap-concat-loop
          ( pr1 ∘ χd)
          ( l₀)
          ( l₀)
          ( ap pr1 (pr1 Ed))
          ( ap pr1 Ld)
          ( ap pr1 Ld)
          ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χd Ed))
          ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χd Ed))) ∙
        ( ap
          ( ap pr1 (pr1 Ed) ∙_)
          ( ( ap (λ r → r ∙ r) rd) ∙
            ( assoc-concat-two-squares-Id l₀ l₀ l₀ l₀))))
```

### Fillings of three-sheeted covers whose monodromy is a 3-cycle

```agda
module _
  {l : Level} (P : 𝕊¹ → UU l) (H : (x : 𝕊¹) → is-set (P x))
  (e : Fin 3 ≃ P base-𝕊¹)
  (K :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr P loop-𝕊¹))
  (let
    I =
      is-cyclic-tr-loop-chart-𝕊¹ P e cycle-zero-two-one-Fin-3 K
        is-cyclic-cycle-zero-two-one-Fin-3)
  (let χ = map-compute-total-space-cycle-cover-𝕊¹ P e K)
  (let L = loop-free-loop (free-loop-total-space-cycle-cover-𝕊¹ P e K))
  (let
    Eχ =
      has-free-loop-map-apply-universal-property-𝕊¹
        ( base-free-loop (free-loop-total-space-cycle-cover-𝕊¹ P e K))
        ( L))
  (let r = compute-ap-pr1-loop-total-space-cycle-cover-𝕊¹ P e K)
  (let l₀ = loop-𝕊¹)
  where

  htpy-square-unit-map-torus-three-map-cycle-cover-𝕊¹ :
    left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( unit-map-torus-𝕊¹ (int-ℕ 3))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 3))
      ( refl-htpy)
      ( compute-tr-power-three-is-cyclic-tr-loop-𝕊¹ P I)
      ( χ) ~
    χ ∘ unit-map-torus-𝕊¹ (int-ℕ 1)
  htpy-square-unit-map-torus-three-map-cycle-cover-𝕊¹ =
    htpy-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H
      ( unit-map-torus-𝕊¹ (int-ℕ 3))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 3))
      ( refl-htpy)
      ( compute-tr-power-three-is-cyclic-tr-loop-𝕊¹ P I)
      ( χ)
      ( Eχ)
      ( unit-map-torus-𝕊¹ (int-ℕ 1))
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 1))
      ( inv-tr
        ( λ r' →
          ap (left-circle-map-torus (unit-map-torus-𝕊¹ (int-ℕ 3))) r' ∙
          compute-base-unit-map-torus-𝕊¹ (int-ℕ 3) ＝
          compute-base-unit-map-torus-𝕊¹ (int-ℕ 3) ∙ r')
        ( r)
        ( coherence-square-ap-concat-loop
          ( left-circle-map-torus (unit-map-torus-𝕊¹ (int-ℕ 3)))
          ( l₀ ∙ l₀)
          ( l₀)
          ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 3))
          ( l₀ ∙ l₀)
          ( l₀)
          ( coherence-square-ap-concat-loop
            ( left-circle-map-torus (unit-map-torus-𝕊¹ (int-ℕ 3)))
            ( l₀)
            ( l₀)
            ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 3))
            ( l₀)
            ( l₀)
            ( pr1 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 3))))
            ( pr1 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 3)))))
          ( pr1 (pr2 (Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 3))))))
      ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χ Eχ))
      ( pr2 (has-free-loop-comp-map-𝕊¹ pr1 χ Eχ) ∙ ap (ap pr1 (pr1 Eχ) ∙_) r)
```
