# Linear maps on the integers

```agda
module elementary-number-theory.linear-maps-integers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.coproduct-types
open import foundation.identity-types
open import foundation.unit-type
```

</details>

## Idea

Consider a map `g : ℤ → ℤ` on the
[integers](elementary-number-theory.integers.md) and an integer `c` such that

```text
  g (k + 1) ＝ c + g k
```

for every integer `k`. Then `g k ＝ k · c + g 0` for every integer `k`. In
particular, a map that commutes with the successor function is a translation.

## Properties

### Maps on the integers that add a constant at successors are linear

```agda
module _
  (g : ℤ → ℤ) (c : ℤ) (H : (k : ℤ) → g (succ-ℤ k) ＝ c +ℤ g k)
  where

  compute-predecessor-linear-map-ℤ :
    (k : ℤ) → g k ＝ neg-ℤ c +ℤ g (succ-ℤ k)
  compute-predecessor-linear-map-ℤ k =
    inv
      ( ( ap (neg-ℤ c +ℤ_) (H k)) ∙
        ( inv (associative-add-ℤ (neg-ℤ c) c (g k))) ∙
        ( ap (_+ℤ g k) (left-inverse-law-add-ℤ c)))

  compute-linear-map-ℤ : (k : ℤ) → g k ＝ (k *ℤ c) +ℤ g zero-ℤ
  compute-linear-map-ℤ (inl zero-ℕ) =
    compute-predecessor-linear-map-ℤ (inl zero-ℕ)
  compute-linear-map-ℤ (inl (succ-ℕ n)) =
    ( compute-predecessor-linear-map-ℤ (inl (succ-ℕ n))) ∙
    ( ap (neg-ℤ c +ℤ_) (compute-linear-map-ℤ (inl n))) ∙
    ( inv (associative-add-ℤ (neg-ℤ c) (inl n *ℤ c) (g zero-ℤ)))
  compute-linear-map-ℤ (inr (inl star)) = refl
  compute-linear-map-ℤ (inr (inr zero-ℕ)) = H zero-ℤ
  compute-linear-map-ℤ (inr (inr (succ-ℕ n))) =
    ( H (inr (inr n))) ∙
    ( ap (c +ℤ_) (compute-linear-map-ℤ (inr (inr n)))) ∙
    ( inv (associative-add-ℤ c (inr (inr n) *ℤ c) (g zero-ℤ)))
```

### Maps on the integers that commute with the successor function are translations

```agda
module _
  (g : ℤ → ℤ) (H : (k : ℤ) → g (succ-ℤ k) ＝ succ-ℤ (g k))
  where

  compute-map-commuting-with-succ-ℤ : (k : ℤ) → g k ＝ k +ℤ g zero-ℤ
  compute-map-commuting-with-succ-ℤ k =
    ( compute-linear-map-ℤ g one-ℤ H k) ∙
    ( ap (_+ℤ g zero-ℤ) (right-unit-law-mul-ℤ k))
```
