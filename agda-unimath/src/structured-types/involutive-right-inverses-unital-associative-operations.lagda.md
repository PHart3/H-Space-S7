# Involutive right inverses for unital associative operations

```agda
module structured-types.involutive-right-inverses-unital-associative-operations where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.identity-types
open import foundation.involutions
open import foundation.universe-levels
```

</details>

## Idea

Consider a binary operation `μ` on a type `A` with unit `e` that satisfies the
unit laws and is associative, and an
[involution](foundation.involutions.md) `i` on `A` such that `μ x (i x) ＝ e`
for all `x`. Then `i x` is also a left inverse of `x`, right inverses are
unique, and consequently

```text
  i (μ x y) ＝ μ (i y) (i x).
```

No coherence between the given identifications is needed.

## Properties

```agda
module _
  {l : Level} {A : UU l} (μ : A → A → A) (e : A)
  (left-unit-law-μ : (x : A) → μ e x ＝ x)
  (right-unit-law-μ : (x : A) → μ x e ＝ x)
  (associative-μ : (x y z : A) → μ (μ x y) z ＝ μ x (μ y z))
  (i : A → A) (is-involution-i : is-involution i)
  (right-inverse-law-μ : (x : A) → μ x (i x) ＝ e)
  where

  left-inverse-law-involutive-right-inverse : (x : A) → μ (i x) x ＝ e
  left-inverse-law-involutive-right-inverse x =
    ap (μ (i x)) (inv (is-involution-i x)) ∙ right-inverse-law-μ (i x)

  is-unique-involutive-right-inverse : (x y : A) → μ x y ＝ e → y ＝ i x
  is-unique-involutive-right-inverse x y p =
    ( inv (left-unit-law-μ y)) ∙
    ( ap (λ t → μ t y) (inv (left-inverse-law-involutive-right-inverse x))) ∙
    ( associative-μ (i x) x y) ∙
    ( ap (μ (i x)) p) ∙
    ( right-unit-law-μ (i x))

  distributive-involutive-right-inverse-mul :
    (x y : A) → i (μ x y) ＝ μ (i y) (i x)
  distributive-involutive-right-inverse-mul x y =
    inv
      ( is-unique-involutive-right-inverse
        ( μ x y)
        ( μ (i y) (i x))
        ( ( associative-μ x y (μ (i y) (i x))) ∙
          ( ap
            ( μ x)
            ( ( inv (associative-μ y (i y) (i x))) ∙
              ( ap (λ t → μ t (i x)) (right-inverse-law-μ y)) ∙
              ( left-unit-law-μ (i x)))) ∙
          ( right-inverse-law-μ x)))
```
