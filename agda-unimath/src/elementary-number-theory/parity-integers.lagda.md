# Parity of the integers

```agda
module elementary-number-theory.parity-integers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.difference-integers
open import elementary-number-theory.divisibility-integers
open import elementary-number-theory.integers
open import elementary-number-theory.modular-arithmetic
open import elementary-number-theory.multiplication-integers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.empty-types
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.identity-types
open import foundation.negation
open import foundation.transport-along-identifications
open import foundation.unit-type
open import foundation.universe-levels

open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

An [integer](elementary-number-theory.integers.md) is said to be
{{#concept "even" Disambiguation="integer" Agda=is-even-ℤ}} if it is
[divisible](elementary-number-theory.divisibility-integers.md) by `2`. Every
integer `n` is even or its predecessor `n - 1` is even, and the integer `1` is
not even.

Consider integers `a`, `b`, `c` and `d` such that for all integers `s` and `t`,
if `as + bt` and `cs + dt` are even, then `s` and `t` are even. Then the
determinant `ad - bc` is of the form `2k + 1`.

## Definitions

### Even integers

```agda
is-even-ℤ : ℤ → UU lzero
is-even-ℤ n = div-ℤ (int-ℕ 2) n
```

## Properties

### Every integer is even or its predecessor is even

```agda
is-even-or-is-even-pred-ℤ : (n : ℤ) → is-even-ℤ n + is-even-ℤ (pred-ℤ n)
is-even-or-is-even-pred-ℤ n = f (mod-ℤ 2 n) refl
  where
  f :
    (x : Fin 2) → mod-ℤ 2 n ＝ x → is-even-ℤ n + is-even-ℤ (pred-ℤ n)
  f (inl (inr star)) p = inl (div-is-zero-mod-ℤ 2 n p)
  f (inr star) p =
    inr
      ( div-is-zero-mod-ℤ 2
        ( pred-ℤ n)
        ( preserves-predecessor-mod-ℤ 2 n ∙ ap (pred-ℤ-Mod 2) p))
```

### The integer `1` is not even

```agda
is-not-even-one-ℤ : ¬ is-even-ℤ one-ℤ
is-not-even-one-ℤ H = f (is-one-or-neg-one-is-unit-ℤ (int-ℕ 2) H)
  where
  f : ¬ is-one-or-neg-one-ℤ (int-ℕ 2)
  f (inl ())
  f (inr ())
```

### Integer matrices that reflect evenness have odd determinant

```agda
module _
  (a b c d : ℤ)
  where

  reflects-is-even-matrix-ℤ : UU lzero
  reflects-is-even-matrix-ℤ =
    (s t : ℤ) →
    is-even-ℤ ((a *ℤ s) +ℤ (b *ℤ t)) → is-even-ℤ ((c *ℤ s) +ℤ (d *ℤ t)) →
    is-even-ℤ s × is-even-ℤ t

module _
  (a b c d : ℤ) (H : reflects-is-even-matrix-ℤ a b c d)
  where

  abstract
    is-not-even-determinant-reflects-is-even-matrix-ℤ :
      ¬ is-even-ℤ ((a *ℤ d) -ℤ (b *ℤ c))
    is-not-even-determinant-reflects-is-even-matrix-ℤ K =
      is-not-even-one-ℤ
        ( pr1
          ( H one-ℤ zero-ℤ
            ( tr
              ( is-even-ℤ)
              ( inv
                ( ( ap-add-ℤ
                    ( right-unit-law-mul-ℤ a)
                    ( right-zero-law-mul-ℤ b)) ∙
                  ( right-unit-law-add-ℤ a)))
              ( pr2 L'))
            ( tr
              ( is-even-ℤ)
              ( inv
                ( ( ap-add-ℤ
                    ( right-unit-law-mul-ℤ c)
                    ( right-zero-law-mul-ℤ d)) ∙
                  ( right-unit-law-add-ℤ c)))
              ( pr2 L))))
      where
      L : is-even-ℤ d × is-even-ℤ c
      L =
        map-product
          ( id)
          ( λ M →
            tr is-even-ℤ (neg-neg-ℤ c) (div-neg-ℤ (int-ℕ 2) (neg-ℤ c) M))
          ( H d (neg-ℤ c)
            ( tr
              ( is-even-ℤ)
              ( ap (a *ℤ d +ℤ_) (inv (right-negative-law-mul-ℤ b c)))
              ( K))
            ( tr
              ( is-even-ℤ)
              ( inv
                ( ( ap-add-ℤ
                    ( refl {x = c *ℤ d})
                    ( ( right-negative-law-mul-ℤ d c) ∙
                      ( ap neg-ℤ (commutative-mul-ℤ d c)))) ∙
                  ( right-inverse-law-add-ℤ (c *ℤ d))))
              ( div-zero-ℤ (int-ℕ 2))))
      L' : is-even-ℤ b × is-even-ℤ a
      L' =
        map-product
          ( λ M →
            tr is-even-ℤ (neg-neg-ℤ b) (div-neg-ℤ (int-ℕ 2) (neg-ℤ b) M))
          ( id)
          ( H (neg-ℤ b) a
            ( tr
              ( is-even-ℤ)
              ( inv
                ( ( ap-add-ℤ
                    ( ( right-negative-law-mul-ℤ a b) ∙
                      ( ap neg-ℤ (commutative-mul-ℤ a b)))
                    ( refl {x = b *ℤ a})) ∙
                  ( left-inverse-law-add-ℤ (b *ℤ a))))
              ( div-zero-ℤ (int-ℕ 2)))
            ( tr
              ( is-even-ℤ)
              ( ( ap-add-ℤ
                  ( commutative-mul-ℤ a d)
                  ( ( ap neg-ℤ (commutative-mul-ℤ b c)) ∙
                    ( inv (right-negative-law-mul-ℤ c b)))) ∙
                ( commutative-add-ℤ (d *ℤ a) (c *ℤ neg-ℤ b)))
              ( K)))

    is-even-pred-determinant-reflects-is-even-matrix-ℤ :
      is-even-ℤ (pred-ℤ ((a *ℤ d) -ℤ (b *ℤ c)))
    is-even-pred-determinant-reflects-is-even-matrix-ℤ =
      f (is-even-or-is-even-pred-ℤ ((a *ℤ d) -ℤ (b *ℤ c)))
      where
      f :
        is-even-ℤ ((a *ℤ d) -ℤ (b *ℤ c)) +
        is-even-ℤ (pred-ℤ ((a *ℤ d) -ℤ (b *ℤ c))) →
        is-even-ℤ (pred-ℤ ((a *ℤ d) -ℤ (b *ℤ c)))
      f (inl K) =
        ex-falso (is-not-even-determinant-reflects-is-even-matrix-ℤ K)
      f (inr K) = K
```
