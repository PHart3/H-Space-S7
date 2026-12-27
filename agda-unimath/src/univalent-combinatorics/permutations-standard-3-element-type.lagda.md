# Permutations of the standard 3-element type

```agda
module univalent-combinatorics.permutations-standard-3-element-type where
```

<details><summary>Imports</summary>

```agda
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.unit-type
open import foundation.universe-levels

open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

We define the transpositions `(0 1)` and `(1 2)` and the two 3-cycles `(0 1 2)`
and `(0 2 1)` of the
[standard 3-element type](univalent-combinatorics.standard-finite-types.md)
`Fin 3` by pattern matching, so that they compute on the elements `0`, `1` and
`2`.

## Definitions

### The transposition `(0 1)`

```agda
transposition-zero-one-Fin-3 : Fin 3 → Fin 3
transposition-zero-one-Fin-3 (inl (inl (inr star))) = one-Fin 2
transposition-zero-one-Fin-3 (inl (inr star)) = zero-Fin 2
transposition-zero-one-Fin-3 (inr star) = neg-one-Fin 2

is-involution-transposition-zero-one-Fin-3 :
  transposition-zero-one-Fin-3 ∘ transposition-zero-one-Fin-3 ~ id
is-involution-transposition-zero-one-Fin-3 (inl (inl (inr star))) = refl
is-involution-transposition-zero-one-Fin-3 (inl (inr star)) = refl
is-involution-transposition-zero-one-Fin-3 (inr star) = refl

is-equiv-transposition-zero-one-Fin-3 : is-equiv transposition-zero-one-Fin-3
is-equiv-transposition-zero-one-Fin-3 =
  is-equiv-is-invertible
    ( transposition-zero-one-Fin-3)
    ( is-involution-transposition-zero-one-Fin-3)
    ( is-involution-transposition-zero-one-Fin-3)

equiv-transposition-zero-one-Fin-3 : Fin 3 ≃ Fin 3
pr1 equiv-transposition-zero-one-Fin-3 = transposition-zero-one-Fin-3
pr2 equiv-transposition-zero-one-Fin-3 = is-equiv-transposition-zero-one-Fin-3
```

### The transposition `(1 2)`

```agda
transposition-one-two-Fin-3 : Fin 3 → Fin 3
transposition-one-two-Fin-3 (inl (inl (inr star))) = zero-Fin 2
transposition-one-two-Fin-3 (inl (inr star)) = neg-one-Fin 2
transposition-one-two-Fin-3 (inr star) = one-Fin 2
```

### The 3-cycles `(0 1 2)` and `(0 2 1)`

```agda
cycle-zero-one-two-Fin-3 : Fin 3 → Fin 3
cycle-zero-one-two-Fin-3 (inl (inl (inr star))) = one-Fin 2
cycle-zero-one-two-Fin-3 (inl (inr star)) = neg-one-Fin 2
cycle-zero-one-two-Fin-3 (inr star) = zero-Fin 2

cycle-zero-two-one-Fin-3 : Fin 3 → Fin 3
cycle-zero-two-one-Fin-3 (inl (inl (inr star))) = neg-one-Fin 2
cycle-zero-two-one-Fin-3 (inl (inr star)) = zero-Fin 2
cycle-zero-two-one-Fin-3 (inr star) = one-Fin 2

is-section-cycle-zero-two-one-Fin-3 :
  cycle-zero-one-two-Fin-3 ∘ cycle-zero-two-one-Fin-3 ~ id
is-section-cycle-zero-two-one-Fin-3 (inl (inl (inr star))) = refl
is-section-cycle-zero-two-one-Fin-3 (inl (inr star)) = refl
is-section-cycle-zero-two-one-Fin-3 (inr star) = refl

is-retraction-cycle-zero-two-one-Fin-3 :
  cycle-zero-two-one-Fin-3 ∘ cycle-zero-one-two-Fin-3 ~ id
is-retraction-cycle-zero-two-one-Fin-3 (inl (inl (inr star))) = refl
is-retraction-cycle-zero-two-one-Fin-3 (inl (inr star)) = refl
is-retraction-cycle-zero-two-one-Fin-3 (inr star) = refl

is-equiv-cycle-zero-one-two-Fin-3 : is-equiv cycle-zero-one-two-Fin-3
is-equiv-cycle-zero-one-two-Fin-3 =
  is-equiv-is-invertible
    ( cycle-zero-two-one-Fin-3)
    ( is-section-cycle-zero-two-one-Fin-3)
    ( is-retraction-cycle-zero-two-one-Fin-3)

equiv-cycle-zero-one-two-Fin-3 : Fin 3 ≃ Fin 3
pr1 equiv-cycle-zero-one-two-Fin-3 = cycle-zero-one-two-Fin-3
pr2 equiv-cycle-zero-one-two-Fin-3 = is-equiv-cycle-zero-one-two-Fin-3

is-equiv-cycle-zero-two-one-Fin-3 : is-equiv cycle-zero-two-one-Fin-3
is-equiv-cycle-zero-two-one-Fin-3 =
  is-equiv-is-invertible
    ( cycle-zero-one-two-Fin-3)
    ( is-retraction-cycle-zero-two-one-Fin-3)
    ( is-section-cycle-zero-two-one-Fin-3)

equiv-cycle-zero-two-one-Fin-3 : Fin 3 ≃ Fin 3
pr1 equiv-cycle-zero-two-one-Fin-3 = cycle-zero-two-one-Fin-3
pr2 equiv-cycle-zero-two-one-Fin-3 = is-equiv-cycle-zero-two-one-Fin-3
```

## Properties

### The 3-cycle `(0 2 1)` has order three

```agda
is-cyclic-cycle-zero-two-one-Fin-3 :
  cycle-zero-two-one-Fin-3 ∘
  ( cycle-zero-two-one-Fin-3 ∘ cycle-zero-two-one-Fin-3) ~
  id
is-cyclic-cycle-zero-two-one-Fin-3 (inl (inl (inr star))) = refl
is-cyclic-cycle-zero-two-one-Fin-3 (inl (inr star)) = refl
is-cyclic-cycle-zero-two-one-Fin-3 (inr star) = refl
```

### The composite of `(0 1)` followed by `(0 2 1)` is `(1 2)`

```agda
compute-comp-cycle-zero-two-one-transposition-zero-one-Fin-3 :
  cycle-zero-two-one-Fin-3 ∘ transposition-zero-one-Fin-3 ~
  transposition-one-two-Fin-3
compute-comp-cycle-zero-two-one-transposition-zero-one-Fin-3
  (inl (inl (inr star))) =
  refl
compute-comp-cycle-zero-two-one-transposition-zero-one-Fin-3 (inl (inr star)) =
  refl
compute-comp-cycle-zero-two-one-transposition-zero-one-Fin-3 (inr star) = refl

is-involution-transposition-one-two-Fin-3 :
  transposition-one-two-Fin-3 ∘ transposition-one-two-Fin-3 ~ id
is-involution-transposition-one-two-Fin-3 (inl (inl (inr star))) = refl
is-involution-transposition-one-two-Fin-3 (inl (inr star)) = refl
is-involution-transposition-one-two-Fin-3 (inr star) = refl
```

### Conjugating `(1 2)` by `(0 1 2)` gives `(0 1)`

```agda
coherence-square-cycle-zero-one-two-transposition-Fin-3 :
  transposition-one-two-Fin-3 ∘ cycle-zero-one-two-Fin-3 ~
  cycle-zero-one-two-Fin-3 ∘ transposition-zero-one-Fin-3
coherence-square-cycle-zero-one-two-transposition-Fin-3
  (inl (inl (inr star))) =
  refl
coherence-square-cycle-zero-one-two-transposition-Fin-3 (inl (inr star)) = refl
coherence-square-cycle-zero-one-two-transposition-Fin-3 (inr star) = refl
```
