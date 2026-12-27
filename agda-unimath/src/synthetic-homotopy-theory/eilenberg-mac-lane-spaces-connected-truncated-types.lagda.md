# Connected truncated types as Eilenberg–Mac Lane spaces

```agda
module synthetic-homotopy-theory.eilenberg-mac-lane-spaces-connected-truncated-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.identity-types
open import foundation.set-truncations
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.multiples-of-elements-abelian-groups

open import structured-types.pointed-equivalences
open import structured-types.pointed-types

open import synthetic-homotopy-theory.eckmann-hilton-argument
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.iterated-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.set-truncations-loop-spaces
```

</details>

## Idea

Consider a [pointed type](structured-types.pointed-types.md) `X`. Concatenation
of `(n+2)`-fold loops of `X` is commutative by the
[Eckmann–Hilton argument](synthetic-homotopy-theory.eckmann-hilton-argument.md),
so that the
[set truncation](synthetic-homotopy-theory.set-truncations-loop-spaces.md) of
the type of `(n+2)`-fold loops of `X` is an
[abelian group](group-theory.abelian-groups.md) `A`. If `X` is
`(n+1)`-[connected](foundation.connected-types.md) and
`(n+2)`-[truncated](foundation-core.truncated-types.md), then `X` is
[pointed equivalent](structured-types.pointed-equivalences.md) to the
[Eilenberg–Mac Lane space](synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups.md)
`K(A , n+2)`. If `X` is moreover
[`m`-power-local](synthetic-homotopy-theory.power-local-types.md), then
multiplication by `m` on `A` is an
[equivalence](foundation-core.equivalences.md).

## Definitions

### Concatenation of `(n+2)`-fold loops is commutative

```agda
commutative-concat-Ω-iterated-loop-space'-succ :
  {l : Level} (n : ℕ) (X : Pointed-Type l)
  (p q : type-Ω (iterated-loop-space' (succ-ℕ n) X)) → p ∙ q ＝ q ∙ p
commutative-concat-Ω-iterated-loop-space'-succ zero-ℕ X =
  eckmann-hilton-Ω² {A = X}
commutative-concat-Ω-iterated-loop-space'-succ (succ-ℕ n) X =
  commutative-concat-Ω-iterated-loop-space'-succ n (Ω X)
```

### The abelian group on the set truncation of the type of `(n+2)`-fold loops

```agda
module _
  {l : Level} (n : ℕ) (X : Pointed-Type l)
  where

  ab-trunc-Ω-iterated-loop-space'-succ : Ab l
  ab-trunc-Ω-iterated-loop-space'-succ =
    ab-trunc-Ω
      ( iterated-loop-space' (succ-ℕ n) X)
      ( commutative-concat-Ω-iterated-loop-space'-succ n X)
```

## Properties

### Multiplication by `m` on the group of `(n+2)`-fold loops of an `m`-power-local type is an equivalence

```agda
module _
  {l : Level} (n : ℕ) (X : Pointed-Type l)
  where

  is-equiv-multiple-ab-trunc-Ω-iterated-loop-space'-succ :
    (m : ℕ) → is-power-local m (type-Pointed-Type X) →
    is-equiv (multiple-Ab (ab-trunc-Ω-iterated-loop-space'-succ n X) m)
  is-equiv-multiple-ab-trunc-Ω-iterated-loop-space'-succ m H =
    is-equiv-multiple-ab-trunc-Ω
      ( iterated-loop-space' (succ-ℕ n) X)
      ( commutative-concat-Ω-iterated-loop-space'-succ n X)
      ( m)
      ( is-power-local-iterated-loop-space' m
        ( succ-ℕ n)
        ( X)
        ( H)
        ( point-iterated-loop-space' (succ-ℕ n) X))
```

### An `(n+1)`-connected `(n+2)`-truncated pointed type is an Eilenberg–Mac Lane space

```agda
module _
  {l : Level} (n : ℕ) (X : Pointed-Type l)
  (H : is-connected (truncation-level-ℕ (succ-ℕ n)) (type-Pointed-Type X))
  (K : is-trunc (truncation-level-ℕ (succ-ℕ (succ-ℕ n))) (type-Pointed-Type X))
  where

  equiv-unit-trunc-Ω-iterated-loop-space'-succ :
    type-Ω (iterated-loop-space' (succ-ℕ n) X) ≃
    type-Ab (ab-trunc-Ω-iterated-loop-space'-succ n X)
  equiv-unit-trunc-Ω-iterated-loop-space'-succ =
    equiv-unit-trunc-Set
      ( type-Ω (iterated-loop-space' (succ-ℕ n) X) ,
        is-1-type-iterated-loop-space' (succ-ℕ n) X K _ _)

  pointed-equiv-eilenberg-mac-lane-space-is-connected-is-trunc :
    X ≃∗
    eilenberg-mac-lane-space-Ab
      ( ab-trunc-Ω-iterated-loop-space'-succ n X)
      ( succ-ℕ n)
  pointed-equiv-eilenberg-mac-lane-space-is-connected-is-trunc =
    pointed-equiv-eilenberg-mac-lane-space-is-connected
      ( succ-ℕ n)
      ( X)
      ( ab-trunc-Ω-iterated-loop-space'-succ n X)
      ( H)
      ( equiv-unit-trunc-Ω-iterated-loop-space'-succ)
      ( λ p q →
        inv (compute-mul-trunc-Ω (iterated-loop-space' (succ-ℕ n) X) p q))
```
