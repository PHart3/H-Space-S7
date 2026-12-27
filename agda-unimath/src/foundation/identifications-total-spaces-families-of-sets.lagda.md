# Identifications in total spaces of families of sets

```agda
module foundation.identifications-total-spaces-families-of-sets where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.injective-maps
open import foundation.sets
open import foundation.universe-levels

open import foundation-core.identity-types
open import foundation-core.propositions
```

</details>

## Idea

Let `B` be a family of [sets](foundation-core.sets.md) over `A`. Two parallel
identifications in `Σ A B` are equal as soon as their projections to `A` are
equal, because identifications in `B a` are unique. Consequently, a
[homotopy](foundation-core.homotopies.md) between maps into `Σ A B`, or a
commuting square of identifications in `Σ A B`, can be checked after projecting
to `A`.

## Theorem

### Identifications in the total space of a family of sets are determined by their projections

```agda
module _
  {l1 l2 : Level} {A : UU l1} {B : A → UU l2} (H : (a : A) → is-set (B a))
  where

  abstract
    eq-eq-ap-pr1-family-of-sets :
      {s t : Σ A B} (p q : s ＝ t) → ap pr1 p ＝ ap pr1 q → p ＝ q
    eq-eq-ap-pr1-family-of-sets {s} {t} p q r =
      is-injective-is-equiv
        ( is-equiv-pair-eq-Σ s t)
        ( eq-pair-Σ r (eq-is-prop (H (pr1 t) _ _)))
```
