# Homomorphisms from the standard cyclic group of order two into abelian groups

```agda
module group-theory.homomorphisms-standard-cyclic-group-of-order-two-abelian-groups where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.modular-arithmetic
open import elementary-number-theory.standard-cyclic-groups

open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups
```

</details>

## Idea

Consider an element `a` of an [abelian group](group-theory.abelian-groups.md)
`A` such that `2a ＝ 0`. Then there is a
[homomorphism](group-theory.homomorphisms-abelian-groups.md) from the
[standard cyclic group](elementary-number-theory.standard-cyclic-groups.md)
`ℤ/2` to `A` that maps `1` to `a`.

## Definitions

### The homomorphism `ℤ/2 → A` determined by an element `a` such that `2a ＝ 0`

```agda
module _
  {l : Level} (A : Ab l) (a : type-Ab A)
  (p : integer-multiple-Ab A (int-ℕ 2) a ＝ zero-Ab A)
  where

  map-hom-element-ℤ-Mod-2-Ab : ℤ-Mod 2 → type-Ab A
  map-hom-element-ℤ-Mod-2-Ab (inl (inr _)) = zero-Ab A
  map-hom-element-ℤ-Mod-2-Ab (inr _) = a

  preserves-add-map-hom-element-ℤ-Mod-2-Ab :
    (x y : ℤ-Mod 2) →
    map-hom-element-ℤ-Mod-2-Ab (add-ℤ-Mod 2 x y) ＝
    add-Ab A (map-hom-element-ℤ-Mod-2-Ab x) (map-hom-element-ℤ-Mod-2-Ab y)
  preserves-add-map-hom-element-ℤ-Mod-2-Ab (inl (inr _)) (inl (inr _)) =
    inv (left-unit-law-add-Ab A (zero-Ab A))
  preserves-add-map-hom-element-ℤ-Mod-2-Ab (inl (inr _)) (inr _) =
    inv (left-unit-law-add-Ab A a)
  preserves-add-map-hom-element-ℤ-Mod-2-Ab (inr _) (inl (inr _)) =
    inv (right-unit-law-add-Ab A a)
  preserves-add-map-hom-element-ℤ-Mod-2-Ab (inr _) (inr _) =
    inv (inv (integer-multiple-int-Ab A 2 a) ∙ p)

  hom-element-ℤ-Mod-2-Ab : hom-Ab (ℤ-Mod-Ab 2) A
  pr1 hom-element-ℤ-Mod-2-Ab = map-hom-element-ℤ-Mod-2-Ab
  pr2 hom-element-ℤ-Mod-2-Ab {x} {y} =
    preserves-add-map-hom-element-ℤ-Mod-2-Ab x y
```

## Properties

### Every element `x` of `ℤ/2` satisfies `2x ＝ 0`

```agda
is-zero-integer-multiple-two-ℤ-Mod-2 :
  (x : ℤ-Mod 2) →
  integer-multiple-Ab (ℤ-Mod-Ab 2) (int-ℕ 2) x ＝ zero-ℤ-Mod 2
is-zero-integer-multiple-two-ℤ-Mod-2 (inl (inr _)) = refl
is-zero-integer-multiple-two-ℤ-Mod-2 (inr _) = refl
```
