# Noncoherent H-spaces

```agda
module structured-types.noncoherent-h-spaces where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.unital-binary-operations
open import foundation.universe-levels

open import structured-types.pointed-equivalences
open import structured-types.pointed-types
```

</details>

## Idea

A {{#concept "noncoherent H-space" Agda=Noncoherent-H-Space}} is a
[pointed type](structured-types.pointed-types.md) `A`
[equipped](foundation.structure.md) with a binary operation `μ` and
[homotopies](foundation-core.homotopies.md) `(λ x → μ point x) ~ id` and
`(λ x → μ x point) ~ id`. If `A` is a [connected](foundation.connected-types.md)
H-space, then `λ x → μ a x` and `λ x → μ x a` are
[equivalences](foundation-core.equivalences.md) for each `a : A`.

## Definitions

### Unital binary operations on pointed types

```agda
unit-laws-mul-Pointed-Type :
  {l : Level} (A : Pointed-Type l)
  (μ : (x y : type-Pointed-Type A) → type-Pointed-Type A) → UU l
unit-laws-mul-Pointed-Type A μ = unit-laws μ (point-Pointed-Type A)

unital-mul-Pointed-Type :
  {l : Level} → Pointed-Type l → UU l
unital-mul-Pointed-Type A =
  Σ ( type-Pointed-Type A → type-Pointed-Type A → type-Pointed-Type A)
    ( unit-laws-mul-Pointed-Type A)
```

### Noncoherent H-Spaces

```agda
noncoherent-h-space-structure :
  {l : Level} (A : Pointed-Type l) → UU l
noncoherent-h-space-structure A =
  Σ ( (x y : type-Pointed-Type A) → type-Pointed-Type A)
    ( λ μ → unit-laws μ (point-Pointed-Type A))

Noncoherent-H-Space : (l : Level) → UU (lsuc l)
Noncoherent-H-Space l = Σ (Pointed-Type l) (noncoherent-h-space-structure)

module _
  {l : Level} (A : Noncoherent-H-Space l)
  where

  pointed-type-Noncoherent-H-Space : Pointed-Type l
  pointed-type-Noncoherent-H-Space = pr1 A

  type-Noncoherent-H-Space : UU l
  type-Noncoherent-H-Space = type-Pointed-Type pointed-type-Noncoherent-H-Space

  point-Noncoherent-H-Space : type-Noncoherent-H-Space
  point-Noncoherent-H-Space =
    point-Pointed-Type pointed-type-Noncoherent-H-Space

  mul-Noncoherent-H-Space :
    type-Noncoherent-H-Space →
    type-Noncoherent-H-Space →
    type-Noncoherent-H-Space
  mul-Noncoherent-H-Space = pr1 (pr2 A)

  unit-laws-mul-Noncoherent-H-Space :
    unit-laws mul-Noncoherent-H-Space point-Noncoherent-H-Space
  unit-laws-mul-Noncoherent-H-Space = pr2 (pr2 A)

  left-unit-law-mul-Noncoherent-H-Space :
    (x : type-Noncoherent-H-Space) →
    mul-Noncoherent-H-Space point-Noncoherent-H-Space x ＝ x
  left-unit-law-mul-Noncoherent-H-Space = pr1 unit-laws-mul-Noncoherent-H-Space

  right-unit-law-mul-Noncoherent-H-Space :
    (x : type-Noncoherent-H-Space) →
    mul-Noncoherent-H-Space x point-Noncoherent-H-Space ＝ x
  right-unit-law-mul-Noncoherent-H-Space = pr2 unit-laws-mul-Noncoherent-H-Space
```

## Properties

### Transporting noncoherent H-space structures along pointed equivalences

Given a pointed equivalence `e : A ≃∗ B` and a noncoherent H-space structure `μ`
on `A`, the binary operation `x y ↦ e (μ (e⁻¹ x) (e⁻¹ y))` is a noncoherent
H-space structure on `B`. It is associative if `μ` is.

```agda
module _
  {l1 l2 : Level} {A : Pointed-Type l1} {B : Pointed-Type l2}
  (e : A ≃∗ B) (μ : noncoherent-h-space-structure A)
  where

  mul-noncoherent-h-space-structure-pointed-equiv :
    type-Pointed-Type B → type-Pointed-Type B → type-Pointed-Type B
  mul-noncoherent-h-space-structure-pointed-equiv x y =
    map-pointed-equiv e
      ( pr1 μ (map-inv-pointed-equiv e x) (map-inv-pointed-equiv e y))

  left-unit-law-mul-noncoherent-h-space-structure-pointed-equiv :
    (y : type-Pointed-Type B) →
    mul-noncoherent-h-space-structure-pointed-equiv (point-Pointed-Type B) y ＝
    y
  left-unit-law-mul-noncoherent-h-space-structure-pointed-equiv y =
    ( ap
      ( λ t → map-pointed-equiv e (pr1 μ t (map-inv-pointed-equiv e y)))
      ( preserves-point-map-inv-pointed-equiv e)) ∙
    ( ap (map-pointed-equiv e) (pr1 (pr2 μ) (map-inv-pointed-equiv e y))) ∙
    ( is-section-map-inv-pointed-equiv e y)

  right-unit-law-mul-noncoherent-h-space-structure-pointed-equiv :
    (x : type-Pointed-Type B) →
    mul-noncoherent-h-space-structure-pointed-equiv x (point-Pointed-Type B) ＝
    x
  right-unit-law-mul-noncoherent-h-space-structure-pointed-equiv x =
    ( ap
      ( λ t → map-pointed-equiv e (pr1 μ (map-inv-pointed-equiv e x) t))
      ( preserves-point-map-inv-pointed-equiv e)) ∙
    ( ap (map-pointed-equiv e) (pr2 (pr2 μ) (map-inv-pointed-equiv e x))) ∙
    ( is-section-map-inv-pointed-equiv e x)

  noncoherent-h-space-structure-pointed-equiv : noncoherent-h-space-structure B
  noncoherent-h-space-structure-pointed-equiv =
    ( mul-noncoherent-h-space-structure-pointed-equiv ,
      left-unit-law-mul-noncoherent-h-space-structure-pointed-equiv ,
      right-unit-law-mul-noncoherent-h-space-structure-pointed-equiv)

  associative-mul-noncoherent-h-space-structure-pointed-equiv :
    ( (x y z : type-Pointed-Type A) →
      pr1 μ (pr1 μ x y) z ＝ pr1 μ x (pr1 μ y z)) →
    (x y z : type-Pointed-Type B) →
    mul-noncoherent-h-space-structure-pointed-equiv
      ( mul-noncoherent-h-space-structure-pointed-equiv x y)
      ( z) ＝
    mul-noncoherent-h-space-structure-pointed-equiv
      ( x)
      ( mul-noncoherent-h-space-structure-pointed-equiv y z)
  associative-mul-noncoherent-h-space-structure-pointed-equiv α x y z =
    ap
      ( map-pointed-equiv e)
      ( ( ap
          ( λ t → pr1 μ t (map-inv-pointed-equiv e z))
          ( is-retraction-map-inv-pointed-equiv e
            ( pr1 μ (map-inv-pointed-equiv e x) (map-inv-pointed-equiv e y)))) ∙
        ( α
          ( map-inv-pointed-equiv e x)
          ( map-inv-pointed-equiv e y)
          ( map-inv-pointed-equiv e z)) ∙
        ( ap
          ( pr1 μ (map-inv-pointed-equiv e x))
          ( inv
            ( is-retraction-map-inv-pointed-equiv e
              ( pr1 μ
                ( map-inv-pointed-equiv e y)
                ( map-inv-pointed-equiv e z))))))
```
