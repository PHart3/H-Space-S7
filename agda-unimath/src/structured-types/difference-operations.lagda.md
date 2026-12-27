# Difference operations

```agda
module structured-types.difference-operations where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.equivalences
open import foundation.function-types
open import foundation.identity-types
open import foundation.universe-levels
```

</details>

## Idea

Consider a type `A` with a point `e`. A
{{#concept "difference operation" Disambiguation="on a pointed type"}} on `A`
is a binary operation `D` satisfying the laws

```text
  D e y ＝ y        D x x ＝ e        D (D x y) (D x z) ＝ D y z.
```

If `A` is [0-connected](foundation.0-connected-types.md), then the first law
implies that every map `D x` is an
[equivalence](foundation-core.equivalences.md). The
{{#concept "multiplication" Disambiguation="of a difference operation" Agda=mul-difference-operation}}
`μ x y` of a difference operation is the unique element such that
`D x (μ x y) ＝ y`. It is unital with unit `e`, and associative.

## Definitions

### The multiplication of a difference operation

```agda
module _
  {l : Level} {A : UU l} (e : A) (H : is-0-connected A) (D : A → A → A)
  (left-unit-law-D : (y : A) → D e y ＝ y)
  where

  abstract
    is-equiv-difference-operation : (x : A) → is-equiv (D x)
    is-equiv-difference-operation =
      apply-dependent-universal-property-is-0-connected e H
        ( λ x → is-equiv-Prop (D x))
        ( is-equiv-htpy id left-unit-law-D is-equiv-id)

  mul-difference-operation : A → A → A
  mul-difference-operation x =
    map-inv-is-equiv (is-equiv-difference-operation x)

  is-section-mul-difference-operation :
    (x y : A) → D x (mul-difference-operation x y) ＝ y
  is-section-mul-difference-operation x =
    is-section-map-inv-is-equiv (is-equiv-difference-operation x)

  is-retraction-mul-difference-operation :
    (x y : A) → mul-difference-operation x (D x y) ＝ y
  is-retraction-mul-difference-operation x =
    is-retraction-map-inv-is-equiv (is-equiv-difference-operation x)
```

## Properties

### The left unit law

```agda
  left-unit-law-mul-difference-operation :
    (y : A) → mul-difference-operation e y ＝ y
  left-unit-law-mul-difference-operation y =
    ( inv (ap (mul-difference-operation e) (left-unit-law-D y))) ∙
    ( is-retraction-mul-difference-operation e y)
```

### The right unit law

```agda
  module _
    (diagonal-law-D : (x : A) → D x x ＝ e)
    where

    right-unit-law-mul-difference-operation :
      (x : A) → mul-difference-operation x e ＝ x
    right-unit-law-mul-difference-operation x =
      ( inv (ap (mul-difference-operation x) (diagonal-law-D x))) ∙
      ( is-retraction-mul-difference-operation x x)
```

### Associativity

```agda
  module _
    (third-law-D : (x y z : A) → D (D x y) (D x z) ＝ D y z)
    where

    compute-difference-mul-mul-difference-operation :
      (x y z : A) →
      D ( mul-difference-operation x y)
        ( mul-difference-operation x (mul-difference-operation y z)) ＝
      z
    compute-difference-mul-mul-difference-operation x y z =
      ( inv
        ( third-law-D x
          ( mul-difference-operation x y)
          ( mul-difference-operation x (mul-difference-operation y z)))) ∙
      ( ap-binary D
        ( is-section-mul-difference-operation x y)
        ( is-section-mul-difference-operation x
          ( mul-difference-operation y z))) ∙
      ( is-section-mul-difference-operation y z)

    associative-mul-difference-operation :
      (x y z : A) →
      mul-difference-operation (mul-difference-operation x y) z ＝
      mul-difference-operation x (mul-difference-operation y z)
    associative-mul-difference-operation x y z =
      ( inv
        ( ap
          ( mul-difference-operation (mul-difference-operation x y))
          ( compute-difference-mul-mul-difference-operation x y z))) ∙
      ( is-retraction-mul-difference-operation
        ( mul-difference-operation x y)
        ( mul-difference-operation x (mul-difference-operation y z)))
```
