# The Cayley–Dickson imaginaroid on the 2-sphere

```agda
module synthetic-homotopy-theory.cayley-dickson-imaginaroid-2-sphere where
```

<details><summary>Imports</summary>

```agda

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.involutions
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import structured-types.involutive-right-inverses-unital-associative-operations

open import synthetic-homotopy-theory.associative-multiplication-3-sphere
open import synthetic-homotopy-theory.cayley-dickson-imaginaroids
open import synthetic-homotopy-theory.conjugation-and-negation-suspensions
open import synthetic-homotopy-theory.inverse-laws-associative-multiplication-3-sphere
open import synthetic-homotopy-theory.negation-2-sphere
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

The 2-[sphere](synthetic-homotopy-theory.spheres.md) is an
[associative Cayley–Dickson imaginaroid](synthetic-homotopy-theory.cayley-dickson-imaginaroids.md).
Its negation is the
[negation on the 2-sphere](synthetic-homotopy-theory.negation-2-sphere.md), and
the multiplication on its suspension, the 3-sphere, is the
[associative multiplication on the 3-sphere](synthetic-homotopy-theory.associative-multiplication-3-sphere.md).

The right inverse law `x x* ＝ 1` is one of the
[inverse laws](synthetic-homotopy-theory.inverse-laws-associative-multiplication-3-sphere.md)
of the multiplication. Since conjugation is an
[involution](foundation.involutions.md), right inverses are unique, which gives
the conjugation law `(x y)* ＝ y* x*`. The other inverse law `x (R₃ x) ＝ 1` for
the reflection `R₃` then shows that `R₃ x ＝ x*`. Since negation is reflection
after conjugation, it follows that negation on the 3-sphere is homotopic to the
identity function, which gives the right negation law `x (- y) ＝ - (x y)`.

## Properties

### Conjugation on the 3-sphere is an involution

```agda
is-involution-conjugation-sphere-3 : is-involution conjugation-sphere-3
is-involution-conjugation-sphere-3 =
  is-involution-conjugation-suspension neg-sphere-2 is-involution-neg-sphere-2
```

### The conjugation law

```agda
conjugation-law-associative-mul-sphere-3 :
  (x y : sphere 3) →
  conjugation-sphere-3 (associative-mul-sphere-3 x y) ＝
  associative-mul-sphere-3 (conjugation-sphere-3 y) (conjugation-sphere-3 x)
conjugation-law-associative-mul-sphere-3 =
  distributive-involutive-right-inverse-mul
    ( associative-mul-sphere-3)
    ( north-sphere 3)
    ( left-unit-law-associative-mul-sphere-3)
    ( right-unit-law-associative-mul-sphere-3)
    ( associative-associative-mul-sphere-3)
    ( conjugation-sphere-3)
    ( is-involution-conjugation-sphere-3)
    ( right-inverse-law-conjugation-associative-mul-sphere-3)
```

### The reflection of the 3-sphere is homotopic to conjugation

```agda
htpy-reflection-conjugation-sphere-3 :
  reflection-sphere-3 ~ conjugation-sphere-3
htpy-reflection-conjugation-sphere-3 x =
  is-unique-involutive-right-inverse
    ( associative-mul-sphere-3)
    ( north-sphere 3)
    ( left-unit-law-associative-mul-sphere-3)
    ( right-unit-law-associative-mul-sphere-3)
    ( associative-associative-mul-sphere-3)
    ( conjugation-sphere-3)
    ( is-involution-conjugation-sphere-3)
    ( right-inverse-law-conjugation-associative-mul-sphere-3)
    ( x)
    ( reflection-sphere-3 x)
    ( right-inverse-law-reflection-associative-mul-sphere-3 x)
```

### Negation on the 3-sphere is homotopic to the identity function

```agda
htpy-neg-sphere-3-id : neg-sphere-3 ~ id
htpy-neg-sphere-3-id =
  ( htpy-neg-reflection-conjugation-sphere-3) ∙h
  ( htpy-reflection-conjugation-sphere-3 ·r conjugation-sphere-3) ∙h
  ( is-involution-conjugation-sphere-3)
```

### The right negation law

```agda
right-negation-law-associative-mul-sphere-3 :
  (x y : sphere 3) →
  associative-mul-sphere-3 x (neg-sphere-3 y) ＝
  neg-sphere-3 (associative-mul-sphere-3 x y)
right-negation-law-associative-mul-sphere-3 x y =
  ( ap (associative-mul-sphere-3 x) (htpy-neg-sphere-3-id y)) ∙
  ( inv (htpy-neg-sphere-3-id (associative-mul-sphere-3 x y)))
```

## Definitions

### The associative Cayley–Dickson imaginaroid on the 2-sphere

```agda
cayley-dickson-imaginaroid-sphere-2 : Cayley-Dickson-Imaginaroid lzero
cayley-dickson-imaginaroid-sphere-2 =
  ( sphere 2 ,
    neg-sphere-2 ,
    is-involution-neg-sphere-2 ,
    ( associative-mul-sphere-3 ,
      left-unit-law-associative-mul-sphere-3 ,
      right-unit-law-associative-mul-sphere-3) ,
    right-negation-law-associative-mul-sphere-3 ,
    right-inverse-law-conjugation-associative-mul-sphere-3 ,
    conjugation-law-associative-mul-sphere-3)

associative-cayley-dickson-imaginaroid-sphere-2 :
  Associative-Cayley-Dickson-Imaginaroid lzero
associative-cayley-dickson-imaginaroid-sphere-2 =
  ( cayley-dickson-imaginaroid-sphere-2 ,
    associative-associative-mul-sphere-3)
```
