# The associative multiplication on the 3-sphere

```agda
module synthetic-homotopy-theory.associative-multiplication-3-sphere where
```

<details><summary>Imports</summary>

```agda

open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.universe-levels

open import structured-types.difference-operations
open import structured-types.h-spaces
open import structured-types.noncoherent-h-spaces

open import synthetic-homotopy-theory.difference-operation-3-sphere
open import synthetic-homotopy-theory.pullbacks-degree-maps-3-sphere
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.third-law-difference-operation-3-sphere
```

</details>

## Idea

The
[difference operation](synthetic-homotopy-theory.difference-operation-3-sphere.md)
`D` on the [3-sphere](synthetic-homotopy-theory.spheres.md) satisfies the laws
of a [difference operation](structured-types.difference-operations.md). Its
multiplication is an associative multiplication on the 3-sphere, with the north
pole as unit. This gives an [H-space](structured-types.h-spaces.md) structure
on the 3-sphere with an associative multiplication.

## Definitions

### The associative multiplication on the 3-sphere

```agda
associative-mul-sphere-3 : sphere 3 → sphere 3 → sphere 3
associative-mul-sphere-3 =
  mul-difference-operation
    ( north-sphere 3)
    ( is-0-connected-sphere-3)
    ( difference-sphere-3)
    ( left-unit-law-difference-sphere-3)

left-unit-law-associative-mul-sphere-3 :
  (y : sphere 3) → associative-mul-sphere-3 (north-sphere 3) y ＝ y
left-unit-law-associative-mul-sphere-3 =
  left-unit-law-mul-difference-operation
    ( north-sphere 3)
    ( is-0-connected-sphere-3)
    ( difference-sphere-3)
    ( left-unit-law-difference-sphere-3)

right-unit-law-associative-mul-sphere-3 :
  (x : sphere 3) → associative-mul-sphere-3 x (north-sphere 3) ＝ x
right-unit-law-associative-mul-sphere-3 =
  right-unit-law-mul-difference-operation
    ( north-sphere 3)
    ( is-0-connected-sphere-3)
    ( difference-sphere-3)
    ( left-unit-law-difference-sphere-3)
    ( diagonal-law-difference-sphere-3)
```

### The H-space structure of the associative multiplication

```agda
sphere-3-associative-Noncoherent-H-Space : Noncoherent-H-Space lzero
sphere-3-associative-Noncoherent-H-Space =
  ( sphere-Pointed-Type 3 ,
    associative-mul-sphere-3 ,
    left-unit-law-associative-mul-sphere-3 ,
    right-unit-law-associative-mul-sphere-3)

sphere-3-associative-H-Space : H-Space lzero
sphere-3-associative-H-Space =
  h-space-Noncoherent-H-Space sphere-3-associative-Noncoherent-H-Space
```

## Properties

### The multiplication is associative

```agda
associative-associative-mul-sphere-3 :
  (x y z : sphere 3) →
  associative-mul-sphere-3 (associative-mul-sphere-3 x y) z ＝
  associative-mul-sphere-3 x (associative-mul-sphere-3 y z)
associative-associative-mul-sphere-3 =
  associative-mul-difference-operation
    ( north-sphere 3)
    ( is-0-connected-sphere-3)
    ( difference-sphere-3)
    ( left-unit-law-difference-sphere-3)
    ( third-law-difference-sphere-3)
```
