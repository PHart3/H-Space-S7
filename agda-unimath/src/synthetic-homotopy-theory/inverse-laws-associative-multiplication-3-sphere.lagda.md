# The inverse laws of the associative multiplication on the 3-sphere

```agda
module synthetic-homotopy-theory.inverse-laws-associative-multiplication-3-sphere where
```

<details><summary>Imports</summary>

```agda

open import foundation.action-on-identifications-functions
open import foundation.function-extensionality-axiom
open import foundation.identity-types

open import structured-types.pointed-maps

open import synthetic-homotopy-theory.associative-multiplication-3-sphere
open import synthetic-homotopy-theory.loop-spaces-unital-pointed-multiplications
open import synthetic-homotopy-theory.negation-2-sphere
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.suspension-loop-space-adjunction
```

</details>

## Idea

The
[associative multiplication](synthetic-homotopy-theory.associative-multiplication-3-sphere.md)
on the [3-sphere](synthetic-homotopy-theory.spheres.md) satisfies the right
inverse laws

```text
  x (R₃ x) ＝ 1        x x* ＝ 1,
```

where `R₃` is the reflection of the 3-sphere and `x*` is the
[conjugation](synthetic-homotopy-theory.negation-2-sphere.md) of the 3-sphere.
Both laws follow from the
[suspension-loop space adjunction](synthetic-homotopy-theory.suspension-loop-space-adjunction.md),
which sends pointwise products to pointwise concatenations and precomposition by
a reflection to pointwise inversion.

## Properties

### The right inverse law for the reflection

```agda
abstract
  right-inverse-law-reflection-associative-mul-sphere-3 :
    (x : sphere 3) →
    associative-mul-sphere-3 x (reflection-sphere-3 x) ＝ north-sphere 3
  right-inverse-law-reflection-associative-mul-sphere-3 =
    htpy-eq
      ( ap
        ( map-pointed-map)
        ( eq-constant-mul-reflection-suspension
          ( sphere-Pointed-Type 2)
          ( sphere-Pointed-Type 3)
          ( pointed-map-mul-H-Space sphere-3-associative-H-Space)
          ( unit-laws-pointed-map-mul-H-Space sphere-3-associative-H-Space)
          ( id-pointed-map)))
```

### The right inverse law for the conjugation

```agda
abstract
  right-inverse-law-conjugation-associative-mul-sphere-3 :
    (x : sphere 3) →
    associative-mul-sphere-3 x (conjugation-sphere-3 x) ＝ north-sphere 3
  right-inverse-law-conjugation-associative-mul-sphere-3 x =
    ( ap (associative-mul-sphere-3 x) (htpy-conjugation-sphere-3 x)) ∙
    ( htpy-eq
      ( ap
        ( map-pointed-map)
        ( eq-constant-mul-suspension-reflection-suspension
          ( sphere-Pointed-Type 1)
          ( sphere-Pointed-Type 3)
          ( pointed-map-mul-H-Space sphere-3-associative-H-Space)
          ( unit-laws-pointed-map-mul-H-Space sphere-3-associative-H-Space)
          ( id-pointed-map)))
      ( x))
```
