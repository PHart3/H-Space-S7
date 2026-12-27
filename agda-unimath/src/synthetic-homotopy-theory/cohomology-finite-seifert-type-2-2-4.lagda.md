# The cohomology of the finite Seifert type `M(2 , 2 , 4)`

```agda
module synthetic-homotopy-theory.cohomology-finite-seifert-type-2-2-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.propositional-truncations
open import foundation.surjective-maps
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-linear-expressions-abelian-groups

open import linear-algebra.constant-tuples

open import lists.functoriality-tuples
open import lists.tuples

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.reduced-presentations-cohomology-finite-seifert-types
```

</details>

## Idea

Let `M` be the
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2 , 2 , 4)`, let `A` be an [abelian group](group-theory.abelian-groups.md)
and write `Γ` for the first
[cohomology group](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
`H¹(𝕊¹ ; A)`, which is isomorphic to `A`. We compute the first and second
cohomology groups of `M` by a
[reduced presentation](synthetic-homotopy-theory.reduced-presentations-cohomology-finite-seifert-types.md):

- The restriction of classes of degree one to the two exceptional circles of
  order two is an injective additive map from `H¹(M ; A)` to the pairs of
  elements `x` of `Γ` such that `2x ＝ 0`.
- There is a surjective additive map `Γ² → H²(M ; A)` whose kernel consists of
  the pairs of elements of the form `2x`, so that `H²(M ; A)` is
  `A/2A × A/2A`.

Both are natural in `A`. There is a
[surjective homomorphism](synthetic-homotopy-theory.third-cohomology-group-finite-seifert-types.md)
from `Γ` to the third cohomology group of `M`, and the cohomology groups of `M`
in degrees at least four are
[trivial](synthetic-homotopy-theory.cohomology-finite-seifert-types.md).

## Definitions

### The reduction of the kernel of the difference map

```agda
inclusion-kernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 2) 6
inclusion-kernel-difference-finite-Seifert-type-2-2-4 =
  var-zero-integer-linear-expression ∷
  var-one-integer-linear-expression ∷
  zero-integer-linear-expression ∷
  var-zero-integer-linear-expression ∷
  var-one-integer-linear-expression ∷
  ( add-integer-linear-expression
    ( var-zero-integer-linear-expression)
    ( var-one-integer-linear-expression)) ∷
  empty-tuple

relations-kernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 2) 2
relations-kernel-difference-finite-Seifert-type-2-2-4 =
  ( mul-integer-linear-expression
    ( int-ℕ 2)
    ( var-zero-integer-linear-expression)) ∷
  ( mul-integer-linear-expression
    ( int-ℕ 2)
    ( var-one-integer-linear-expression)) ∷
  empty-tuple

projection-kernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 6) 2
projection-kernel-difference-finite-Seifert-type-2-2-4 =
  var-three-integer-linear-expression ∷
  var-four-integer-linear-expression ∷
  empty-tuple

first-certificate-kernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 2) 6
first-certificate-kernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( one-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      one-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 1) ∷
      neg-ℤ (int-ℕ 1) ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 2 ∷
      int-ℕ 2 ∷
      empty-tuple)) ∷
  empty-tuple

second-certificate-kernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 6) 6
second-certificate-kernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 1) ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      neg-ℤ (int-ℕ 1) ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 4 ∷
      neg-ℤ (int-ℕ 2) ∷
      int-ℕ 4 ∷
      neg-ℤ (int-ℕ 2) ∷
      int-ℕ 4 ∷
      int-ℕ 3 ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 3) ∷
      one-ℤ ∷
      neg-ℤ (int-ℕ 3) ∷
      one-ℤ ∷
      neg-ℤ (int-ℕ 3) ∷
      neg-ℤ (int-ℕ 2) ∷
      empty-tuple)) ∷
  empty-tuple

third-certificate-kernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 6) 2
third-certificate-kernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 4 ∷
      neg-ℤ (int-ℕ 1) ∷
      int-ℕ 4 ∷
      neg-ℤ (int-ℕ 2) ∷
      int-ℕ 4 ∷
      int-ℕ 3 ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 4 ∷
      neg-ℤ (int-ℕ 2) ∷
      int-ℕ 4 ∷
      neg-ℤ (int-ℕ 1) ∷
      int-ℕ 4 ∷
      int-ℕ 3 ∷
      empty-tuple)) ∷
  empty-tuple

fourth-certificate-kernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 2) 2
fourth-certificate-kernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  empty-tuple
```

### The reduction of the cokernel of the difference map

```agda
inclusion-cokernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 2) 6
inclusion-cokernel-difference-finite-Seifert-type-2-2-4 =
  zero-integer-linear-expression ∷
  zero-integer-linear-expression ∷
  zero-integer-linear-expression ∷
  var-zero-integer-linear-expression ∷
  zero-integer-linear-expression ∷
  var-one-integer-linear-expression ∷
  empty-tuple

relations-cokernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 2) 2
relations-cokernel-difference-finite-Seifert-type-2-2-4 =
  ( mul-integer-linear-expression
    ( int-ℕ 2)
    ( var-zero-integer-linear-expression)) ∷
  ( mul-integer-linear-expression
    ( int-ℕ 2)
    ( var-one-integer-linear-expression)) ∷
  empty-tuple

projection-cokernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 6) 2
projection-cokernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      neg-ℤ (int-ℕ 1) ∷
      zero-ℤ ∷
      one-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      neg-ℤ (int-ℕ 1) ∷
      zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      one-ℤ ∷
      empty-tuple)) ∷
  empty-tuple

lift-relations-cokernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 6) 2
lift-relations-cokernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      neg-ℤ (int-ℕ 1) ∷
      one-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( zero-ℤ ∷
      zero-ℤ ∷
      zero-ℤ ∷
      neg-ℤ (int-ℕ 1) ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      empty-tuple)) ∷
  empty-tuple

first-certificate-cokernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 6) 6
first-certificate-cokernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( one-ℤ ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 2 ∷
      zero-ℤ ∷
      one-ℤ ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 4 ∷
      neg-ℤ (int-ℕ 1) ∷
      int-ℕ 4 ∷
      zero-ℤ ∷
      int-ℕ 4 ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 2 ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( int-ℕ 2 ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      zero-ℤ ∷
      int-ℕ 2 ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( one-ℤ ∷
      zero-ℤ ∷
      one-ℤ ∷
      zero-ℤ ∷
      one-ℤ ∷
      zero-ℤ ∷
      empty-tuple)) ∷
  empty-tuple

second-certificate-cokernel-difference-finite-Seifert-type-2-2-4 :
  tuple (integer-linear-expression 2) 6
second-certificate-cokernel-difference-finite-Seifert-type-2-2-4 =
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 2) ∷
      int-ℕ 3 ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 1) ∷
      int-ℕ 3 ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 4) ∷
      int-ℕ 6 ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 2) ∷
      int-ℕ 3 ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 1) ∷
      int-ℕ 3 ∷
      empty-tuple)) ∷
  ( integer-linear-expression-tuple-ℤ
    ( neg-ℤ (int-ℕ 1) ∷
      int-ℕ 2 ∷
      empty-tuple)) ∷
  empty-tuple
```

### The coordinates of classes of degree one

```agda
module _
  {l : Level} (A : Ab l)
  (let M = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
  where

  coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 :
    type-cohomology-Ab M A 1 →
    tuple (type-cohomology-Ab 𝕊¹ A 1) 2
  coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 =
    reduced-coordinates-cohomology-Ab-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2)
      ( int-ℕ 4)
      ( projection-kernel-difference-finite-Seifert-type-2-2-4)
      ( A)
```

### The presentation of the second cohomology group

```agda
module _
  {l : Level} (A : Ab l)
  (let M = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
  where

  map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 :
    tuple (type-cohomology-Ab 𝕊¹ A 1) 2 →
    type-cohomology-Ab M A 2
  map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 =
    map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2)
      ( int-ℕ 4)
      ( inclusion-cokernel-difference-finite-Seifert-type-2-2-4)
      ( A)
```

## Properties

### The first cohomology group

```agda
module _
  {l : Level} (A : Ab l)
  (let M = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
  where

  abstract
    is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (c : type-cohomology-Ab M A 1) →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( relations-kernel-difference-finite-Seifert-type-2-2-4)
        ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A c) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1))
    is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 =
      is-zero-relations-reduced-coordinates-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( inclusion-kernel-difference-finite-Seifert-type-2-2-4)
        ( relations-kernel-difference-finite-Seifert-type-2-2-4)
        ( projection-kernel-difference-finite-Seifert-type-2-2-4)
        ( first-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( second-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( third-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( fourth-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( refl)
        ( refl)
        ( refl)
        ( refl)
        ( A)

    is-injective-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 :
      is-injective (coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A)
    is-injective-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 =
      is-injective-reduced-coordinates-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( inclusion-kernel-difference-finite-Seifert-type-2-2-4)
        ( relations-kernel-difference-finite-Seifert-type-2-2-4)
        ( projection-kernel-difference-finite-Seifert-type-2-2-4)
        ( first-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( second-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( third-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( fourth-certificate-kernel-difference-finite-Seifert-type-2-2-4)
        ( refl)
        ( refl)
        ( refl)
        ( refl)
        ( A)

module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  (let M = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
  where

  abstract
    naturality-hom-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (c : type-cohomology-Ab M A 1) →
      map-tuple
        ( map-hom-cohomology-Ab 𝕊¹ A B φ 1)
        ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A c) ＝
      coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 B
        ( map-hom-cohomology-Ab M A B φ 1 c)
    naturality-hom-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 =
      naturality-hom-reduced-coordinates-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( projection-kernel-difference-finite-Seifert-type-2-2-4)
        ( A)
        ( B)
        ( φ)
```

### The coordinates of classes of degree one are additive

```agda
module _
  {l : Level} (A : Ab l)
  (let M = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
  where

  abstract
    preserves-zero-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 :
      coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A
        ( zero-Ab (cohomology-Ab M A 1)) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1))
    preserves-zero-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 =
      preserves-zero-reduced-coordinates-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( projection-kernel-difference-finite-Seifert-type-2-2-4)
        ( A)

    preserves-add-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (c c' : type-cohomology-Ab M A 1) →
      coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A
        ( add-Ab (cohomology-Ab M A 1) c c') ＝
      binary-map-tuple
        ( add-Ab (cohomology-Ab 𝕊¹ A 1))
        ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A c)
        ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A c')
    preserves-add-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 =
      preserves-add-reduced-coordinates-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( projection-kernel-difference-finite-Seifert-type-2-2-4)
        ( A)
```

### The second cohomology group

```agda
module _
  {l : Level} (A : Ab l)
  (let M = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
  where

  abstract
    is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 :
      is-surjective
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A)
    is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 =
      is-surjective-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( inclusion-cokernel-difference-finite-Seifert-type-2-2-4)
        ( relations-cokernel-difference-finite-Seifert-type-2-2-4)
        ( projection-cokernel-difference-finite-Seifert-type-2-2-4)
        ( lift-relations-cokernel-difference-finite-Seifert-type-2-2-4)
        ( first-certificate-cokernel-difference-finite-Seifert-type-2-2-4)
        ( second-certificate-cokernel-difference-finite-Seifert-type-2-2-4)
        ( refl)
        ( refl)
        ( refl)
        ( refl)
        ( A)

    is-zero-map-presentation-relations-second-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (w : tuple (type-cohomology-Ab 𝕊¹ A 1) 2) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A
        ( ev-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( relations-cokernel-difference-finite-Seifert-type-2-2-4)
          ( w)) ＝
      zero-Ab (cohomology-Ab M A 2)
    is-zero-map-presentation-relations-second-cohomology-Ab-finite-Seifert-type-2-2-4 =
      is-zero-map-reduced-presentation-relations-second-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( inclusion-cokernel-difference-finite-Seifert-type-2-2-4)
        ( relations-cokernel-difference-finite-Seifert-type-2-2-4)
        ( projection-cokernel-difference-finite-Seifert-type-2-2-4)
        ( lift-relations-cokernel-difference-finite-Seifert-type-2-2-4)
        ( first-certificate-cokernel-difference-finite-Seifert-type-2-2-4)
        ( second-certificate-cokernel-difference-finite-Seifert-type-2-2-4)
        ( refl)
        ( refl)
        ( refl)
        ( refl)
        ( A)

    exists-relation-is-zero-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (a : tuple (type-cohomology-Ab 𝕊¹ A 1) 2) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A a ＝
      zero-Ab (cohomology-Ab M A 2) →
      type-trunc-Prop
        ( Σ ( tuple (type-cohomology-Ab 𝕊¹ A 1) 2)
            ( λ w →
              ev-tuple-integer-linear-expression
                ( cohomology-Ab 𝕊¹ A 1)
                ( relations-cokernel-difference-finite-Seifert-type-2-2-4)
                ( w) ＝
              a))
    exists-relation-is-zero-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 =
      exists-relation-is-zero-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( inclusion-cokernel-difference-finite-Seifert-type-2-2-4)
        ( relations-cokernel-difference-finite-Seifert-type-2-2-4)
        ( projection-cokernel-difference-finite-Seifert-type-2-2-4)
        ( lift-relations-cokernel-difference-finite-Seifert-type-2-2-4)
        ( first-certificate-cokernel-difference-finite-Seifert-type-2-2-4)
        ( second-certificate-cokernel-difference-finite-Seifert-type-2-2-4)
        ( refl)
        ( refl)
        ( refl)
        ( refl)
        ( A)

    preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (a a' : tuple (type-cohomology-Ab 𝕊¹ A 1) 2) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A
        ( binary-map-tuple (add-Ab (cohomology-Ab 𝕊¹ A 1)) a a') ＝
      add-Ab
        ( cohomology-Ab M A 2)
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A a)
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A a')
    preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 =
      preserves-add-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( inclusion-cokernel-difference-finite-Seifert-type-2-2-4)
        ( A)

module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  (let M = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
  where

  abstract
    naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (a : tuple (type-cohomology-Ab 𝕊¹ A 1) 2) →
      map-hom-cohomology-Ab M A B φ 2
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A a) ＝
      map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 B
        ( map-tuple (map-hom-cohomology-Ab 𝕊¹ A B φ 1) a)
    naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 =
      naturality-hom-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( inclusion-cokernel-difference-finite-Seifert-type-2-2-4)
        ( A)
        ( B)
        ( φ)
```
