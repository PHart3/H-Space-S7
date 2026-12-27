# Cayley–Dickson imaginaroids

```agda
module synthetic-homotopy-theory.cayley-dickson-imaginaroids where
```

<details><summary>Imports</summary>

```agda
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.involutions
open import foundation.universe-levels

open import structured-types.noncoherent-h-spaces
open import structured-types.pointed-types

open import synthetic-homotopy-theory.conjugation-and-negation-suspensions
open import synthetic-homotopy-theory.suspensions-of-types
```

</details>

## Idea

A
{{#concept "Cayley–Dickson imaginaroid" Agda=Cayley-Dickson-Imaginaroid}}
{{#cite BR16}} is a type `A` equipped with an
[involution](foundation.involutions.md) `a ↦ -a`, called negation, and a
[noncoherent H-space](structured-types.noncoherent-h-spaces.md) structure on its
[suspension](synthetic-homotopy-theory.suspensions-of-types.md) `ΣA`, with unit
the north pole `1`, such that the laws

```text
  x(-y) ＝ -(xy)
    xx* ＝ 1
  (xy)* ＝ y*x*
```

hold for all `x y : ΣA`. Here `x*` and `-x` are the
[conjugation and negation](synthetic-homotopy-theory.conjugation-and-negation-suspensions.md)
on `ΣA` induced by the negation on `A`. We think of `A` as the unit sphere in
the imaginary part of a normed algebra with involution, and of `ΣA` as the unit
sphere of the entire algebra.

A Cayley–Dickson imaginaroid is
{{#concept "associative" Disambiguation="Cayley–Dickson imaginaroid" Agda=Associative-Cayley-Dickson-Imaginaroid}}
if the multiplication on `ΣA` is associative.

## Definitions

### The laws of a Cayley–Dickson imaginaroid

```agda
module _
  {l : Level} {A : UU l} (n : A → A)
  (μ : suspension A → suspension A → suspension A)
  where

  right-negation-law-Cayley-Dickson-Imaginaroid : UU l
  right-negation-law-Cayley-Dickson-Imaginaroid =
    (x y : suspension A) →
    μ x (negation-suspension n y) ＝ negation-suspension n (μ x y)

  right-inverse-law-Cayley-Dickson-Imaginaroid : UU l
  right-inverse-law-Cayley-Dickson-Imaginaroid =
    (x : suspension A) →
    μ x (conjugation-suspension n x) ＝ north-suspension

  conjugation-law-Cayley-Dickson-Imaginaroid : UU l
  conjugation-law-Cayley-Dickson-Imaginaroid =
    (x y : suspension A) →
    conjugation-suspension n (μ x y) ＝
    μ (conjugation-suspension n y) (conjugation-suspension n x)

  laws-Cayley-Dickson-Imaginaroid : UU l
  laws-Cayley-Dickson-Imaginaroid =
    right-negation-law-Cayley-Dickson-Imaginaroid ×
    right-inverse-law-Cayley-Dickson-Imaginaroid ×
    conjugation-law-Cayley-Dickson-Imaginaroid
```

### Cayley–Dickson imaginaroids

```agda
structure-Cayley-Dickson-Imaginaroid : {l : Level} → UU l → UU l
structure-Cayley-Dickson-Imaginaroid A =
  Σ ( A → A)
    ( λ n →
      is-involution n ×
      Σ ( noncoherent-h-space-structure (suspension A , north-suspension))
        ( λ μ → laws-Cayley-Dickson-Imaginaroid n (pr1 μ)))

Cayley-Dickson-Imaginaroid : (l : Level) → UU (lsuc l)
Cayley-Dickson-Imaginaroid l = Σ (UU l) structure-Cayley-Dickson-Imaginaroid

module _
  {l : Level} (A : Cayley-Dickson-Imaginaroid l)
  where

  type-Cayley-Dickson-Imaginaroid : UU l
  type-Cayley-Dickson-Imaginaroid = pr1 A

  neg-Cayley-Dickson-Imaginaroid :
    type-Cayley-Dickson-Imaginaroid → type-Cayley-Dickson-Imaginaroid
  neg-Cayley-Dickson-Imaginaroid = pr1 (pr2 A)

  type-suspension-Cayley-Dickson-Imaginaroid : UU l
  type-suspension-Cayley-Dickson-Imaginaroid =
    suspension type-Cayley-Dickson-Imaginaroid

  one-Cayley-Dickson-Imaginaroid : type-suspension-Cayley-Dickson-Imaginaroid
  one-Cayley-Dickson-Imaginaroid = north-suspension

  pointed-type-suspension-Cayley-Dickson-Imaginaroid : Pointed-Type l
  pointed-type-suspension-Cayley-Dickson-Imaginaroid =
    ( type-suspension-Cayley-Dickson-Imaginaroid ,
      one-Cayley-Dickson-Imaginaroid)

  noncoherent-h-space-structure-suspension-Cayley-Dickson-Imaginaroid :
    noncoherent-h-space-structure
      ( pointed-type-suspension-Cayley-Dickson-Imaginaroid)
  noncoherent-h-space-structure-suspension-Cayley-Dickson-Imaginaroid =
    pr1 (pr2 (pr2 (pr2 A)))

  noncoherent-h-space-suspension-Cayley-Dickson-Imaginaroid :
    Noncoherent-H-Space l
  noncoherent-h-space-suspension-Cayley-Dickson-Imaginaroid =
    ( pointed-type-suspension-Cayley-Dickson-Imaginaroid ,
      noncoherent-h-space-structure-suspension-Cayley-Dickson-Imaginaroid)

  mul-Cayley-Dickson-Imaginaroid :
    (x y : type-suspension-Cayley-Dickson-Imaginaroid) →
    type-suspension-Cayley-Dickson-Imaginaroid
  mul-Cayley-Dickson-Imaginaroid =
    mul-Noncoherent-H-Space
      ( noncoherent-h-space-suspension-Cayley-Dickson-Imaginaroid)

  left-unit-law-mul-Cayley-Dickson-Imaginaroid :
    (x : type-suspension-Cayley-Dickson-Imaginaroid) →
    mul-Cayley-Dickson-Imaginaroid one-Cayley-Dickson-Imaginaroid x ＝ x
  left-unit-law-mul-Cayley-Dickson-Imaginaroid =
    left-unit-law-mul-Noncoherent-H-Space
      ( noncoherent-h-space-suspension-Cayley-Dickson-Imaginaroid)

  right-unit-law-mul-Cayley-Dickson-Imaginaroid :
    (x : type-suspension-Cayley-Dickson-Imaginaroid) →
    mul-Cayley-Dickson-Imaginaroid x one-Cayley-Dickson-Imaginaroid ＝ x
  right-unit-law-mul-Cayley-Dickson-Imaginaroid =
    right-unit-law-mul-Noncoherent-H-Space
      ( noncoherent-h-space-suspension-Cayley-Dickson-Imaginaroid)

  conjugation-Cayley-Dickson-Imaginaroid :
    type-suspension-Cayley-Dickson-Imaginaroid →
    type-suspension-Cayley-Dickson-Imaginaroid
  conjugation-Cayley-Dickson-Imaginaroid =
    conjugation-suspension neg-Cayley-Dickson-Imaginaroid

  negation-Cayley-Dickson-Imaginaroid :
    type-suspension-Cayley-Dickson-Imaginaroid →
    type-suspension-Cayley-Dickson-Imaginaroid
  negation-Cayley-Dickson-Imaginaroid =
    negation-suspension neg-Cayley-Dickson-Imaginaroid

  laws-Cayley-Dickson-Imaginaroid-Cayley-Dickson-Imaginaroid :
    laws-Cayley-Dickson-Imaginaroid
      ( neg-Cayley-Dickson-Imaginaroid)
      ( mul-Cayley-Dickson-Imaginaroid)
  laws-Cayley-Dickson-Imaginaroid-Cayley-Dickson-Imaginaroid =
    pr2 (pr2 (pr2 (pr2 A)))

  right-negation-law-mul-Cayley-Dickson-Imaginaroid :
    (x y : type-suspension-Cayley-Dickson-Imaginaroid) →
    mul-Cayley-Dickson-Imaginaroid x (negation-Cayley-Dickson-Imaginaroid y) ＝
    negation-Cayley-Dickson-Imaginaroid (mul-Cayley-Dickson-Imaginaroid x y)
  right-negation-law-mul-Cayley-Dickson-Imaginaroid =
    pr1 laws-Cayley-Dickson-Imaginaroid-Cayley-Dickson-Imaginaroid

  right-inverse-law-mul-Cayley-Dickson-Imaginaroid :
    (x : type-suspension-Cayley-Dickson-Imaginaroid) →
    mul-Cayley-Dickson-Imaginaroid x
      ( conjugation-Cayley-Dickson-Imaginaroid x) ＝
    one-Cayley-Dickson-Imaginaroid
  right-inverse-law-mul-Cayley-Dickson-Imaginaroid =
    pr1 (pr2 laws-Cayley-Dickson-Imaginaroid-Cayley-Dickson-Imaginaroid)
```

### Associative Cayley–Dickson imaginaroids

```agda
module _
  {l : Level} (A : Cayley-Dickson-Imaginaroid l)
  where

  is-associative-Cayley-Dickson-Imaginaroid : UU l
  is-associative-Cayley-Dickson-Imaginaroid =
    (x y z : type-suspension-Cayley-Dickson-Imaginaroid A) →
    mul-Cayley-Dickson-Imaginaroid A
      ( mul-Cayley-Dickson-Imaginaroid A x y)
      ( z) ＝
    mul-Cayley-Dickson-Imaginaroid A
      ( x)
      ( mul-Cayley-Dickson-Imaginaroid A y z)

Associative-Cayley-Dickson-Imaginaroid : (l : Level) → UU (lsuc l)
Associative-Cayley-Dickson-Imaginaroid l =
  Σ (Cayley-Dickson-Imaginaroid l) is-associative-Cayley-Dickson-Imaginaroid

module _
  {l : Level} (A : Associative-Cayley-Dickson-Imaginaroid l)
  where

  imaginaroid-Associative-Cayley-Dickson-Imaginaroid :
    Cayley-Dickson-Imaginaroid l
  imaginaroid-Associative-Cayley-Dickson-Imaginaroid = pr1 A

  associative-mul-Associative-Cayley-Dickson-Imaginaroid :
    is-associative-Cayley-Dickson-Imaginaroid
      ( imaginaroid-Associative-Cayley-Dickson-Imaginaroid)
  associative-mul-Associative-Cayley-Dickson-Imaginaroid = pr2 A
```

## References

{{#bibliography}}
