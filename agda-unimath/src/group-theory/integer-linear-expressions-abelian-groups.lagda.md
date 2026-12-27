# Integer linear expressions in abelian groups

```agda
module group-theory.integer-linear-expressions-abelian-groups where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.coproduct-types
open import foundation.identity-types
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups

open import linear-algebra.constant-tuples

open import lists.functoriality-tuples
open import lists.tuples

open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

An
{{#concept "integer linear expression" Disambiguation="in an abelian group" Agda=integer-linear-expression}}
in `n` variables is a formal expression built from the variables, zero,
addition, negatives and
[integer multiples](group-theory.integer-multiples-of-elements-abelian-groups.md).
Such an expression can be evaluated at any
[tuple](lists.tuples.md) of `n` elements of an
[abelian group](group-theory.abelian-groups.md) `A`. Its value is the integer
linear combination of the elements of the tuple with the coefficients of the
expression. Consequently, two expressions with the same tuple of coefficients
have the same value at every tuple of elements of every abelian group. Since
the coefficients of a closed expression compute to a tuple of numerals, this
proves linear identities in abelian groups by `refl`.

## Definitions

### Integer linear expressions

```agda
data integer-linear-expression (n : ℕ) : UU lzero where
  var-integer-linear-expression : Fin n → integer-linear-expression n
  zero-integer-linear-expression : integer-linear-expression n
  add-integer-linear-expression :
    integer-linear-expression n → integer-linear-expression n →
    integer-linear-expression n
  neg-integer-linear-expression :
    integer-linear-expression n → integer-linear-expression n
  mul-integer-linear-expression :
    ℤ → integer-linear-expression n → integer-linear-expression n
```

### The first six variables

```agda
var-zero-integer-linear-expression :
  {n : ℕ} → integer-linear-expression (succ-ℕ n)
var-zero-integer-linear-expression = var-integer-linear-expression (inr star)

var-one-integer-linear-expression :
  {n : ℕ} → integer-linear-expression (succ-ℕ (succ-ℕ n))
var-one-integer-linear-expression =
  var-integer-linear-expression (inl (inr star))

var-two-integer-linear-expression :
  {n : ℕ} → integer-linear-expression (succ-ℕ (succ-ℕ (succ-ℕ n)))
var-two-integer-linear-expression =
  var-integer-linear-expression (inl (inl (inr star)))

var-three-integer-linear-expression :
  {n : ℕ} → integer-linear-expression (succ-ℕ (succ-ℕ (succ-ℕ (succ-ℕ n))))
var-three-integer-linear-expression =
  var-integer-linear-expression (inl (inl (inl (inr star))))

var-four-integer-linear-expression :
  {n : ℕ} →
  integer-linear-expression (succ-ℕ (succ-ℕ (succ-ℕ (succ-ℕ (succ-ℕ n)))))
var-four-integer-linear-expression =
  var-integer-linear-expression (inl (inl (inl (inl (inr star)))))

var-five-integer-linear-expression :
  {n : ℕ} →
  integer-linear-expression
    ( succ-ℕ (succ-ℕ (succ-ℕ (succ-ℕ (succ-ℕ (succ-ℕ n))))))
var-five-integer-linear-expression =
  var-integer-linear-expression (inl (inl (inl (inl (inl (inr star))))))
```

### The integer linear expression with a given tuple of coefficients

```agda
weakening-integer-linear-expression :
  {n : ℕ} → integer-linear-expression n → integer-linear-expression (succ-ℕ n)
weakening-integer-linear-expression (var-integer-linear-expression i) =
  var-integer-linear-expression (inl i)
weakening-integer-linear-expression zero-integer-linear-expression =
  zero-integer-linear-expression
weakening-integer-linear-expression (add-integer-linear-expression e f) =
  add-integer-linear-expression
    ( weakening-integer-linear-expression e)
    ( weakening-integer-linear-expression f)
weakening-integer-linear-expression (neg-integer-linear-expression e) =
  neg-integer-linear-expression (weakening-integer-linear-expression e)
weakening-integer-linear-expression (mul-integer-linear-expression k e) =
  mul-integer-linear-expression k (weakening-integer-linear-expression e)

var-tuple-integer-linear-expression :
  (n : ℕ) → tuple (integer-linear-expression n) n
var-tuple-integer-linear-expression zero-ℕ = empty-tuple
var-tuple-integer-linear-expression (succ-ℕ n) =
  var-zero-integer-linear-expression ∷
  map-tuple
    ( weakening-integer-linear-expression)
    ( var-tuple-integer-linear-expression n)

integer-linear-expression-tuple-ℤ :
  {n : ℕ} → tuple ℤ n → integer-linear-expression n
integer-linear-expression-tuple-ℤ empty-tuple = zero-integer-linear-expression
integer-linear-expression-tuple-ℤ (k ∷ c) =
  add-integer-linear-expression
    ( mul-integer-linear-expression k var-zero-integer-linear-expression)
    ( weakening-integer-linear-expression (integer-linear-expression-tuple-ℤ c))
```

### The value of an integer linear expression at a tuple of elements of an abelian group

```agda
module _
  {l : Level} (A : Ab l)
  where

  ev-integer-linear-expression :
    {n : ℕ} → integer-linear-expression n → tuple (type-Ab A) n → type-Ab A
  ev-integer-linear-expression {n} (var-integer-linear-expression i) t =
    component-tuple n t i
  ev-integer-linear-expression zero-integer-linear-expression t = zero-Ab A
  ev-integer-linear-expression (add-integer-linear-expression e f) t =
    add-Ab A
      ( ev-integer-linear-expression e t)
      ( ev-integer-linear-expression f t)
  ev-integer-linear-expression (neg-integer-linear-expression e) t =
    neg-Ab A (ev-integer-linear-expression e t)
  ev-integer-linear-expression (mul-integer-linear-expression k e) t =
    integer-multiple-Ab A k (ev-integer-linear-expression e t)

  ev-tuple-integer-linear-expression :
    {m n : ℕ} → tuple (integer-linear-expression n) m →
    tuple (type-Ab A) n → tuple (type-Ab A) m
  ev-tuple-integer-linear-expression E t =
    map-tuple (λ e → ev-integer-linear-expression e t) E
```

### Integer linear combinations of tuples of elements of an abelian group

```agda
module _
  {l : Level} (A : Ab l)
  where

  integer-linear-combination-tuple-Ab :
    {n : ℕ} → tuple ℤ n → tuple (type-Ab A) n → type-Ab A
  integer-linear-combination-tuple-Ab empty-tuple empty-tuple = zero-Ab A
  integer-linear-combination-tuple-Ab (k ∷ c) (x ∷ t) =
    add-Ab A
      ( integer-multiple-Ab A k x)
      ( integer-linear-combination-tuple-Ab c t)
```

### The tuple of coefficients of an integer linear expression

```agda
unit-tuple-ℤ : (n : ℕ) → Fin n → tuple ℤ n
unit-tuple-ℤ (succ-ℕ n) (inl i) = zero-ℤ ∷ unit-tuple-ℤ n i
unit-tuple-ℤ (succ-ℕ n) (inr star) = one-ℤ ∷ constant-tuple zero-ℤ

coefficients-integer-linear-expression :
  {n : ℕ} → integer-linear-expression n → tuple ℤ n
coefficients-integer-linear-expression {n} (var-integer-linear-expression i) =
  unit-tuple-ℤ n i
coefficients-integer-linear-expression zero-integer-linear-expression =
  constant-tuple zero-ℤ
coefficients-integer-linear-expression (add-integer-linear-expression e f) =
  binary-map-tuple
    ( add-ℤ)
    ( coefficients-integer-linear-expression e)
    ( coefficients-integer-linear-expression f)
coefficients-integer-linear-expression (neg-integer-linear-expression e) =
  map-tuple neg-ℤ (coefficients-integer-linear-expression e)
coefficients-integer-linear-expression (mul-integer-linear-expression k e) =
  map-tuple (mul-ℤ k) (coefficients-integer-linear-expression e)
```

### Substitution of integer linear expressions

```agda
subst-integer-linear-expression :
  {m n : ℕ} → integer-linear-expression m →
  tuple (integer-linear-expression n) m → integer-linear-expression n
subst-integer-linear-expression {m} (var-integer-linear-expression i) L =
  component-tuple m L i
subst-integer-linear-expression zero-integer-linear-expression L =
  zero-integer-linear-expression
subst-integer-linear-expression (add-integer-linear-expression e f) L =
  add-integer-linear-expression
    ( subst-integer-linear-expression e L)
    ( subst-integer-linear-expression f L)
subst-integer-linear-expression (neg-integer-linear-expression e) L =
  neg-integer-linear-expression (subst-integer-linear-expression e L)
subst-integer-linear-expression (mul-integer-linear-expression k e) L =
  mul-integer-linear-expression k (subst-integer-linear-expression e L)

subst-tuple-integer-linear-expression :
  {k m n : ℕ} → tuple (integer-linear-expression m) k →
  tuple (integer-linear-expression n) m → tuple (integer-linear-expression n) k
subst-tuple-integer-linear-expression E L =
  map-tuple (λ e → subst-integer-linear-expression e L) E
```

## Properties

### Integer linear combinations with special coefficients

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    zero-integer-linear-combination-tuple-Ab :
      {n : ℕ} (t : tuple (type-Ab A) n) →
      integer-linear-combination-tuple-Ab A (constant-tuple zero-ℤ) t ＝
      zero-Ab A
    zero-integer-linear-combination-tuple-Ab empty-tuple = refl
    zero-integer-linear-combination-tuple-Ab (x ∷ t) =
      ( ap-add-Ab A
        ( integer-multiple-zero-Ab A x)
        ( zero-integer-linear-combination-tuple-Ab t)) ∙
      ( left-unit-law-add-Ab A (zero-Ab A))

    unit-integer-linear-combination-tuple-Ab :
      (n : ℕ) (i : Fin n) (t : tuple (type-Ab A) n) →
      integer-linear-combination-tuple-Ab A (unit-tuple-ℤ n i) t ＝
      component-tuple n t i
    unit-integer-linear-combination-tuple-Ab (succ-ℕ n) (inl i) (x ∷ t) =
      ( ap-add-Ab A
        ( integer-multiple-zero-Ab A x)
        ( unit-integer-linear-combination-tuple-Ab n i t)) ∙
      ( left-unit-law-add-Ab A (component-tuple n t i))
    unit-integer-linear-combination-tuple-Ab (succ-ℕ n) (inr star) (x ∷ t) =
      ( ap-add-Ab A
        ( integer-multiple-one-Ab A x)
        ( zero-integer-linear-combination-tuple-Ab t)) ∙
      ( right-unit-law-add-Ab A x)

    add-integer-linear-combination-tuple-Ab :
      {n : ℕ} (c d : tuple ℤ n) (t : tuple (type-Ab A) n) →
      integer-linear-combination-tuple-Ab A (binary-map-tuple add-ℤ c d) t ＝
      add-Ab A
        ( integer-linear-combination-tuple-Ab A c t)
        ( integer-linear-combination-tuple-Ab A d t)
    add-integer-linear-combination-tuple-Ab
      empty-tuple empty-tuple empty-tuple =
      inv (left-unit-law-add-Ab A (zero-Ab A))
    add-integer-linear-combination-tuple-Ab (k ∷ c) (k' ∷ d) (x ∷ t) =
      ( ap-add-Ab A
        ( distributive-integer-multiple-add-Ab A x k k')
        ( add-integer-linear-combination-tuple-Ab c d t)) ∙
      ( interchange-add-add-Ab A _ _ _ _)

    neg-integer-linear-combination-tuple-Ab :
      {n : ℕ} (c : tuple ℤ n) (t : tuple (type-Ab A) n) →
      integer-linear-combination-tuple-Ab A (map-tuple neg-ℤ c) t ＝
      neg-Ab A (integer-linear-combination-tuple-Ab A c t)
    neg-integer-linear-combination-tuple-Ab empty-tuple empty-tuple =
      inv (neg-zero-Ab A)
    neg-integer-linear-combination-tuple-Ab (k ∷ c) (x ∷ t) =
      ( ap-add-Ab A
        ( integer-multiple-neg-Ab A k x)
        ( neg-integer-linear-combination-tuple-Ab c t)) ∙
      ( inv (distributive-neg-add-Ab A _ _))

    mul-integer-linear-combination-tuple-Ab :
      {n : ℕ} (k : ℤ) (c : tuple ℤ n) (t : tuple (type-Ab A) n) →
      integer-linear-combination-tuple-Ab A (map-tuple (mul-ℤ k) c) t ＝
      integer-multiple-Ab A k (integer-linear-combination-tuple-Ab A c t)
    mul-integer-linear-combination-tuple-Ab k empty-tuple empty-tuple =
      inv (right-zero-law-integer-multiple-Ab A k)
    mul-integer-linear-combination-tuple-Ab k (k' ∷ c) (x ∷ t) =
      ( ap-add-Ab A
        ( integer-multiple-mul-Ab A k k' x)
        ( mul-integer-linear-combination-tuple-Ab k c t)) ∙
      ( inv (left-distributive-integer-multiple-add-Ab A k _ _))
```

### The value of an integer linear expression is the integer linear combination with its coefficients

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-ev-integer-linear-expression :
      {n : ℕ} (e : integer-linear-expression n) (t : tuple (type-Ab A) n) →
      ev-integer-linear-expression A e t ＝
      integer-linear-combination-tuple-Ab A
        ( coefficients-integer-linear-expression e)
        ( t)
    compute-ev-integer-linear-expression
      {n} (var-integer-linear-expression i) t =
      inv (unit-integer-linear-combination-tuple-Ab A n i t)
    compute-ev-integer-linear-expression zero-integer-linear-expression t =
      inv (zero-integer-linear-combination-tuple-Ab A t)
    compute-ev-integer-linear-expression
      ( add-integer-linear-expression e f) t =
      ( ap-add-Ab A
        ( compute-ev-integer-linear-expression e t)
        ( compute-ev-integer-linear-expression f t)) ∙
      ( inv
        ( add-integer-linear-combination-tuple-Ab A
          ( coefficients-integer-linear-expression e)
          ( coefficients-integer-linear-expression f)
          ( t)))
    compute-ev-integer-linear-expression (neg-integer-linear-expression e) t =
      ( ap (neg-Ab A) (compute-ev-integer-linear-expression e t)) ∙
      ( inv
        ( neg-integer-linear-combination-tuple-Ab A
          ( coefficients-integer-linear-expression e)
          ( t)))
    compute-ev-integer-linear-expression
      ( mul-integer-linear-expression k e) t =
      ( ap
        ( integer-multiple-Ab A k)
        ( compute-ev-integer-linear-expression e t)) ∙
      ( inv
        ( mul-integer-linear-combination-tuple-Ab A k
          ( coefficients-integer-linear-expression e)
          ( t)))

    compute-ev-tuple-integer-linear-expression :
      {m n : ℕ} (E : tuple (integer-linear-expression n) m)
      (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A E t ＝
      map-tuple
        ( λ c → integer-linear-combination-tuple-Ab A c t)
        ( map-tuple coefficients-integer-linear-expression E)
    compute-ev-tuple-integer-linear-expression empty-tuple t = refl
    compute-ev-tuple-integer-linear-expression (e ∷ E) t =
      ap-binary _∷_
        ( compute-ev-integer-linear-expression e t)
        ( compute-ev-tuple-integer-linear-expression E t)
```

### Integer linear expressions with equal coefficients have equal values

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    eq-ev-eq-coefficients-integer-linear-expression :
      {n : ℕ} (e f : integer-linear-expression n) →
      coefficients-integer-linear-expression e ＝
      coefficients-integer-linear-expression f →
      (t : tuple (type-Ab A) n) →
      ev-integer-linear-expression A e t ＝ ev-integer-linear-expression A f t
    eq-ev-eq-coefficients-integer-linear-expression e f p t =
      ( compute-ev-integer-linear-expression A e t) ∙
      ( ap (λ c → integer-linear-combination-tuple-Ab A c t) p) ∙
      ( inv (compute-ev-integer-linear-expression A f t))

    eq-ev-tuple-eq-coefficients-integer-linear-expression :
      {m n : ℕ} (E F : tuple (integer-linear-expression n) m) →
      map-tuple coefficients-integer-linear-expression E ＝
      map-tuple coefficients-integer-linear-expression F →
      (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A E t ＝
      ev-tuple-integer-linear-expression A F t
    eq-ev-tuple-eq-coefficients-integer-linear-expression E F p t =
      ( compute-ev-tuple-integer-linear-expression A E t) ∙
      ( ap
        ( map-tuple (λ c → integer-linear-combination-tuple-Ab A c t))
        ( p)) ∙
      ( inv (compute-ev-tuple-integer-linear-expression A F t))
```

### The value of an integer linear expression at the zero tuple is zero

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    right-zero-law-integer-linear-combination-tuple-Ab :
      {n : ℕ} (c : tuple ℤ n) →
      integer-linear-combination-tuple-Ab A c (constant-tuple (zero-Ab A)) ＝
      zero-Ab A
    right-zero-law-integer-linear-combination-tuple-Ab empty-tuple = refl
    right-zero-law-integer-linear-combination-tuple-Ab (k ∷ c) =
      ( ap-add-Ab A
        ( right-zero-law-integer-multiple-Ab A k)
        ( right-zero-law-integer-linear-combination-tuple-Ab c)) ∙
      ( left-unit-law-add-Ab A (zero-Ab A))

    is-zero-ev-zero-integer-linear-expression :
      {n : ℕ} (e : integer-linear-expression n) →
      ev-integer-linear-expression A e (constant-tuple (zero-Ab A)) ＝ zero-Ab A
    is-zero-ev-zero-integer-linear-expression e =
      ( compute-ev-integer-linear-expression A e
        ( constant-tuple (zero-Ab A))) ∙
      ( right-zero-law-integer-linear-combination-tuple-Ab
        ( coefficients-integer-linear-expression e))

    is-zero-ev-tuple-zero-integer-linear-expression :
      {m n : ℕ} (E : tuple (integer-linear-expression n) m) →
      ev-tuple-integer-linear-expression A E (constant-tuple (zero-Ab A)) ＝
      constant-tuple (zero-Ab A)
    is-zero-ev-tuple-zero-integer-linear-expression empty-tuple = refl
    is-zero-ev-tuple-zero-integer-linear-expression (e ∷ E) =
      ap-binary _∷_
        ( is-zero-ev-zero-integer-linear-expression e)
        ( is-zero-ev-tuple-zero-integer-linear-expression E)
```

### The value of a sum of tuples of integer linear expressions

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-ev-add-tuple-integer-linear-expression :
      {m n : ℕ} (E F : tuple (integer-linear-expression n) m)
      (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A
        ( binary-map-tuple add-integer-linear-expression E F)
        ( t) ＝
      binary-map-tuple
        ( add-Ab A)
        ( ev-tuple-integer-linear-expression A E t)
        ( ev-tuple-integer-linear-expression A F t)
    compute-ev-add-tuple-integer-linear-expression empty-tuple empty-tuple t =
      refl
    compute-ev-add-tuple-integer-linear-expression (e ∷ E) (f ∷ F) t =
      ap
        ( add-Ab A
          ( ev-integer-linear-expression A e t)
          ( ev-integer-linear-expression A f t) ∷_)
        ( compute-ev-add-tuple-integer-linear-expression E F t)
```

### The value of a substituted integer linear expression

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-component-ev-tuple-integer-linear-expression :
      (m : ℕ) {n : ℕ} (i : Fin m) (L : tuple (integer-linear-expression n) m)
      (t : tuple (type-Ab A) n) →
      ev-integer-linear-expression A (component-tuple m L i) t ＝
      component-tuple m (ev-tuple-integer-linear-expression A L t) i
    compute-component-ev-tuple-integer-linear-expression
      ( succ-ℕ m) (inl i) (e ∷ L) t =
      compute-component-ev-tuple-integer-linear-expression m i L t
    compute-component-ev-tuple-integer-linear-expression
      ( succ-ℕ m) (inr star) (e ∷ L) t =
      refl

    compute-ev-subst-integer-linear-expression :
      {m n : ℕ} (e : integer-linear-expression m)
      (L : tuple (integer-linear-expression n) m) (t : tuple (type-Ab A) n) →
      ev-integer-linear-expression A (subst-integer-linear-expression e L) t ＝
      ev-integer-linear-expression A e
        ( ev-tuple-integer-linear-expression A L t)
    compute-ev-subst-integer-linear-expression
      {m} (var-integer-linear-expression i) L t =
      compute-component-ev-tuple-integer-linear-expression m i L t
    compute-ev-subst-integer-linear-expression
      zero-integer-linear-expression L t =
      refl
    compute-ev-subst-integer-linear-expression
      ( add-integer-linear-expression e f) L t =
      ap-add-Ab A
        ( compute-ev-subst-integer-linear-expression e L t)
        ( compute-ev-subst-integer-linear-expression f L t)
    compute-ev-subst-integer-linear-expression
      ( neg-integer-linear-expression e) L t =
      ap (neg-Ab A) (compute-ev-subst-integer-linear-expression e L t)
    compute-ev-subst-integer-linear-expression
      ( mul-integer-linear-expression k e) L t =
      ap
        ( integer-multiple-Ab A k)
        ( compute-ev-subst-integer-linear-expression e L t)

    compute-ev-subst-tuple-integer-linear-expression :
      {k m n : ℕ} (E : tuple (integer-linear-expression m) k)
      (L : tuple (integer-linear-expression n) m) (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A
        ( subst-tuple-integer-linear-expression E L)
        ( t) ＝
      ev-tuple-integer-linear-expression A E
        ( ev-tuple-integer-linear-expression A L t)
    compute-ev-subst-tuple-integer-linear-expression empty-tuple L t = refl
    compute-ev-subst-tuple-integer-linear-expression (e ∷ E) L t =
      ap-binary _∷_
        ( compute-ev-subst-integer-linear-expression e L t)
        ( compute-ev-subst-tuple-integer-linear-expression E L t)
```

### Linear consequences of linear equations

If the coefficients of the expressions `E` are the coefficients of the
expressions `C` substituted with the expressions `L`, then the values of `E` at
`t` are the values of `C` at the values of `L` at `t`. In particular, the
values of `E` are determined by the values of `L`.

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    eq-ev-tuple-subst-eq-coefficients-integer-linear-expression :
      {k m n : ℕ} (E : tuple (integer-linear-expression n) k)
      (C : tuple (integer-linear-expression m) k)
      (L : tuple (integer-linear-expression n) m) →
      map-tuple coefficients-integer-linear-expression E ＝
      map-tuple
        ( coefficients-integer-linear-expression)
        ( subst-tuple-integer-linear-expression C L) →
      (t : tuple (type-Ab A) n) (s : tuple (type-Ab A) m) →
      ev-tuple-integer-linear-expression A L t ＝ s →
      ev-tuple-integer-linear-expression A E t ＝
      ev-tuple-integer-linear-expression A C s
    eq-ev-tuple-subst-eq-coefficients-integer-linear-expression E C L p t s q =
      ( eq-ev-tuple-eq-coefficients-integer-linear-expression A E
        ( subst-tuple-integer-linear-expression C L)
        ( p)
        ( t)) ∙
      ( compute-ev-subst-tuple-integer-linear-expression A C L t) ∙
      ( ap (ev-tuple-integer-linear-expression A C) q)

    is-zero-ev-tuple-subst-eq-coefficients-integer-linear-expression :
      {k m n : ℕ} (E : tuple (integer-linear-expression n) k)
      (C : tuple (integer-linear-expression m) k)
      (L : tuple (integer-linear-expression n) m) →
      map-tuple coefficients-integer-linear-expression E ＝
      map-tuple
        ( coefficients-integer-linear-expression)
        ( subst-tuple-integer-linear-expression C L) →
      (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A L t ＝ constant-tuple (zero-Ab A) →
      ev-tuple-integer-linear-expression A E t ＝ constant-tuple (zero-Ab A)
    is-zero-ev-tuple-subst-eq-coefficients-integer-linear-expression
      E C L p t q =
      ( eq-ev-tuple-subst-eq-coefficients-integer-linear-expression E C L p t
        ( constant-tuple (zero-Ab A))
        ( q)) ∙
      ( is-zero-ev-tuple-zero-integer-linear-expression A C)
```

### Linear consequences of linear equations up to a given expression

If the coefficients of the expressions `E` are the coefficients of the sums of
the expressions `F` and the expressions `C` substituted with the expressions
`L`, then `E` and `F` have the same values at every tuple at which the
expressions `L` vanish.

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    right-unit-law-add-tuple-Ab :
      {n : ℕ} (t : tuple (type-Ab A) n) →
      binary-map-tuple (add-Ab A) t (constant-tuple (zero-Ab A)) ＝ t
    right-unit-law-add-tuple-Ab empty-tuple = refl
    right-unit-law-add-tuple-Ab (x ∷ t) =
      ap-binary _∷_ (right-unit-law-add-Ab A x) (right-unit-law-add-tuple-Ab t)

    eq-ev-tuple-add-subst-eq-coefficients-integer-linear-expression :
      {k m n : ℕ} (E F : tuple (integer-linear-expression n) k)
      (C : tuple (integer-linear-expression m) k)
      (L : tuple (integer-linear-expression n) m) →
      map-tuple coefficients-integer-linear-expression E ＝
      map-tuple
        ( coefficients-integer-linear-expression)
        ( binary-map-tuple
          ( add-integer-linear-expression)
          ( F)
          ( subst-tuple-integer-linear-expression C L)) →
      (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A L t ＝ constant-tuple (zero-Ab A) →
      ev-tuple-integer-linear-expression A E t ＝
      ev-tuple-integer-linear-expression A F t
    eq-ev-tuple-add-subst-eq-coefficients-integer-linear-expression
      E F C L p t q =
      ( eq-ev-tuple-eq-coefficients-integer-linear-expression A E
        ( binary-map-tuple
          ( add-integer-linear-expression)
          ( F)
          ( subst-tuple-integer-linear-expression C L))
        ( p)
        ( t)) ∙
      ( compute-ev-add-tuple-integer-linear-expression A F
        ( subst-tuple-integer-linear-expression C L)
        ( t)) ∙
      ( ap
        ( binary-map-tuple
          ( add-Ab A)
          ( ev-tuple-integer-linear-expression A F t))
        ( is-zero-ev-tuple-subst-eq-coefficients-integer-linear-expression A
          ( subst-tuple-integer-linear-expression C L)
          ( C)
          ( L)
          ( refl)
          ( t)
          ( q))) ∙
      ( right-unit-law-add-tuple-Ab
        ( ev-tuple-integer-linear-expression A F t))
```

### The values of the tuple of variables

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-ev-weakening-integer-linear-expression :
      {n : ℕ} (e : integer-linear-expression n) (x : type-Ab A)
      (t : tuple (type-Ab A) n) →
      ev-integer-linear-expression A
        ( weakening-integer-linear-expression e)
        ( x ∷ t) ＝
      ev-integer-linear-expression A e t
    compute-ev-weakening-integer-linear-expression
      ( var-integer-linear-expression i) x t =
      refl
    compute-ev-weakening-integer-linear-expression
      zero-integer-linear-expression x t =
      refl
    compute-ev-weakening-integer-linear-expression
      ( add-integer-linear-expression e f) x t =
      ap-add-Ab A
        ( compute-ev-weakening-integer-linear-expression e x t)
        ( compute-ev-weakening-integer-linear-expression f x t)
    compute-ev-weakening-integer-linear-expression
      ( neg-integer-linear-expression e) x t =
      ap (neg-Ab A) (compute-ev-weakening-integer-linear-expression e x t)
    compute-ev-weakening-integer-linear-expression
      ( mul-integer-linear-expression k e) x t =
      ap
        ( integer-multiple-Ab A k)
        ( compute-ev-weakening-integer-linear-expression e x t)

    compute-ev-tuple-weakening-integer-linear-expression :
      {m n : ℕ} (E : tuple (integer-linear-expression n) m) (x : type-Ab A)
      (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A
        ( map-tuple weakening-integer-linear-expression E)
        ( x ∷ t) ＝
      ev-tuple-integer-linear-expression A E t
    compute-ev-tuple-weakening-integer-linear-expression empty-tuple x t = refl
    compute-ev-tuple-weakening-integer-linear-expression (e ∷ E) x t =
      ap-binary _∷_
        ( compute-ev-weakening-integer-linear-expression e x t)
        ( compute-ev-tuple-weakening-integer-linear-expression E x t)

    compute-ev-var-tuple-integer-linear-expression :
      {n : ℕ} (t : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A
        ( var-tuple-integer-linear-expression n)
        ( t) ＝
      t
    compute-ev-var-tuple-integer-linear-expression empty-tuple = refl
    compute-ev-var-tuple-integer-linear-expression {succ-ℕ n} (x ∷ t) =
      ap
        ( x ∷_)
        ( ( compute-ev-tuple-weakening-integer-linear-expression
            ( var-tuple-integer-linear-expression n)
            ( x)
            ( t)) ∙
          ( compute-ev-var-tuple-integer-linear-expression t))
```

### The value of an integer linear expression is additive in the tuple

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    preserves-add-ev-integer-linear-expression :
      {n : ℕ} (e : integer-linear-expression n) (t t' : tuple (type-Ab A) n) →
      ev-integer-linear-expression A e (binary-map-tuple (add-Ab A) t t') ＝
      add-Ab A
        ( ev-integer-linear-expression A e t)
        ( ev-integer-linear-expression A e t')
    preserves-add-ev-integer-linear-expression
      {n} (var-integer-linear-expression i) t t' =
      compute-component-binary-map-tuple (add-Ab A) n t t' i
    preserves-add-ev-integer-linear-expression
      zero-integer-linear-expression t t' =
      inv (left-unit-law-add-Ab A (zero-Ab A))
    preserves-add-ev-integer-linear-expression
      ( add-integer-linear-expression e f) t t' =
      ( ap-add-Ab A
        ( preserves-add-ev-integer-linear-expression e t t')
        ( preserves-add-ev-integer-linear-expression f t t')) ∙
      ( interchange-add-add-Ab A _ _ _ _)
    preserves-add-ev-integer-linear-expression
      ( neg-integer-linear-expression e) t t' =
      ( ap (neg-Ab A) (preserves-add-ev-integer-linear-expression e t t')) ∙
      ( distributive-neg-add-Ab A _ _)
    preserves-add-ev-integer-linear-expression
      ( mul-integer-linear-expression k e) t t' =
      ( ap
        ( integer-multiple-Ab A k)
        ( preserves-add-ev-integer-linear-expression e t t')) ∙
      ( left-distributive-integer-multiple-add-Ab A k _ _)

    preserves-add-ev-tuple-integer-linear-expression :
      {m n : ℕ} (E : tuple (integer-linear-expression n) m)
      (t t' : tuple (type-Ab A) n) →
      ev-tuple-integer-linear-expression A E
        ( binary-map-tuple (add-Ab A) t t') ＝
      binary-map-tuple
        ( add-Ab A)
        ( ev-tuple-integer-linear-expression A E t)
        ( ev-tuple-integer-linear-expression A E t')
    preserves-add-ev-tuple-integer-linear-expression empty-tuple t t' = refl
    preserves-add-ev-tuple-integer-linear-expression (e ∷ E) t t' =
      ap-binary _∷_
        ( preserves-add-ev-integer-linear-expression e t t')
        ( preserves-add-ev-tuple-integer-linear-expression E t t')
```

### Homomorphisms of abelian groups preserve the values of integer linear expressions

```agda
module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (f : hom-Ab A B)
  where

  abstract
    preserves-ev-integer-linear-expression-hom-Ab :
      {n : ℕ} (e : integer-linear-expression n) (t : tuple (type-Ab A) n) →
      map-hom-Ab A B f (ev-integer-linear-expression A e t) ＝
      ev-integer-linear-expression B e (map-tuple (map-hom-Ab A B f) t)
    preserves-ev-integer-linear-expression-hom-Ab
      {n} (var-integer-linear-expression i) t =
      inv (compute-component-map-tuple (map-hom-Ab A B f) n t i)
    preserves-ev-integer-linear-expression-hom-Ab
      zero-integer-linear-expression t =
      preserves-zero-hom-Ab A B f
    preserves-ev-integer-linear-expression-hom-Ab
      ( add-integer-linear-expression e e') t =
      ( preserves-add-hom-Ab A B f) ∙
      ( ap-add-Ab B
        ( preserves-ev-integer-linear-expression-hom-Ab e t)
        ( preserves-ev-integer-linear-expression-hom-Ab e' t))
    preserves-ev-integer-linear-expression-hom-Ab
      ( neg-integer-linear-expression e) t =
      ( preserves-negatives-hom-Ab A B f) ∙
      ( ap (neg-Ab B) (preserves-ev-integer-linear-expression-hom-Ab e t))
    preserves-ev-integer-linear-expression-hom-Ab
      ( mul-integer-linear-expression k e) t =
      ( preserves-integer-multiples-hom-Ab A B f k _) ∙
      ( ap
        ( integer-multiple-Ab B k)
        ( preserves-ev-integer-linear-expression-hom-Ab e t))

    preserves-ev-tuple-integer-linear-expression-hom-Ab :
      {m n : ℕ} (E : tuple (integer-linear-expression n) m)
      (t : tuple (type-Ab A) n) →
      map-tuple (map-hom-Ab A B f) (ev-tuple-integer-linear-expression A E t) ＝
      ev-tuple-integer-linear-expression B E (map-tuple (map-hom-Ab A B f) t)
    preserves-ev-tuple-integer-linear-expression-hom-Ab empty-tuple t = refl
    preserves-ev-tuple-integer-linear-expression-hom-Ab (e ∷ E) t =
      ap-binary _∷_
        ( preserves-ev-integer-linear-expression-hom-Ab e t)
        ( preserves-ev-tuple-integer-linear-expression-hom-Ab E t)
```
