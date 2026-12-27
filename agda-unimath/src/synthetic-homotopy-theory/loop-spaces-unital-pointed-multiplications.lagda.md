# Loop spaces of types with unital pointed multiplications

```agda
module synthetic-homotopy-theory.loop-spaces-unital-pointed-multiplications where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.universe-levels

open import structured-types.constant-pointed-maps
open import structured-types.h-spaces
open import structured-types.pointed-cartesian-product-types
open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cavallos-trick
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

A
{{#concept "unital pointed multiplication" Agda=unit-laws-pointed-mul-Pointed-Type}}
on a [pointed type](structured-types.pointed-types.md) `A` with base point `e`
is a [pointed map](structured-types.pointed-maps.md) `μ : A ×∗ A →∗ A`
equipped with [pointed homotopies](structured-types.pointed-homotopies.md)

```text
  μ (e , -) ~∗ id    and    μ (- , e) ~∗ id.
```

Every [H-space](structured-types.h-spaces.md) has a unital pointed
multiplication. The advantage of this presentation is that it is preserved by
any pointed functor that preserves products, such as the
[loop space](synthetic-homotopy-theory.loop-spaces.md) functor `Ω`. Thus `Ω A`
has two unital multiplications: concatenation and the operation

```text
  p ⋆ q := Ω μ (p , q).
```

Since `Ω μ` preserves concatenation, the unit laws imply that

```text
  p ⋆ q ＝ (p ∙ 1) ⋆ (1 ∙ q) ＝ (p ⋆ 1) ∙ (1 ⋆ q) ＝ p ∙ q
```

and likewise `p ⋆ q ＝ q ∙ p`. This is the
[Eckmann–Hilton argument](synthetic-homotopy-theory.eckmann-hilton-argument.md).
It follows that concatenation of loops in `A` is commutative, and that the loop
space functor sends the `n`-th power map of `μ` to the `n`-th
[power map of loops](synthetic-homotopy-theory.powers-of-loops.md).

## Definitions

### Unital pointed multiplications

```agda
module _
  {l : Level} (A : Pointed-Type l) (μ : (A ×∗ A) →∗ A)
  where

  left-unit-law-pointed-mul-Pointed-Type : UU l
  left-unit-law-pointed-mul-Pointed-Type =
    μ ∘∗ inr-product-Pointed-Type A A ~∗ id-pointed-map

  right-unit-law-pointed-mul-Pointed-Type : UU l
  right-unit-law-pointed-mul-Pointed-Type =
    μ ∘∗ inl-product-Pointed-Type A A ~∗ id-pointed-map

  unit-laws-pointed-mul-Pointed-Type : UU l
  unit-laws-pointed-mul-Pointed-Type =
    left-unit-law-pointed-mul-Pointed-Type ×
    right-unit-law-pointed-mul-Pointed-Type
```

### The unital pointed multiplication of an H-space

```agda
module _
  {l : Level} (M : H-Space l)
  where

  pointed-map-mul-H-Space :
    (pointed-type-H-Space M ×∗ pointed-type-H-Space M) →∗
    pointed-type-H-Space M
  pr1 pointed-map-mul-H-Space (x , y) = mul-H-Space M x y
  pr2 pointed-map-mul-H-Space = left-unit-law-mul-H-Space M (unit-H-Space M)

  unit-laws-pointed-map-mul-H-Space :
    unit-laws-pointed-mul-Pointed-Type
      ( pointed-type-H-Space M)
      ( pointed-map-mul-H-Space)
  pr1 (pr1 unit-laws-pointed-map-mul-H-Space) = left-unit-law-mul-H-Space M
  pr2 (pr1 unit-laws-pointed-map-mul-H-Space) = inv right-unit
  pr1 (pr2 unit-laws-pointed-map-mul-H-Space) = right-unit-law-mul-H-Space M
  pr2 (pr2 unit-laws-pointed-map-mul-H-Space) =
    coh-unit-laws-mul-H-Space M ∙ inv right-unit
```

### Concatenation of loops is a unital pointed multiplication

```agda
module _
  {l : Level} (A : Pointed-Type l)
  where

  pointed-map-mul-Ω : (Ω A ×∗ Ω A) →∗ Ω A
  pr1 pointed-map-mul-Ω (p , q) = mul-Ω A p q
  pr2 pointed-map-mul-Ω = refl

  unit-laws-pointed-map-mul-Ω :
    unit-laws-pointed-mul-Pointed-Type (Ω A) pointed-map-mul-Ω
  pr1 (pr1 unit-laws-pointed-map-mul-Ω) = left-unit-law-mul-Ω A
  pr2 (pr1 unit-laws-pointed-map-mul-Ω) = refl
  pr1 (pr2 unit-laws-pointed-map-mul-Ω) = right-unit-law-mul-Ω A
  pr2 (pr2 unit-laws-pointed-map-mul-Ω) = refl
```

### The multiplication on loops induced by a pointed multiplication

```agda
module _
  {l : Level} {A : Pointed-Type l} (μ : (A ×∗ A) →∗ A)
  where

  mul-Ω-pointed-mul : type-Ω A → type-Ω A → type-Ω A
  mul-Ω-pointed-mul p q = map-Ω μ (eq-pair p q)
```

### Power maps of pointed multiplications

The `n`-th power map is defined by `x⁰ := e` and `xⁿ⁺¹ := μ (xⁿ , x)`.

```agda
module _
  {l : Level} {A : Pointed-Type l} (μ : (A ×∗ A) →∗ A)
  where

  power-pointed-mul-Pointed-Type : ℕ → A →∗ A
  power-pointed-mul-Pointed-Type zero-ℕ = constant-pointed-map A A
  power-pointed-mul-Pointed-Type (succ-ℕ n) =
    μ ∘∗
    gap-product-Pointed-Type (power-pointed-mul-Pointed-Type n) id-pointed-map
```

### The pointed power maps of loops

```agda
pointed-map-power-nat-Ω :
  {l : Level} (n : ℕ) (A : Pointed-Type l) → Ω A →∗ Ω A
pr1 (pointed-map-power-nat-Ω n A) = power-nat-Ω n A
pr2 (pointed-map-power-nat-Ω n A) = power-nat-refl-Ω n A
```

## Properties

### The multiplication on loops induced by a unital pointed multiplication is concatenation

```agda
module _
  {l : Level} {A : Pointed-Type l}
  (μ : (A ×∗ A) →∗ A) (U : unit-laws-pointed-mul-Pointed-Type A μ)
  where

  compute-map-Ω-inl-unital-pointed-mul :
    (p : type-Ω A) →
    map-Ω μ (map-Ω (inl-product-Pointed-Type A A) p) ＝ p
  compute-map-Ω-inl-unital-pointed-mul p =
    ( inv (preserves-comp-map-Ω μ (inl-product-Pointed-Type A A) p)) ∙
    ( htpy-map-Ω
      ( μ ∘∗ inl-product-Pointed-Type A A)
      ( id-pointed-map)
      ( pr2 U)
      ( p)) ∙
    ( ap-id p)

  compute-map-Ω-inr-unital-pointed-mul :
    (q : type-Ω A) →
    map-Ω μ (map-Ω (inr-product-Pointed-Type A A) q) ＝ q
  compute-map-Ω-inr-unital-pointed-mul q =
    ( inv (preserves-comp-map-Ω μ (inr-product-Pointed-Type A A) q)) ∙
    ( htpy-map-Ω
      ( μ ∘∗ inr-product-Pointed-Type A A)
      ( id-pointed-map)
      ( pr1 U)
      ( q)) ∙
    ( ap-id q)

  compute-mul-Ω-unital-pointed-mul :
    (p q : type-Ω A) → mul-Ω-pointed-mul μ p q ＝ p ∙ q
  compute-mul-Ω-unital-pointed-mul p q =
    ( preserves-mul-map-Ω μ) ∙
    ( ap-binary
      ( _∙_)
      ( compute-map-Ω-inl-unital-pointed-mul p)
      ( compute-map-Ω-inr-unital-pointed-mul q))

  compute-mul-Ω-unital-pointed-mul' :
    (p q : type-Ω A) → mul-Ω-pointed-mul μ p q ＝ q ∙ p
  compute-mul-Ω-unital-pointed-mul' p q =
    ( ap
      ( map-Ω μ)
      ( triangle-eq-pair' p q ∙ ap (eq-pair refl q ∙_) right-unit)) ∙
    ( preserves-mul-map-Ω μ) ∙
    ( ap-binary
      ( _∙_)
      ( compute-map-Ω-inr-unital-pointed-mul q)
      ( compute-map-Ω-inl-unital-pointed-mul p))
```

### Concatenation of loops in a type with a unital pointed multiplication is commutative

```agda
  commutative-mul-Ω-unital-pointed-mul :
    (p q : type-Ω A) → p ∙ q ＝ q ∙ p
  commutative-mul-Ω-unital-pointed-mul p q =
    ( inv (compute-mul-Ω-unital-pointed-mul p q)) ∙
    ( compute-mul-Ω-unital-pointed-mul' p q)
```

### The loop space functor sends power maps to power maps

```agda
module _
  {l1 l2 l3 : Level}
  {S : Pointed-Type l1} {A : Pointed-Type l2} {B : Pointed-Type l3}
  where

  ap-map-gap-product :
    (f : type-Pointed-Type S → type-Pointed-Type A)
    (g : type-Pointed-Type S → type-Pointed-Type B)
    {x y : type-Pointed-Type S} (q : x ＝ y) →
    ap (λ s → (f s , g s)) q ＝ eq-pair (ap f q) (ap g q)
  ap-map-gap-product f g refl = refl

  compute-map-Ω-gap-product-Pointed-Type :
    (f : S →∗ A) (g : S →∗ B) (q : type-Ω S) →
    map-Ω (gap-product-Pointed-Type f g) q ＝
    eq-pair (map-Ω f q) (map-Ω g q)
  compute-map-Ω-gap-product-Pointed-Type (f , refl) (g , refl) =
    ap-map-gap-product f g

module _
  {l : Level} {A : Pointed-Type l}
  (μ : (A ×∗ A) →∗ A) (U : unit-laws-pointed-mul-Pointed-Type A μ)
  where

  compute-map-Ω-power-unital-pointed-mul :
    (n : ℕ) (q : type-Ω A) →
    map-Ω (power-pointed-mul-Pointed-Type μ n) q ＝ power-nat-Ω n A q
  compute-map-Ω-power-unital-pointed-mul zero-ℕ q = ap-const _ q
  compute-map-Ω-power-unital-pointed-mul (succ-ℕ n) q =
    ( preserves-comp-map-Ω μ
      ( gap-product-Pointed-Type
        ( power-pointed-mul-Pointed-Type μ n)
        ( id-pointed-map))
      ( q)) ∙
    ( ap
      ( map-Ω μ)
      ( compute-map-Ω-gap-product-Pointed-Type
        ( power-pointed-mul-Pointed-Type μ n)
        ( id-pointed-map)
        ( q))) ∙
    ( compute-mul-Ω-unital-pointed-mul μ U
      ( map-Ω (power-pointed-mul-Pointed-Type μ n) q)
      ( map-Ω id-pointed-map q)) ∙
    ( ap-binary
      ( _∙_)
      ( compute-map-Ω-power-unital-pointed-mul n q)
      ( ap-id q))
```

### The loop space functor sends power maps of loops to power maps of double loops

```agda
module _
  {l : Level} (A : Pointed-Type l)
  where

  htpy-power-pointed-map-mul-Ω :
    (n : ℕ) →
    map-pointed-map (power-pointed-mul-Pointed-Type (pointed-map-mul-Ω A) n) ~
    power-nat-Ω n A
  htpy-power-pointed-map-mul-Ω zero-ℕ ω = refl
  htpy-power-pointed-map-mul-Ω (succ-ℕ n) ω =
    ap (_∙ ω) (htpy-power-pointed-map-mul-Ω n ω)

  pointed-htpy-power-pointed-map-mul-Ω :
    (n : ℕ) →
    power-pointed-mul-Pointed-Type (pointed-map-mul-Ω A) n ~∗
    pointed-map-power-nat-Ω n A
  pointed-htpy-power-pointed-map-mul-Ω n =
    cavallos-trick-H-Space'
      ( Ω A)
      ( Ω-H-Space A)
      ( power-pointed-mul-Pointed-Type (pointed-map-mul-Ω A) n)
      ( pointed-map-power-nat-Ω n A)
      ( htpy-power-pointed-map-mul-Ω n)

  compute-map-Ω-power-nat-Ω :
    (n : ℕ) (α : type-Ω (Ω A)) →
    map-Ω (pointed-map-power-nat-Ω n A) α ＝ power-nat-Ω n (Ω A) α
  compute-map-Ω-power-nat-Ω n α =
    ( inv
      ( htpy-map-Ω
        ( power-pointed-mul-Pointed-Type (pointed-map-mul-Ω A) n)
        ( pointed-map-power-nat-Ω n A)
        ( pointed-htpy-power-pointed-map-mul-Ω n)
        ( α))) ∙
    ( compute-map-Ω-power-unital-pointed-mul
      ( pointed-map-mul-Ω A)
      ( unit-laws-pointed-map-mul-Ω A)
      ( n)
      ( α))
```

## See also

- [The Eckmann–Hilton argument](synthetic-homotopy-theory.eckmann-hilton-argument.md)
- [Cavallo's trick](synthetic-homotopy-theory.cavallos-trick.md), which we use
  to turn unpointed homotopies into pointed homotopies
