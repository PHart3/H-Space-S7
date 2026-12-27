# Integer matrices of odd determinant acting on abelian groups

```agda
module group-theory.integer-matrices-of-odd-determinant-abelian-groups where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.parity-integers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-linear-expressions-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups

open import lists.tuples
```

</details>

## Idea

Integers `a`, `b`, `c` and `d` act on pairs of elements of an
[abelian group](group-theory.abelian-groups.md) `A` by

```text
  (x , y) ↦ (ax + by , cx + dy).
```

Composing this map on either side with the map
`(u , v) ↦ (du - bv , av - cu)` gives multiplication by the determinant
`ad - bc`. Suppose that the determinant is odd, i.e., that `ad - bc - 1` is
[even](elementary-number-theory.parity-integers.md). Then the following hold:

- If `ax + by` and `cx + dy` are of the form `2w`, then so are `x` and `y`.
- For all `u` and `v` there are `x` and `y` such that `ax + by` and `cx + dy`
  differ from `u` and `v` by elements of the form `2w`.
- If `2u ＝ 0` and `2v ＝ 0`, then there are `x` and `y` such that `2x ＝ 0`,
  `2y ＝ 0`, `ax + by ＝ u` and `cx + dy ＝ v`.

## Definitions

### The action of an integer matrix and of its adjugate on an abelian group

```agda
module _
  {l : Level} (A : Ab l) (a b c d : ℤ)
  where

  first-map-integer-matrix-Ab : type-Ab A → type-Ab A → type-Ab A
  first-map-integer-matrix-Ab x y =
    add-Ab A (integer-multiple-Ab A a x) (integer-multiple-Ab A b y)

  second-map-integer-matrix-Ab : type-Ab A → type-Ab A → type-Ab A
  second-map-integer-matrix-Ab x y =
    add-Ab A (integer-multiple-Ab A c x) (integer-multiple-Ab A d y)

  first-map-adjugate-integer-matrix-Ab : type-Ab A → type-Ab A → type-Ab A
  first-map-adjugate-integer-matrix-Ab u v =
    add-Ab A
      ( integer-multiple-Ab A d u)
      ( neg-Ab A (integer-multiple-Ab A b v))

  second-map-adjugate-integer-matrix-Ab : type-Ab A → type-Ab A → type-Ab A
  second-map-adjugate-integer-matrix-Ab u v =
    add-Ab A
      ( integer-multiple-Ab A a v)
      ( neg-Ab A (integer-multiple-Ab A c u))
```

## Properties

### Integer multiples distribute over differences

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    left-distributive-integer-multiple-right-subtraction-Ab :
      (k : ℤ) (x y : type-Ab A) →
      integer-multiple-Ab A k (add-Ab A x (neg-Ab A y)) ＝
      add-Ab A
        ( integer-multiple-Ab A k x)
        ( neg-Ab A (integer-multiple-Ab A k y))
    left-distributive-integer-multiple-right-subtraction-Ab k x y =
      ( left-distributive-integer-multiple-add-Ab A k x (neg-Ab A y)) ∙
      ( ap
        ( add-Ab A (integer-multiple-Ab A k x))
        ( preserves-negatives-hom-Ab A A (hom-integer-multiple-Ab A k)))

    right-distributive-integer-multiple-diff-mul-Ab :
      (p q r s : ℤ) (x : type-Ab A) →
      add-Ab A
        ( integer-multiple-Ab A p (integer-multiple-Ab A q x))
        ( neg-Ab A (integer-multiple-Ab A r (integer-multiple-Ab A s x))) ＝
      integer-multiple-Ab A ((p *ℤ q) -ℤ (r *ℤ s)) x
    right-distributive-integer-multiple-diff-mul-Ab p q r s x =
      inv
        ( ( distributive-integer-multiple-add-Ab A x
            ( p *ℤ q)
            ( neg-ℤ (r *ℤ s))) ∙
          ( ap-binary
            ( add-Ab A)
            ( integer-multiple-mul-Ab A p q x)
            ( ( integer-multiple-neg-Ab A (r *ℤ s) x) ∙
              ( ap (neg-Ab A) (integer-multiple-mul-Ab A r s x)))))

    is-zero-integer-multiple-two-diff-integer-multiple-Ab :
      (m n : ℤ) (x y : type-Ab A) →
      integer-multiple-Ab A (int-ℕ 2) x ＝ zero-Ab A →
      integer-multiple-Ab A (int-ℕ 2) y ＝ zero-Ab A →
      integer-multiple-Ab A
        ( int-ℕ 2)
        ( add-Ab A
          ( integer-multiple-Ab A m x)
          ( neg-Ab A (integer-multiple-Ab A n y))) ＝
      zero-Ab A
    is-zero-integer-multiple-two-diff-integer-multiple-Ab m n x y r s =
      ( left-distributive-integer-multiple-right-subtraction-Ab
        ( int-ℕ 2)
        ( _)
        ( _)) ∙
      ( ap-binary
        ( λ s t → add-Ab A s (neg-Ab A t))
        ( ( swap-integer-multiple-Ab A (int-ℕ 2) m x) ∙
          ( ap (integer-multiple-Ab A m) r) ∙
          ( right-zero-law-integer-multiple-Ab A m))
        ( ( swap-integer-multiple-Ab A (int-ℕ 2) n y) ∙
          ( ap (integer-multiple-Ab A n) s) ∙
          ( right-zero-law-integer-multiple-Ab A n))) ∙
      ( right-inverse-law-add-Ab A (zero-Ab A))
```

### The action of an integer matrix and of its adjugate compose to multiplication by the determinant

```agda
module _
  {l : Level} (A : Ab l) (a b c d : ℤ)
  where

  abstract
    compute-first-map-integer-matrix-adjugate-Ab :
      (u v : type-Ab A) →
      first-map-integer-matrix-Ab A a b c d
        ( first-map-adjugate-integer-matrix-Ab A a b c d u v)
        ( second-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      integer-multiple-Ab A ((a *ℤ d) -ℤ (b *ℤ c)) u
    compute-first-map-integer-matrix-adjugate-Ab u v =
      ( ap-binary
        ( add-Ab A)
        ( ( left-distributive-integer-multiple-right-subtraction-Ab A a _ _) ∙
          ( ap
            ( λ t →
              add-Ab A
                ( integer-multiple-Ab A a (integer-multiple-Ab A d u))
                ( neg-Ab A t))
            ( swap-integer-multiple-Ab A a b v)))
        ( left-distributive-integer-multiple-right-subtraction-Ab A b _ _)) ∙
      ( eq-ev-eq-coefficients-integer-linear-expression A
        ( add-integer-linear-expression
          ( add-integer-linear-expression
            ( var-zero-integer-linear-expression)
            ( neg-integer-linear-expression var-one-integer-linear-expression))
          ( add-integer-linear-expression
            ( var-one-integer-linear-expression)
            ( neg-integer-linear-expression
              ( var-two-integer-linear-expression))))
        ( add-integer-linear-expression
          ( var-zero-integer-linear-expression)
          ( neg-integer-linear-expression var-two-integer-linear-expression))
        ( refl)
        ( integer-multiple-Ab A a (integer-multiple-Ab A d u) ∷
          integer-multiple-Ab A b (integer-multiple-Ab A a v) ∷
          integer-multiple-Ab A b (integer-multiple-Ab A c u) ∷
          empty-tuple)) ∙
      ( right-distributive-integer-multiple-diff-mul-Ab A a d b c u)

    compute-second-map-integer-matrix-adjugate-Ab :
      (u v : type-Ab A) →
      second-map-integer-matrix-Ab A a b c d
        ( first-map-adjugate-integer-matrix-Ab A a b c d u v)
        ( second-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      integer-multiple-Ab A ((a *ℤ d) -ℤ (b *ℤ c)) v
    compute-second-map-integer-matrix-adjugate-Ab u v =
      ( ap-binary
        ( add-Ab A)
        ( ( left-distributive-integer-multiple-right-subtraction-Ab A c _ _) ∙
          ( ap
            ( λ t →
              add-Ab A
                ( t)
                ( neg-Ab A
                  ( integer-multiple-Ab A c (integer-multiple-Ab A b v))))
            ( swap-integer-multiple-Ab A c d u)))
        ( left-distributive-integer-multiple-right-subtraction-Ab A d _ _)) ∙
      ( eq-ev-eq-coefficients-integer-linear-expression A
        ( add-integer-linear-expression
          ( add-integer-linear-expression
            ( var-zero-integer-linear-expression)
            ( neg-integer-linear-expression var-one-integer-linear-expression))
          ( add-integer-linear-expression
            ( var-two-integer-linear-expression)
            ( neg-integer-linear-expression
              ( var-zero-integer-linear-expression))))
        ( add-integer-linear-expression
          ( var-two-integer-linear-expression)
          ( neg-integer-linear-expression var-one-integer-linear-expression))
        ( refl)
        ( integer-multiple-Ab A d (integer-multiple-Ab A c u) ∷
          integer-multiple-Ab A c (integer-multiple-Ab A b v) ∷
          integer-multiple-Ab A d (integer-multiple-Ab A a v) ∷
          empty-tuple)) ∙
      ( right-distributive-integer-multiple-diff-mul-Ab A d a c b v) ∙
      ( ap
        ( λ t → integer-multiple-Ab A t v)
        ( ap-diff-ℤ (commutative-mul-ℤ d a) (commutative-mul-ℤ c b)))

    compute-first-map-adjugate-integer-matrix-Ab :
      (x y : type-Ab A) →
      first-map-adjugate-integer-matrix-Ab A a b c d
        ( first-map-integer-matrix-Ab A a b c d x y)
        ( second-map-integer-matrix-Ab A a b c d x y) ＝
      integer-multiple-Ab A ((a *ℤ d) -ℤ (b *ℤ c)) x
    compute-first-map-adjugate-integer-matrix-Ab x y =
      ( ap-binary
        ( λ s t → add-Ab A s (neg-Ab A t))
        ( ( left-distributive-integer-multiple-add-Ab A d _ _) ∙
          ( ap
            ( add-Ab A (integer-multiple-Ab A d (integer-multiple-Ab A a x)))
            ( swap-integer-multiple-Ab A d b y)))
        ( left-distributive-integer-multiple-add-Ab A b _ _)) ∙
      ( eq-ev-eq-coefficients-integer-linear-expression A
        ( add-integer-linear-expression
          ( add-integer-linear-expression
            ( var-zero-integer-linear-expression)
            ( var-one-integer-linear-expression))
          ( neg-integer-linear-expression
            ( add-integer-linear-expression
              ( var-two-integer-linear-expression)
              ( var-one-integer-linear-expression))))
        ( add-integer-linear-expression
          ( var-zero-integer-linear-expression)
          ( neg-integer-linear-expression var-two-integer-linear-expression))
        ( refl)
        ( integer-multiple-Ab A d (integer-multiple-Ab A a x) ∷
          integer-multiple-Ab A b (integer-multiple-Ab A d y) ∷
          integer-multiple-Ab A b (integer-multiple-Ab A c x) ∷
          empty-tuple)) ∙
      ( right-distributive-integer-multiple-diff-mul-Ab A d a b c x) ∙
      ( ap
        ( λ t → integer-multiple-Ab A t x)
        ( ap-diff-ℤ (commutative-mul-ℤ d a) (refl {x = b *ℤ c})))

    compute-second-map-adjugate-integer-matrix-Ab :
      (x y : type-Ab A) →
      second-map-adjugate-integer-matrix-Ab A a b c d
        ( first-map-integer-matrix-Ab A a b c d x y)
        ( second-map-integer-matrix-Ab A a b c d x y) ＝
      integer-multiple-Ab A ((a *ℤ d) -ℤ (b *ℤ c)) y
    compute-second-map-adjugate-integer-matrix-Ab x y =
      ( ap-binary
        ( λ s t → add-Ab A s (neg-Ab A t))
        ( ( left-distributive-integer-multiple-add-Ab A a _ _) ∙
          ( ap
            ( λ t →
              add-Ab A t (integer-multiple-Ab A a (integer-multiple-Ab A d y)))
            ( swap-integer-multiple-Ab A a c x)))
        ( left-distributive-integer-multiple-add-Ab A c _ _)) ∙
      ( eq-ev-eq-coefficients-integer-linear-expression A
        ( add-integer-linear-expression
          ( add-integer-linear-expression
            ( var-zero-integer-linear-expression)
            ( var-one-integer-linear-expression))
          ( neg-integer-linear-expression
            ( add-integer-linear-expression
              ( var-zero-integer-linear-expression)
              ( var-two-integer-linear-expression))))
        ( add-integer-linear-expression
          ( var-one-integer-linear-expression)
          ( neg-integer-linear-expression var-two-integer-linear-expression))
        ( refl)
        ( integer-multiple-Ab A c (integer-multiple-Ab A a x) ∷
          integer-multiple-Ab A a (integer-multiple-Ab A d y) ∷
          integer-multiple-Ab A c (integer-multiple-Ab A b y) ∷
          empty-tuple)) ∙
      ( right-distributive-integer-multiple-diff-mul-Ab A a d c b y) ∙
      ( ap
        ( λ t → integer-multiple-Ab A t y)
        ( ap-diff-ℤ (refl {x = a *ℤ d}) (commutative-mul-ℤ c b)))
```

### Integer matrices acting on multiples of an element

```agda
module _
  {l : Level} (A : Ab l) (a b c d : ℤ) (s t : ℤ) (g : type-Ab A)
  where

  abstract
    compute-first-map-integer-matrix-integer-multiple-Ab :
      first-map-integer-matrix-Ab A a b c d
        ( integer-multiple-Ab A s g)
        ( integer-multiple-Ab A t g) ＝
      integer-multiple-Ab A ((a *ℤ s) +ℤ (b *ℤ t)) g
    compute-first-map-integer-matrix-integer-multiple-Ab =
      inv
        ( ( distributive-integer-multiple-add-Ab A g (a *ℤ s) (b *ℤ t)) ∙
          ( ap-binary
            ( add-Ab A)
            ( integer-multiple-mul-Ab A a s g)
            ( integer-multiple-mul-Ab A b t g)))

    compute-second-map-integer-matrix-integer-multiple-Ab :
      second-map-integer-matrix-Ab A a b c d
        ( integer-multiple-Ab A s g)
        ( integer-multiple-Ab A t g) ＝
      integer-multiple-Ab A ((c *ℤ s) +ℤ (d *ℤ t)) g
    compute-second-map-integer-matrix-integer-multiple-Ab =
      inv
        ( ( distributive-integer-multiple-add-Ab A g (c *ℤ s) (d *ℤ t)) ∙
          ( ap-binary
            ( add-Ab A)
            ( integer-multiple-mul-Ab A c s g)
            ( integer-multiple-mul-Ab A d t g)))
```

### Even multiples are multiples of two

```agda
module _
  {l : Level} (A : Ab l) (n : ℤ) (K : is-even-ℤ n)
  where

  abstract
    eq-integer-multiple-two-is-even-Ab :
      (x : type-Ab A) →
      integer-multiple-Ab A n x ＝
      integer-multiple-Ab A (int-ℕ 2) (integer-multiple-Ab A (pr1 K) x)
    eq-integer-multiple-two-is-even-Ab x =
      ( ap (λ k → integer-multiple-Ab A k x) (inv (pr2 K))) ∙
      ( integer-multiple-mul-Ab A (pr1 K) (int-ℕ 2) x) ∙
      ( swap-integer-multiple-Ab A (pr1 K) (int-ℕ 2) x)
```

### Multiplication by an odd integer

```agda
module _
  {l : Level} (A : Ab l) (n : ℤ) (K : is-even-ℤ (pred-ℤ n))
  where

  abstract
    compute-integer-multiple-is-even-pred-Ab :
      (x : type-Ab A) →
      integer-multiple-Ab A n x ＝
      add-Ab A
        ( integer-multiple-Ab A
          ( int-ℕ 2)
          ( integer-multiple-Ab A (pr1 K) x))
        ( x)
    compute-integer-multiple-is-even-pred-Ab x =
      ( ap
        ( λ t → integer-multiple-Ab A t x)
        ( ( inv (is-section-pred-ℤ n)) ∙ (ap succ-ℤ (inv (pr2 K))))) ∙
      ( integer-multiple-succ-Ab A (pr1 K *ℤ int-ℕ 2) x) ∙
      ( ap
        ( λ t → add-Ab A t x)
        ( ( integer-multiple-mul-Ab A (pr1 K) (int-ℕ 2) x) ∙
          ( swap-integer-multiple-Ab A (pr1 K) (int-ℕ 2) x)))
```

### Integer matrices of odd determinant reflect divisibility by two

```agda
module _
  {l : Level} (A : Ab l) (a b c d : ℤ)
  (K : is-even-ℤ (pred-ℤ ((a *ℤ d) -ℤ (b *ℤ c))))
  where

  abstract
    eq-integer-multiple-two-is-even-pred-Ab :
      (x z : type-Ab A) →
      integer-multiple-Ab A ((a *ℤ d) -ℤ (b *ℤ c)) x ＝
      integer-multiple-Ab A (int-ℕ 2) z →
      integer-multiple-Ab A
        ( int-ℕ 2)
        ( add-Ab A z (neg-Ab A (integer-multiple-Ab A (pr1 K) x))) ＝
      x
    eq-integer-multiple-two-is-even-pred-Ab x z p =
      ( left-distributive-integer-multiple-right-subtraction-Ab A
        ( int-ℕ 2)
        ( z)
        ( integer-multiple-Ab A (pr1 K) x)) ∙
      ( ap
        ( λ t →
          add-Ab A
            ( t)
            ( neg-Ab A
              ( integer-multiple-Ab A
                ( int-ℕ 2)
                ( integer-multiple-Ab A (pr1 K) x))))
        ( ( inv p) ∙
          ( compute-integer-multiple-is-even-pred-Ab A
            ( (a *ℤ d) -ℤ (b *ℤ c))
            ( K)
            ( x)))) ∙
      ( eq-ev-eq-coefficients-integer-linear-expression A
        ( add-integer-linear-expression
          ( add-integer-linear-expression
            ( var-zero-integer-linear-expression)
            ( var-one-integer-linear-expression))
          ( neg-integer-linear-expression var-zero-integer-linear-expression))
        ( var-one-integer-linear-expression)
        ( refl)
        ( integer-multiple-Ab A (int-ℕ 2) (integer-multiple-Ab A (pr1 K) x) ∷
          x ∷
          empty-tuple))

    is-integer-multiple-two-is-integer-multiple-two-map-integer-matrix-Ab :
      (x y w w' : type-Ab A) →
      first-map-integer-matrix-Ab A a b c d x y ＝
      integer-multiple-Ab A (int-ℕ 2) w →
      second-map-integer-matrix-Ab A a b c d x y ＝
      integer-multiple-Ab A (int-ℕ 2) w' →
      Σ (type-Ab A) (λ z → integer-multiple-Ab A (int-ℕ 2) z ＝ x) ×
      Σ (type-Ab A) (λ z → integer-multiple-Ab A (int-ℕ 2) z ＝ y)
    pr1
      ( is-integer-multiple-two-is-integer-multiple-two-map-integer-matrix-Ab
        x y w w' p q) =
      ( _ ,
        eq-integer-multiple-two-is-even-pred-Ab x
          ( first-map-adjugate-integer-matrix-Ab A a b c d w w')
          ( ( inv
              ( compute-first-map-adjugate-integer-matrix-Ab A a b c d x y)) ∙
            ( ap-binary (first-map-adjugate-integer-matrix-Ab A a b c d) p q) ∙
            ( inv
              ( ( left-distributive-integer-multiple-right-subtraction-Ab A
                  ( int-ℕ 2)
                  ( _)
                  ( _)) ∙
                ( ap-binary
                  ( λ s t → add-Ab A s (neg-Ab A t))
                  ( swap-integer-multiple-Ab A (int-ℕ 2) d w)
                  ( swap-integer-multiple-Ab A (int-ℕ 2) b w'))))))
    pr2
      ( is-integer-multiple-two-is-integer-multiple-two-map-integer-matrix-Ab
        x y w w' p q) =
      ( _ ,
        eq-integer-multiple-two-is-even-pred-Ab y
          ( second-map-adjugate-integer-matrix-Ab A a b c d w w')
          ( ( inv
              ( compute-second-map-adjugate-integer-matrix-Ab A a b c d x y)) ∙
            ( ap-binary (second-map-adjugate-integer-matrix-Ab A a b c d) p q) ∙
            ( inv
              ( ( left-distributive-integer-multiple-right-subtraction-Ab A
                  ( int-ℕ 2)
                  ( _)
                  ( _)) ∙
                ( ap-binary
                  ( λ s t → add-Ab A s (neg-Ab A t))
                  ( swap-integer-multiple-Ab A (int-ℕ 2) a w')
                  ( swap-integer-multiple-Ab A (int-ℕ 2) c w))))))
```

### Integer matrices of odd determinant are surjective up to multiples of two

```agda
module _
  {l : Level} (A : Ab l) (a b c d : ℤ)
  (K : is-even-ℤ (pred-ℤ ((a *ℤ d) -ℤ (b *ℤ c))))
  (u v : type-Ab A)
  where

  abstract
    compute-first-map-integer-matrix-adjugate-is-even-pred-Ab :
      first-map-integer-matrix-Ab A a b c d
        ( first-map-adjugate-integer-matrix-Ab A a b c d u v)
        ( second-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      add-Ab A
        ( integer-multiple-Ab A
          ( int-ℕ 2)
          ( integer-multiple-Ab A (pr1 K) u))
        ( u)
    compute-first-map-integer-matrix-adjugate-is-even-pred-Ab =
      ( compute-first-map-integer-matrix-adjugate-Ab A a b c d u v) ∙
      ( compute-integer-multiple-is-even-pred-Ab A
        ( (a *ℤ d) -ℤ (b *ℤ c))
        ( K)
        ( u))

    compute-second-map-integer-matrix-adjugate-is-even-pred-Ab :
      second-map-integer-matrix-Ab A a b c d
        ( first-map-adjugate-integer-matrix-Ab A a b c d u v)
        ( second-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      add-Ab A
        ( integer-multiple-Ab A
          ( int-ℕ 2)
          ( integer-multiple-Ab A (pr1 K) v))
        ( v)
    compute-second-map-integer-matrix-adjugate-is-even-pred-Ab =
      ( compute-second-map-integer-matrix-adjugate-Ab A a b c d u v) ∙
      ( compute-integer-multiple-is-even-pred-Ab A
        ( (a *ℤ d) -ℤ (b *ℤ c))
        ( K)
        ( v))
```

### Integer matrices of odd determinant are surjective on elements of order two

```agda
module _
  {l : Level} (A : Ab l) (a b c d : ℤ)
  (K : is-even-ℤ (pred-ℤ ((a *ℤ d) -ℤ (b *ℤ c))))
  (u v : type-Ab A)
  (p : integer-multiple-Ab A (int-ℕ 2) u ＝ zero-Ab A)
  (q : integer-multiple-Ab A (int-ℕ 2) v ＝ zero-Ab A)
  where

  abstract
    is-zero-integer-multiple-two-first-map-adjugate-integer-matrix-Ab :
      integer-multiple-Ab A
        ( int-ℕ 2)
        ( first-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      zero-Ab A
    is-zero-integer-multiple-two-first-map-adjugate-integer-matrix-Ab =
      is-zero-integer-multiple-two-diff-integer-multiple-Ab A d b u v p q

    is-zero-integer-multiple-two-second-map-adjugate-integer-matrix-Ab :
      integer-multiple-Ab A
        ( int-ℕ 2)
        ( second-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      zero-Ab A
    is-zero-integer-multiple-two-second-map-adjugate-integer-matrix-Ab =
      is-zero-integer-multiple-two-diff-integer-multiple-Ab A a c v u q p

    compute-first-map-integer-matrix-adjugate-is-zero-integer-multiple-two-Ab :
      first-map-integer-matrix-Ab A a b c d
        ( first-map-adjugate-integer-matrix-Ab A a b c d u v)
        ( second-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      u
    compute-first-map-integer-matrix-adjugate-is-zero-integer-multiple-two-Ab =
      ( compute-first-map-integer-matrix-adjugate-is-even-pred-Ab A a b c d K
        ( u)
        ( v)) ∙
      ( ap
        ( λ t → add-Ab A t u)
        ( ( swap-integer-multiple-Ab A (int-ℕ 2) (pr1 K) u) ∙
          ( ap (integer-multiple-Ab A (pr1 K)) p) ∙
          ( right-zero-law-integer-multiple-Ab A (pr1 K)))) ∙
      ( left-unit-law-add-Ab A u)

    compute-second-map-integer-matrix-adjugate-is-zero-integer-multiple-two-Ab :
      second-map-integer-matrix-Ab A a b c d
        ( first-map-adjugate-integer-matrix-Ab A a b c d u v)
        ( second-map-adjugate-integer-matrix-Ab A a b c d u v) ＝
      v
    compute-second-map-integer-matrix-adjugate-is-zero-integer-multiple-two-Ab =
      ( compute-second-map-integer-matrix-adjugate-is-even-pred-Ab A a b c d K
        ( u)
        ( v)) ∙
      ( ap
        ( λ t → add-Ab A t v)
        ( ( swap-integer-multiple-Ab A (int-ℕ 2) (pr1 K) v) ∙
          ( ap (integer-multiple-Ab A (pr1 K)) q) ∙
          ( right-zero-law-integer-multiple-Ab A (pr1 K)))) ∙
      ( left-unit-law-add-Ab A v)
```
