# Cohomology of finite Seifert types

```agda
module synthetic-homotopy-theory.cohomology-finite-seifert-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-coproduct-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.propositional-truncations
open import foundation.surjective-maps
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-linear-expressions-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups

open import linear-algebra.constant-tuples

open import lists.concatenation-tuples
open import lists.functoriality-tuples
open import lists.tuples

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cohomology-circle
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-coproduct-types
open import synthetic-homotopy-theory.cohomology-pants-graph
open import synthetic-homotopy-theory.cohomology-products-with-circle
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.wedges-of-pointed-types
```

</details>

## Idea

The [finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(p , q , r)` is the pushout of the span

```text
          f                           g
  W × 𝕊¹ <--- (T² + T²) + T² ---> (𝕊¹ + 𝕊¹) + 𝕊¹,
```

where `W` is the pants graph and `T²` is the torus `𝕊¹ × 𝕊¹`. We compute its
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
with coefficients in an [abelian group](group-theory.abelian-groups.md) `A`
from the Mayer–Vietoris sequence of this pushout. Write `Γ := H¹(𝕊¹ ; A)`.

A class in `H¹(W × 𝕊¹ ; A)` is determined by its restrictions `u`, `v` and `h`
to the two circles of the pants graph and to the circle of the second factor.
A class in `H¹((𝕊¹ + 𝕊¹) + 𝕊¹ ; A)` is determined by its restrictions `x`, `y`
and `z` to the three circles, and a class in `H¹((T² + T²) + T² ; A)` is
determined by its restrictions to the two axes of each of the three tori. In
these coordinates the difference map of the Mayer–Vietoris sequence is

```text
  L (u , v , h , x , y , z) =
    (x - u , px - h , y - v , qy - h , (u + v) + (1 - r)z , rz - h).
```

Consequently:

- Restriction to the vertices of the span identifies `H¹(M(p , q , r) ; A)`
  with the kernel of `L`.
- The connecting homomorphism `H¹((T² + T²) + T² ; A) → H²(M(p , q , r) ; A)`
  is surjective, and its kernel is the image of `L`.
- The connecting homomorphism `H²((T² + T²) + T² ; A) → H³(M(p , q , r) ; A)`
  is surjective. The group `H²(T² ; A)` is `Γ`, and in these coordinates the
  kernel consists of the triples `(a , b , c)` such that `a + b + c = 0`. Hence
  `H³(M(p , q , r) ; A)` is `Γ`.
- The groups `Hⁿ(M(p , q , r) ; A)` are trivial for `n ≥ 4`.

## Definitions

### The circles in the types of the span of a finite Seifert type

```agda
circle-tuple-product-pants-graph-𝕊¹ : tuple (𝕊¹ → pants-graph × 𝕊¹) 3
circle-tuple-product-pants-graph-𝕊¹ =
  ( left-axis-product-𝕊¹ ∘ first-boundary-map-pants-graph) ∷
  ( left-axis-product-𝕊¹ ∘ second-boundary-map-pants-graph) ∷
  ( right-axis-product-𝕊¹ point-pants-graph) ∷
  empty-tuple

circle-tuple-coproduct-three-𝕊¹ : tuple (𝕊¹ → (𝕊¹ + 𝕊¹) + 𝕊¹) 3
circle-tuple-coproduct-three-𝕊¹ = (inl ∘ inl) ∷ (inl ∘ inr) ∷ inr ∷ empty-tuple

circle-tuple-coproduct-three-torus :
  tuple (𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) 6
circle-tuple-coproduct-three-torus =
  ( inl ∘ inl ∘ left-axis-product-𝕊¹) ∷
  ( inl ∘ inl ∘ right-axis-product-𝕊¹ base-𝕊¹) ∷
  ( inl ∘ inr ∘ left-axis-product-𝕊¹) ∷
  ( inl ∘ inr ∘ right-axis-product-𝕊¹ base-𝕊¹) ∷
  ( inr ∘ left-axis-product-𝕊¹) ∷
  ( inr ∘ right-axis-product-𝕊¹ base-𝕊¹) ∷
  empty-tuple
```

### The coordinates of cohomology classes of degree one on the types of the span

```agda
module _
  {l : Level} (A : Ab l)
  where

  coordinates-vertices-cohomology-Ab-finite-Seifert-type :
    type-cohomology-Ab (pants-graph × 𝕊¹) A 1 ×
    type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 1 →
    tuple (type-cohomology-Ab 𝕊¹ A 1) 6
  coordinates-vertices-cohomology-Ab-finite-Seifert-type (a , b) =
    concat-tuple
      ( map-tuple-precomp-cohomology-Ab A 1
        ( circle-tuple-product-pants-graph-𝕊¹)
        ( a))
      ( map-tuple-precomp-cohomology-Ab A 1 circle-tuple-coproduct-three-𝕊¹ b)

  map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type :
    tuple (type-cohomology-Ab 𝕊¹ A 1) 6 →
    type-cohomology-Ab (pants-graph × 𝕊¹) A 1 ×
    type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 1
  map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
    ( u ∷ v ∷ h ∷ x ∷ y ∷ z ∷ empty-tuple) =
    ( map-add-projections-cohomology-Ab-product-𝕊¹ pants-graph A 1
        ( map-inv-restriction-boundary-cohomology-Ab-pants-graph A 1 (u , v) ,
          h) ,
      map-inv-cohomology-Ab-coproduct-three 𝕊¹ 𝕊¹ 𝕊¹ A 1 x y z)

  coordinates-tori-cohomology-Ab-finite-Seifert-type :
    type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 1 →
    tuple (type-cohomology-Ab 𝕊¹ A 1) 6
  coordinates-tori-cohomology-Ab-finite-Seifert-type =
    map-tuple-precomp-cohomology-Ab A 1 circle-tuple-coproduct-three-torus

  map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type :
    tuple (type-cohomology-Ab 𝕊¹ A 1) 6 →
    type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 1
  map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
    ( l1 ∷ r1 ∷ l2 ∷ r2 ∷ l3 ∷ r3 ∷ empty-tuple) =
    map-inv-cohomology-Ab-coproduct-three (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) A 1
      ( map-add-projections-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 (l1 , r1))
      ( map-add-projections-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 (l2 , r2))
      ( map-add-projections-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 (l3 , r3))
```

### The difference map in coordinates

```agda
difference-integer-linear-expression-finite-Seifert-type :
  (p q r : ℤ) → tuple (integer-linear-expression 6) 6
difference-integer-linear-expression-finite-Seifert-type p q r =
  ( add-integer-linear-expression
    ( neg-integer-linear-expression var-zero-integer-linear-expression)
    ( var-three-integer-linear-expression)) ∷
  ( add-integer-linear-expression
    ( neg-integer-linear-expression var-two-integer-linear-expression)
    ( mul-integer-linear-expression p var-three-integer-linear-expression)) ∷
  ( add-integer-linear-expression
    ( neg-integer-linear-expression var-one-integer-linear-expression)
    ( var-four-integer-linear-expression)) ∷
  ( add-integer-linear-expression
    ( neg-integer-linear-expression var-two-integer-linear-expression)
    ( mul-integer-linear-expression q var-four-integer-linear-expression)) ∷
  ( add-integer-linear-expression
    ( neg-integer-linear-expression
      ( neg-integer-linear-expression
        ( add-integer-linear-expression
          ( var-zero-integer-linear-expression)
          ( var-one-integer-linear-expression))))
    ( mul-integer-linear-expression
      ( one-ℤ -ℤ r)
      ( var-five-integer-linear-expression))) ∷
  ( add-integer-linear-expression
    ( neg-integer-linear-expression var-two-integer-linear-expression)
    ( mul-integer-linear-expression r var-five-integer-linear-expression)) ∷
  empty-tuple
```

## Properties

### Restrictions to the axes of classes pulled back along maps from the torus to the circle

```agda
module _
  {l1 l2 : Level} {Y : UU l1} (A : Ab l2) (j : 𝕊¹ → Y)
  (b : type-cohomology-Ab Y A 1)
  where

  abstract
    compute-left-axis-map-precomp-cohomology-Ab-map-torus-𝕊¹ :
      (s n : ℤ) →
      map-precomp-cohomology-Ab
        ( j ∘ map-torus-𝕊¹ s n ∘ left-axis-product-𝕊¹)
        ( A)
        ( 1)
        ( b) ＝
      integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( s)
        ( map-precomp-cohomology-Ab j A 1 b)
    compute-left-axis-map-precomp-cohomology-Ab-map-torus-𝕊¹ s n =
      ( preserves-comp-map-precomp-cohomology-Ab j
        ( map-torus-𝕊¹ s n ∘ left-axis-product-𝕊¹)
        ( A)
        ( 1)
        ( b)) ∙
      ( preserves-comp-map-precomp-cohomology-Ab
        ( map-torus-𝕊¹ s n)
        ( left-axis-product-𝕊¹)
        ( A)
        ( 1)
        ( _)) ∙
      ( ap
        ( pr1)
        ( compute-restriction-axes-map-precomp-cohomology-Ab-map-torus-𝕊¹ A
          ( s)
          ( n)
          ( _)))

    compute-right-axis-map-precomp-cohomology-Ab-map-torus-𝕊¹ :
      (s n : ℤ) →
      map-precomp-cohomology-Ab
        ( j ∘ map-torus-𝕊¹ s n ∘ right-axis-product-𝕊¹ base-𝕊¹)
        ( A)
        ( 1)
        ( b) ＝
      integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( n)
        ( map-precomp-cohomology-Ab j A 1 b)
    compute-right-axis-map-precomp-cohomology-Ab-map-torus-𝕊¹ s n =
      ( preserves-comp-map-precomp-cohomology-Ab j
        ( map-torus-𝕊¹ s n ∘ right-axis-product-𝕊¹ base-𝕊¹)
        ( A)
        ( 1)
        ( b)) ∙
      ( preserves-comp-map-precomp-cohomology-Ab
        ( map-torus-𝕊¹ s n)
        ( right-axis-product-𝕊¹ base-𝕊¹)
        ( A)
        ( 1)
        ( _)) ∙
      ( ap
        ( pr2)
        ( compute-restriction-axes-map-precomp-cohomology-Ab-map-torus-𝕊¹ A
          ( s)
          ( n)
          ( _)))

    compute-left-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ :
      (n : ℤ) →
      map-precomp-cohomology-Ab
        ( j ∘ unit-map-torus-𝕊¹ n ∘ left-axis-product-𝕊¹)
        ( A)
        ( 1)
        ( b) ＝
      map-precomp-cohomology-Ab j A 1 b
    compute-left-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ n =
      ( preserves-comp-map-precomp-cohomology-Ab j
        ( unit-map-torus-𝕊¹ n ∘ left-axis-product-𝕊¹)
        ( A)
        ( 1)
        ( b)) ∙
      ( preserves-comp-map-precomp-cohomology-Ab
        ( unit-map-torus-𝕊¹ n)
        ( left-axis-product-𝕊¹)
        ( A)
        ( 1)
        ( _)) ∙
      ( ap
        ( pr1)
        ( compute-restriction-axes-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹
          ( A)
          ( n)
          ( _)))

    compute-right-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ :
      (n : ℤ) →
      map-precomp-cohomology-Ab
        ( j ∘ unit-map-torus-𝕊¹ n ∘ right-axis-product-𝕊¹ base-𝕊¹)
        ( A)
        ( 1)
        ( b) ＝
      integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( n)
        ( map-precomp-cohomology-Ab j A 1 b)
    compute-right-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ n =
      ( preserves-comp-map-precomp-cohomology-Ab j
        ( unit-map-torus-𝕊¹ n ∘ right-axis-product-𝕊¹ base-𝕊¹)
        ( A)
        ( 1)
        ( b)) ∙
      ( preserves-comp-map-precomp-cohomology-Ab
        ( unit-map-torus-𝕊¹ n)
        ( right-axis-product-𝕊¹ base-𝕊¹)
        ( A)
        ( 1)
        ( _)) ∙
      ( ap
        ( pr2)
        ( compute-restriction-axes-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹
          ( A)
          ( n)
          ( _)))
```

### The coordinates of the difference map

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  abstract
    compute-coordinates-tori-difference-map-cohomology-Ab-finite-Seifert-type :
      (a : type-cohomology-Ab (pants-graph × 𝕊¹) A 1)
      (b : type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 1) →
      coordinates-tori-cohomology-Ab-finite-Seifert-type A
        ( difference-map-cohomology-Ab f g A 1 a b) ＝
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( difference-integer-linear-expression-finite-Seifert-type p q r)
        ( coordinates-vertices-cohomology-Ab-finite-Seifert-type A (a , b))
    compute-coordinates-tori-difference-map-cohomology-Ab-finite-Seifert-type
      a b =
      ap-binary _∷_
        ( eq-map-precomp-difference-map-cohomology-Ab f g
          ( inl ∘ inl ∘ left-axis-product-𝕊¹)
          ( A)
          ( 1)
          ( a)
          ( b)
          ( refl)
          ( compute-left-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ A
            ( inl ∘ inl)
            ( b)
            ( p)))
        ( ap-binary _∷_
          ( eq-map-precomp-difference-map-cohomology-Ab f g
            ( inl ∘ inl ∘ right-axis-product-𝕊¹ base-𝕊¹)
            ( A)
            ( 1)
            ( a)
            ( b)
            ( refl)
            ( compute-right-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ A
              ( inl ∘ inl)
              ( b)
              ( p)))
          ( ap-binary _∷_
            ( eq-map-precomp-difference-map-cohomology-Ab f g
              ( inl ∘ inr ∘ left-axis-product-𝕊¹)
              ( A)
              ( 1)
              ( a)
              ( b)
              ( refl)
              ( compute-left-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ A
                ( inl ∘ inr)
                ( b)
                ( q)))
            ( ap-binary _∷_
              ( eq-map-precomp-difference-map-cohomology-Ab f g
                ( inl ∘ inr ∘ right-axis-product-𝕊¹ base-𝕊¹)
                ( A)
                ( 1)
                ( a)
                ( b)
                ( ap
                  ( λ x →
                    map-precomp-cohomology-Ab (right-axis-product-𝕊¹ x) A 1 a)
                  ( inv
                    ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)))
                ( compute-right-axis-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹
                  ( A)
                  ( inl ∘ inr)
                  ( b)
                  ( q)))
              ( ap-binary _∷_
                ( eq-map-precomp-difference-map-cohomology-Ab f g
                  ( inr ∘ left-axis-product-𝕊¹)
                  ( A)
                  ( 1)
                  ( a)
                  ( b)
                  ( ( preserves-comp-map-precomp-cohomology-Ab
                      ( left-axis-product-𝕊¹)
                      ( third-boundary-map-pants-graph)
                      ( A)
                      ( 1)
                      ( a)) ∙
                    ( compute-third-boundary-cohomology-Ab-pants-graph A _) ∙
                    ( ap
                      ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
                      ( ap-add-Ab
                        ( cohomology-Ab 𝕊¹ A 1)
                        ( inv
                          ( preserves-comp-map-precomp-cohomology-Ab
                            ( left-axis-product-𝕊¹)
                            ( first-boundary-map-pants-graph)
                            ( A)
                            ( 1)
                            ( a)))
                        ( inv
                          ( preserves-comp-map-precomp-cohomology-Ab
                            ( left-axis-product-𝕊¹)
                            ( second-boundary-map-pants-graph)
                            ( A)
                            ( 1)
                            ( a))))))
                  ( compute-left-axis-map-precomp-cohomology-Ab-map-torus-𝕊¹ A
                    ( inr)
                    ( b)
                    ( one-ℤ -ℤ r)
                    ( r)))
                ( ap-binary _∷_
                  ( eq-map-precomp-difference-map-cohomology-Ab f g
                    ( inr ∘ right-axis-product-𝕊¹ base-𝕊¹)
                    ( A)
                    ( 1)
                    ( a)
                    ( b)
                    ( ap
                      ( λ x →
                        map-precomp-cohomology-Ab
                          ( right-axis-product-𝕊¹ x)
                          ( A)
                          ( 1)
                          ( a))
                      ( compute-base-third-boundary-map-pants-graph))
                    ( compute-right-axis-map-precomp-cohomology-Ab-map-torus-𝕊¹
                      ( A)
                      ( inr)
                      ( b)
                      ( one-ℤ -ℤ r)
                      ( r)))
                  ( refl))))))
```

### Classes of degree one on the torus are determined by their restrictions to the axes

```agda
module _
  {l1 l2 : Level} {Y : UU l1} (A : Ab l2) (j : 𝕊¹ × 𝕊¹ → Y)
  where

  abstract
    eq-map-precomp-cohomology-Ab-eq-axes-torus :
      (w w' : type-cohomology-Ab Y A 1) →
      map-precomp-cohomology-Ab (j ∘ left-axis-product-𝕊¹) A 1 w ＝
      map-precomp-cohomology-Ab (j ∘ left-axis-product-𝕊¹) A 1 w' →
      map-precomp-cohomology-Ab (j ∘ right-axis-product-𝕊¹ base-𝕊¹) A 1 w ＝
      map-precomp-cohomology-Ab (j ∘ right-axis-product-𝕊¹ base-𝕊¹) A 1 w' →
      map-precomp-cohomology-Ab j A 1 w ＝ map-precomp-cohomology-Ab j A 1 w'
    eq-map-precomp-cohomology-Ab-eq-axes-torus w w' α β =
      is-injective-is-equiv
        ( is-equiv-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected
          ( A)
          ( is-0-connected-𝕊¹)
          ( base-𝕊¹))
        ( eq-pair
          ( ( inv
              ( preserves-comp-map-precomp-cohomology-Ab j
                ( left-axis-product-𝕊¹)
                ( A)
                ( 1)
                ( w))) ∙
            ( α) ∙
            ( preserves-comp-map-precomp-cohomology-Ab j
              ( left-axis-product-𝕊¹)
              ( A)
              ( 1)
              ( w')))
          ( ( inv
              ( preserves-comp-map-precomp-cohomology-Ab j
                ( right-axis-product-𝕊¹ base-𝕊¹)
                ( A)
                ( 1)
                ( w))) ∙
            ( β) ∙
            ( preserves-comp-map-precomp-cohomology-Ab j
              ( right-axis-product-𝕊¹ base-𝕊¹)
              ( A)
              ( 1)
              ( w'))))

    compute-left-axis-eq-map-add-projections-cohomology-Ab-torus :
      (w : type-cohomology-Ab Y A 1) (a b : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab j A 1 w ＝
      map-add-projections-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 (a , b) →
      map-precomp-cohomology-Ab (j ∘ left-axis-product-𝕊¹) A 1 w ＝ a
    compute-left-axis-eq-map-add-projections-cohomology-Ab-torus w a b α =
      ( preserves-comp-map-precomp-cohomology-Ab j
        ( left-axis-product-𝕊¹)
        ( A)
        ( 1)
        ( w)) ∙
      ( ap (map-precomp-cohomology-Ab left-axis-product-𝕊¹ A 1) α) ∙
      ( ap
        ( pr1)
        ( is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0
          ( base-𝕊¹)
          ( a , b)))

    compute-right-axis-eq-map-add-projections-cohomology-Ab-torus :
      (w : type-cohomology-Ab Y A 1) (a b : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab j A 1 w ＝
      map-add-projections-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 (a , b) →
      map-precomp-cohomology-Ab (j ∘ right-axis-product-𝕊¹ base-𝕊¹) A 1 w ＝ b
    compute-right-axis-eq-map-add-projections-cohomology-Ab-torus w a b α =
      ( preserves-comp-map-precomp-cohomology-Ab j
        ( right-axis-product-𝕊¹ base-𝕊¹)
        ( A)
        ( 1)
        ( w)) ∙
      ( ap (map-precomp-cohomology-Ab (right-axis-product-𝕊¹ base-𝕊¹) A 1) α) ∙
      ( ap
        ( pr2)
        ( is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0
          ( base-𝕊¹)
          ( a , b)))
```

### The coordinates on the tori are injective and have a section

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-injective-coordinates-tori-cohomology-Ab-finite-Seifert-type :
      is-injective (coordinates-tori-cohomology-Ab-finite-Seifert-type A)
    is-injective-coordinates-tori-cohomology-Ab-finite-Seifert-type {w} {w'} α =
      eq-cohomology-Ab-coproduct-three (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) A 1 w w'
        ( eq-map-precomp-cohomology-Ab-eq-axes-torus A (inl ∘ inl) w w'
          ( ap head-tuple α)
          ( ap (head-tuple ∘ tail-tuple) α))
        ( eq-map-precomp-cohomology-Ab-eq-axes-torus A (inl ∘ inr) w w'
          ( ap (head-tuple ∘ tail-tuple ∘ tail-tuple) α)
          ( ap (head-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple) α))
        ( eq-map-precomp-cohomology-Ab-eq-axes-torus A inr w w'
          ( ap
            ( head-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple)
            ( α))
          ( ap
            ( head-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple ∘
              tail-tuple)
            ( α)))

    is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type :
      ( coordinates-tori-cohomology-Ab-finite-Seifert-type A ∘
        map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type A) ~
      id
    is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
      ( l1 ∷ r1 ∷ l2 ∷ r2 ∷ l3 ∷ r3 ∷ empty-tuple) =
      ap-binary _∷_
        ( compute-left-axis-eq-map-add-projections-cohomology-Ab-torus A
          ( inl ∘ inl)
          ( _)
          ( l1)
          ( r1)
          ( compute-inl-inl-map-inv-cohomology-Ab-coproduct-three
            ( 𝕊¹ × 𝕊¹)
            ( 𝕊¹ × 𝕊¹)
            ( 𝕊¹ × 𝕊¹)
            ( A)
            ( 1)
            ( _)
            ( _)
            ( _)))
        ( ap-binary _∷_
          ( compute-right-axis-eq-map-add-projections-cohomology-Ab-torus A
            ( inl ∘ inl)
            ( _)
            ( l1)
            ( r1)
            ( compute-inl-inl-map-inv-cohomology-Ab-coproduct-three
              ( 𝕊¹ × 𝕊¹)
              ( 𝕊¹ × 𝕊¹)
              ( 𝕊¹ × 𝕊¹)
              ( A)
              ( 1)
              ( _)
              ( _)
              ( _)))
          ( ap-binary _∷_
            ( compute-left-axis-eq-map-add-projections-cohomology-Ab-torus A
              ( inl ∘ inr)
              ( _)
              ( l2)
              ( r2)
              ( compute-inl-inr-map-inv-cohomology-Ab-coproduct-three
                ( 𝕊¹ × 𝕊¹)
                ( 𝕊¹ × 𝕊¹)
                ( 𝕊¹ × 𝕊¹)
                ( A)
                ( 1)
                ( _)
                ( _)
                ( _)))
            ( ap-binary _∷_
              ( compute-right-axis-eq-map-add-projections-cohomology-Ab-torus A
                ( inl ∘ inr)
                ( _)
                ( l2)
                ( r2)
                ( compute-inl-inr-map-inv-cohomology-Ab-coproduct-three
                  ( 𝕊¹ × 𝕊¹)
                  ( 𝕊¹ × 𝕊¹)
                  ( 𝕊¹ × 𝕊¹)
                  ( A)
                  ( 1)
                  ( _)
                  ( _)
                  ( _)))
              ( ap-binary _∷_
                ( compute-left-axis-eq-map-add-projections-cohomology-Ab-torus A
                  ( inr)
                  ( _)
                  ( l3)
                  ( r3)
                  ( compute-inr-map-inv-cohomology-Ab-coproduct-three
                    ( 𝕊¹ × 𝕊¹)
                    ( 𝕊¹ × 𝕊¹)
                    ( 𝕊¹ × 𝕊¹)
                    ( A)
                    ( 1)
                    ( _)
                    ( _)
                    ( _)))
                ( ap-binary _∷_
                  ( compute-right-axis-eq-map-add-projections-cohomology-Ab-torus
                    ( A)
                    ( inr)
                    ( _)
                    ( l3)
                    ( r3)
                    ( compute-inr-map-inv-cohomology-Ab-coproduct-three
                      ( 𝕊¹ × 𝕊¹)
                      ( 𝕊¹ × 𝕊¹)
                      ( 𝕊¹ × 𝕊¹)
                      ( A)
                      ( 1)
                      ( _)
                      ( _)
                      ( _)))
                  ( refl))))))

    is-retraction-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type :
      ( map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type A ∘
        coordinates-tori-cohomology-Ab-finite-Seifert-type A) ~
      id
    is-retraction-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type w =
      is-injective-coordinates-tori-cohomology-Ab-finite-Seifert-type
        ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
          ( coordinates-tori-cohomology-Ab-finite-Seifert-type A w))
```

### The coordinates on the vertices are injective and have a section

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-injective-coordinates-vertices-cohomology-Ab-finite-Seifert-type :
      is-injective (coordinates-vertices-cohomology-Ab-finite-Seifert-type A)
    is-injective-coordinates-vertices-cohomology-Ab-finite-Seifert-type
      {a , b} {a' , b'} α =
      eq-pair
        ( is-injective-is-equiv
          ( is-equiv-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected
            ( A)
            ( is-0-connected-pants-graph)
            ( point-pants-graph))
          ( eq-pair
            ( is-injective-is-equiv
              ( is-equiv-map-restriction-boundary-cohomology-Ab-pants-graph A)
              ( eq-pair
                ( ( inv
                    ( preserves-comp-map-precomp-cohomology-Ab
                      ( left-axis-product-𝕊¹)
                      ( first-boundary-map-pants-graph)
                      ( A)
                      ( 1)
                      ( a))) ∙
                  ( ap head-tuple α) ∙
                  ( preserves-comp-map-precomp-cohomology-Ab
                    ( left-axis-product-𝕊¹)
                    ( first-boundary-map-pants-graph)
                    ( A)
                    ( 1)
                    ( a')))
                ( ( inv
                    ( preserves-comp-map-precomp-cohomology-Ab
                      ( left-axis-product-𝕊¹)
                      ( second-boundary-map-pants-graph)
                      ( A)
                      ( 1)
                      ( a))) ∙
                  ( ap (head-tuple ∘ tail-tuple) α) ∙
                  ( preserves-comp-map-precomp-cohomology-Ab
                    ( left-axis-product-𝕊¹)
                    ( second-boundary-map-pants-graph)
                    ( A)
                    ( 1)
                    ( a')))))
            ( ap (head-tuple ∘ tail-tuple ∘ tail-tuple) α)))
        ( eq-cohomology-Ab-coproduct-three 𝕊¹ 𝕊¹ 𝕊¹ A 1 b b'
          ( ap (head-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple) α)
          ( ap
            ( head-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple)
            ( α))
          ( ap
            ( head-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple ∘ tail-tuple ∘
              tail-tuple)
            ( α)))

    is-section-map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type :
      ( coordinates-vertices-cohomology-Ab-finite-Seifert-type A ∘
        map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type A) ~
      id
    is-section-map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
      ( u ∷ v ∷ h ∷ x ∷ y ∷ z ∷ empty-tuple) =
      ap-binary _∷_
        ( ( preserves-comp-map-precomp-cohomology-Ab
            ( left-axis-product-𝕊¹)
            ( first-boundary-map-pants-graph)
            ( A)
            ( 1)
            ( _)) ∙
          ( ap
            ( map-precomp-cohomology-Ab first-boundary-map-pants-graph A 1)
            ( ap
              ( pr1)
              ( is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0
                ( point-pants-graph)
                ( _ , h)))) ∙
          ( ap
            ( pr1)
            ( is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph
              ( A)
              ( u , v))))
        ( ap-binary _∷_
          ( ( preserves-comp-map-precomp-cohomology-Ab
              ( left-axis-product-𝕊¹)
              ( second-boundary-map-pants-graph)
              ( A)
              ( 1)
              ( _)) ∙
            ( ap
              ( map-precomp-cohomology-Ab second-boundary-map-pants-graph A 1)
              ( ap
                ( pr1)
                ( is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹
                  ( A)
                  ( 0)
                  ( point-pants-graph)
                  ( _ , h)))) ∙
            ( ap
              ( pr2)
              ( is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph
                ( A)
                ( u , v))))
          ( ap-binary _∷_
            ( ap
              ( pr2)
              ( is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0
                ( point-pants-graph)
                ( _ , h)))
            ( ap-binary _∷_
              ( compute-inl-inl-map-inv-cohomology-Ab-coproduct-three
                𝕊¹ 𝕊¹ 𝕊¹ A 1 x y z)
              ( ap-binary _∷_
                ( compute-inl-inr-map-inv-cohomology-Ab-coproduct-three
                  𝕊¹ 𝕊¹ 𝕊¹ A 1 x y z)
                ( ap-binary _∷_
                  ( compute-inr-map-inv-cohomology-Ab-coproduct-three
                    𝕊¹ 𝕊¹ 𝕊¹ A 1 x y z)
                  ( refl))))))
```

### The difference map is surjective in degree zero

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  abstract
    is-surjective-difference-map-cohomology-Ab-zero-finite-Seifert-type :
      (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 0) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab (pants-graph × 𝕊¹) A 0)
            ( λ a →
              Σ ( type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 0)
                ( λ b → difference-map-cohomology-Ab f g A 0 a b ＝ w)))
    is-surjective-difference-map-cohomology-Ab-zero-finite-Seifert-type w =
      unit-trunc-Prop
        ( zero-Ab (cohomology-Ab (pants-graph × 𝕊¹) A 0) ,
          map-precomp-cohomology-Ab s A 0 w ,
          ( left-zero-law-difference-map-cohomology-Ab f g A 0 _) ∙
          ( inv (preserves-comp-map-precomp-cohomology-Ab s g A 0 w)) ∙
          ( eq-cohomology-Ab-coproduct-three (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) A 0
            ( _)
            ( w)
            ( H (inl ∘ inl) refl-htpy)
            ( H (inl ∘ inr) refl-htpy)
            ( H inr refl-htpy)))
      where
      s : (𝕊¹ + 𝕊¹) + 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)
      s =
        map-coproduct
          ( map-coproduct
            ( λ _ → (base-𝕊¹ , base-𝕊¹))
            ( λ _ → (base-𝕊¹ , base-𝕊¹)))
          ( λ _ → (base-𝕊¹ , base-𝕊¹))
      H :
        (j : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) →
        (s ∘ g ∘ j) ~ (j ∘ (λ _ → (base-𝕊¹ , base-𝕊¹))) →
        map-precomp-cohomology-Ab j A 0
          ( map-precomp-cohomology-Ab (s ∘ g) A 0 w) ＝
        map-precomp-cohomology-Ab j A 0 w
      H j K =
        ( inv (preserves-comp-map-precomp-cohomology-Ab (s ∘ g) j A 0 w)) ∙
        ( htpy-map-precomp-cohomology-Ab A 0 K w) ∙
        ( preserves-comp-map-precomp-cohomology-Ab j
          ( λ _ → (base-𝕊¹ , base-𝕊¹))
          ( A)
          ( 0)
          ( w)) ∙
        ( is-id-map-precomp-cohomology-Ab-zero-const-is-0-connected A
          ( is-0-connected-product 𝕊¹ 𝕊¹ is-0-connected-𝕊¹ is-0-connected-𝕊¹)
          ( base-𝕊¹ , base-𝕊¹)
          ( _))
```

### The first cohomology group of a finite Seifert type is the kernel of the difference map

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  coordinates-cohomology-Ab-finite-Seifert-type :
    type-cohomology-Ab (finite-Seifert-type p q r) A 1 →
    tuple (type-cohomology-Ab 𝕊¹ A 1) 6
  coordinates-cohomology-Ab-finite-Seifert-type c =
    coordinates-vertices-cohomology-Ab-finite-Seifert-type A
      ( map-precomp-cohomology-Ab (inl-finite-Seifert-type p q r) A 1 c ,
        map-precomp-cohomology-Ab (inr-finite-Seifert-type p q r) A 1 c)

  abstract
    is-zero-difference-coordinates-cohomology-Ab-finite-Seifert-type :
      (c : type-cohomology-Ab (finite-Seifert-type p q r) A 1) →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( difference-integer-linear-expression-finite-Seifert-type p q r)
        ( coordinates-cohomology-Ab-finite-Seifert-type c) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1))
    is-zero-difference-coordinates-cohomology-Ab-finite-Seifert-type c =
      ( inv
        ( compute-coordinates-tori-difference-map-cohomology-Ab-finite-Seifert-type
          p q r A _ _)) ∙
      ( ap
        ( coordinates-tori-cohomology-Ab-finite-Seifert-type A)
        ( is-zero-difference-map-restriction-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 1)
          ( c))) ∙
      ( preserves-zero-map-tuple-precomp-cohomology-Ab A 1
        ( circle-tuple-coproduct-three-torus))

    is-injective-coordinates-cohomology-Ab-finite-Seifert-type :
      is-injective coordinates-cohomology-Ab-finite-Seifert-type
    is-injective-coordinates-cohomology-Ab-finite-Seifert-type {c} {c'} α =
      eq-eq-restriction-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 0)
        ( is-surjective-difference-map-cohomology-Ab-zero-finite-Seifert-type
          p q r A)
        ( c)
        ( c')
        ( ap
          ( pr1)
          ( is-injective-coordinates-vertices-cohomology-Ab-finite-Seifert-type
            ( A)
            ( α)))
        ( ap
          ( pr2)
          ( is-injective-coordinates-vertices-cohomology-Ab-finite-Seifert-type
            ( A)
            ( α)))

    exists-class-is-zero-difference-coordinates-cohomology-Ab-finite-Seifert-type :
      (t : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( difference-integer-linear-expression-finite-Seifert-type p q r)
        ( t) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1)) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab (finite-Seifert-type p q r) A 1)
            ( λ c → coordinates-cohomology-Ab-finite-Seifert-type c ＝ t))
    exists-class-is-zero-difference-coordinates-cohomology-Ab-finite-Seifert-type
      t α =
      map-trunc-Prop
        ( λ (c , β , γ) →
          ( c ,
            ( ap
              ( coordinates-vertices-cohomology-Ab-finite-Seifert-type A)
              ( eq-pair β γ)) ∙
            ( is-section-map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
              ( A)
              ( t))))
        ( exists-class-is-zero-difference-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 1)
          ( pr1
            ( map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
              ( A)
              ( t)))
          ( pr2
            ( map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
              ( A)
              ( t)))
          ( is-injective-coordinates-tori-cohomology-Ab-finite-Seifert-type A
            ( ( compute-coordinates-tori-difference-map-cohomology-Ab-finite-Seifert-type
                p q r A _ _) ∙
              ( ap
                ( ev-tuple-integer-linear-expression
                  ( cohomology-Ab 𝕊¹ A 1)
                  ( difference-integer-linear-expression-finite-Seifert-type
                    p q r))
                ( is-section-map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
                  ( A)
                  ( t))) ∙
              ( α) ∙
              ( inv
                ( preserves-zero-map-tuple-precomp-cohomology-Ab A 1
                  ( circle-tuple-coproduct-three-torus))))))
```

### The coordinates of classes of degree one are additive

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  where

  abstract
    preserves-zero-coordinates-cohomology-Ab-finite-Seifert-type :
      coordinates-cohomology-Ab-finite-Seifert-type p q r A
        ( zero-Ab (cohomology-Ab (finite-Seifert-type p q r) A 1)) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1))
    preserves-zero-coordinates-cohomology-Ab-finite-Seifert-type =
      ap-binary concat-tuple
        ( ( ap
            ( map-tuple-precomp-cohomology-Ab A 1
              ( circle-tuple-product-pants-graph-𝕊¹))
            ( preserves-zero-hom-Ab
              ( cohomology-Ab (finite-Seifert-type p q r) A 1)
              ( cohomology-Ab (pants-graph × 𝕊¹) A 1)
              ( hom-precomp-cohomology-Ab
                ( inl-finite-Seifert-type p q r)
                ( A)
                ( 1)))) ∙
          ( preserves-zero-map-tuple-precomp-cohomology-Ab A 1
            ( circle-tuple-product-pants-graph-𝕊¹)))
        ( ( ap
            ( map-tuple-precomp-cohomology-Ab A 1
              ( circle-tuple-coproduct-three-𝕊¹))
            ( preserves-zero-hom-Ab
              ( cohomology-Ab (finite-Seifert-type p q r) A 1)
              ( cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 1)
              ( hom-precomp-cohomology-Ab
                ( inr-finite-Seifert-type p q r)
                ( A)
                ( 1)))) ∙
          ( preserves-zero-map-tuple-precomp-cohomology-Ab A 1
            ( circle-tuple-coproduct-three-𝕊¹)))

    preserves-add-coordinates-cohomology-Ab-finite-Seifert-type :
      (c c' : type-cohomology-Ab (finite-Seifert-type p q r) A 1) →
      coordinates-cohomology-Ab-finite-Seifert-type p q r A
        ( add-Ab (cohomology-Ab (finite-Seifert-type p q r) A 1) c c') ＝
      binary-map-tuple
        ( add-Ab (cohomology-Ab 𝕊¹ A 1))
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c')
    preserves-add-coordinates-cohomology-Ab-finite-Seifert-type c c' =
      ap-binary concat-tuple
        ( ( ap
            ( map-tuple-precomp-cohomology-Ab A 1
              ( circle-tuple-product-pants-graph-𝕊¹))
            ( preserves-add-hom-Ab
              ( cohomology-Ab (finite-Seifert-type p q r) A 1)
              ( cohomology-Ab (pants-graph × 𝕊¹) A 1)
              ( hom-precomp-cohomology-Ab
                ( inl-finite-Seifert-type p q r)
                ( A)
                ( 1)))) ∙
          ( preserves-add-map-tuple-precomp-cohomology-Ab A 1
            ( circle-tuple-product-pants-graph-𝕊¹)
            ( _)
            ( _)))
        ( ( ap
            ( map-tuple-precomp-cohomology-Ab A 1
              ( circle-tuple-coproduct-three-𝕊¹))
            ( preserves-add-hom-Ab
              ( cohomology-Ab (finite-Seifert-type p q r) A 1)
              ( cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 1)
              ( hom-precomp-cohomology-Ab
                ( inr-finite-Seifert-type p q r)
                ( A)
                ( 1)))) ∙
          ( preserves-add-map-tuple-precomp-cohomology-Ab A 1
            ( circle-tuple-coproduct-three-𝕊¹)
            ( _)
            ( _)))
```

### The coordinates of classes of degree one are natural in the abelian group

```agda
module _
  (p q r : ℤ) {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  where

  abstract
    naturality-hom-coordinates-cohomology-Ab-finite-Seifert-type :
      (c : type-cohomology-Ab (finite-Seifert-type p q r) A 1) →
      map-tuple
        ( map-hom-cohomology-Ab 𝕊¹ A B φ 1)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c) ＝
      coordinates-cohomology-Ab-finite-Seifert-type p q r B
        ( map-hom-cohomology-Ab (finite-Seifert-type p q r) A B φ 1 c)
    naturality-hom-coordinates-cohomology-Ab-finite-Seifert-type c =
      ( distributive-map-concat-tuple
        ( map-hom-cohomology-Ab 𝕊¹ A B φ 1)
        ( map-tuple-precomp-cohomology-Ab A 1
          ( circle-tuple-product-pants-graph-𝕊¹)
          ( map-precomp-cohomology-Ab (inl-finite-Seifert-type p q r) A 1 c))
        ( map-tuple-precomp-cohomology-Ab A 1
          ( circle-tuple-coproduct-three-𝕊¹)
          ( map-precomp-cohomology-Ab (inr-finite-Seifert-type p q r) A 1 c))) ∙
      ( ap-binary
        ( concat-tuple)
        ( ( naturality-hom-map-tuple-precomp-cohomology-Ab A B φ 1
            ( circle-tuple-product-pants-graph-𝕊¹)
            ( map-precomp-cohomology-Ab
              ( inl-finite-Seifert-type p q r)
              ( A)
              ( 1)
              ( c))) ∙
          ( ap
            ( map-tuple-precomp-cohomology-Ab B 1
              ( circle-tuple-product-pants-graph-𝕊¹))
            ( inv
              ( coherence-square-map-hom-map-precomp-cohomology-Ab
                ( inl-finite-Seifert-type p q r)
                ( A)
                ( B)
                ( φ)
                ( 1)
                ( c)))))
        ( ( naturality-hom-map-tuple-precomp-cohomology-Ab A B φ 1
            ( circle-tuple-coproduct-three-𝕊¹)
            ( map-precomp-cohomology-Ab
              ( inr-finite-Seifert-type p q r)
              ( A)
              ( 1)
              ( c))) ∙
          ( ap
            ( map-tuple-precomp-cohomology-Ab B 1
              ( circle-tuple-coproduct-three-𝕊¹))
            ( inv
              ( coherence-square-map-hom-map-precomp-cohomology-Ab
                ( inr-finite-Seifert-type p q r)
                ( A)
                ( B)
                ( φ)
                ( 1)
                ( c))))))
```

### Vanishing of cohomology groups of the types of the span

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-succ-coproduct-three-𝕊¹ :
      is-contr (type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A (succ-ℕ (succ-ℕ n)))
    is-contr-cohomology-Ab-succ-succ-coproduct-three-𝕊¹ =
      is-contr-cohomology-Ab-coproduct (𝕊¹ + 𝕊¹) 𝕊¹ A (succ-ℕ (succ-ℕ n))
        ( is-contr-cohomology-Ab-coproduct 𝕊¹ 𝕊¹ A (succ-ℕ (succ-ℕ n))
          ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n)
          ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n))
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n)

    is-contr-cohomology-Ab-succ-succ-succ-torus :
      is-contr (type-cohomology-Ab (𝕊¹ × 𝕊¹) A (succ-ℕ (succ-ℕ (succ-ℕ n))))
    is-contr-cohomology-Ab-succ-succ-succ-torus =
      is-contr-cohomology-Ab-product-𝕊¹ 𝕊¹ A (succ-ℕ (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n)

    is-contr-cohomology-Ab-succ-succ-succ-coproduct-three-torus :
      is-contr
        ( type-cohomology-Ab
          ( ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
          ( A)
          ( succ-ℕ (succ-ℕ (succ-ℕ n))))
    is-contr-cohomology-Ab-succ-succ-succ-coproduct-three-torus =
      is-contr-cohomology-Ab-coproduct
        ( (𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹))
        ( 𝕊¹ × 𝕊¹)
        ( A)
        ( succ-ℕ (succ-ℕ (succ-ℕ n)))
        ( is-contr-cohomology-Ab-coproduct
          ( 𝕊¹ × 𝕊¹)
          ( 𝕊¹ × 𝕊¹)
          ( A)
          ( succ-ℕ (succ-ℕ (succ-ℕ n)))
          ( is-contr-cohomology-Ab-succ-succ-succ-torus)
          ( is-contr-cohomology-Ab-succ-succ-succ-torus))
        ( is-contr-cohomology-Ab-succ-succ-succ-torus)

    is-contr-cohomology-Ab-succ-succ-succ-product-pants-graph-𝕊¹ :
      is-contr
        ( type-cohomology-Ab (pants-graph × 𝕊¹) A (succ-ℕ (succ-ℕ (succ-ℕ n))))
    is-contr-cohomology-Ab-succ-succ-succ-product-pants-graph-𝕊¹ =
      is-contr-cohomology-Ab-product-𝕊¹ pants-graph A (succ-ℕ (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-pants-graph A (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-pants-graph A n)
```

### The difference map in degree two

A class in `H²(W × 𝕊¹ ; A)` is of the form `σ (0 , β)` for a class `β` in
`H¹(W ; A)`, and `H²((𝕊¹ + 𝕊¹) + 𝕊¹ ; A)` is trivial. The restriction of the
difference of such a class to the `i`-th torus is `σ (0 , - ∂ᵢ* β)`.

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  abstract
    compute-map-precomp-difference-map-cohomology-Ab-two-finite-Seifert-type :
      (β : type-cohomology-Ab pants-graph A 1)
      (b : type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2)
      (j : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
      (k : 𝕊¹ → pants-graph) → (f ∘ j) ~ map-product k id →
      map-precomp-cohomology-Ab j A 2
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1 β)
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( neg-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( map-precomp-cohomology-Ab k A 1 β))
    compute-map-precomp-difference-map-cohomology-Ab-two-finite-Seifert-type
      β b j k K =
      compute-map-precomp-difference-map-right-summand-cohomology-Ab-product-𝕊¹
        ( f)
        ( g)
        ( A)
        ( 1)
        ( is-contr-cohomology-Ab-succ-succ-coproduct-three-𝕊¹ A 0)
        ( j)
        ( k)
        ( K)
        ( β)
        ( b)

    eq-neg-map-precomp-eq-difference-map-cohomology-Ab-two-finite-Seifert-type :
      (β : type-cohomology-Ab pants-graph A 1)
      (b : type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2)
      (j : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
      (k : 𝕊¹ → pants-graph) → (f ∘ j) ~ map-product k id →
      (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2)
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      difference-map-cohomology-Ab f g A 2
        ( map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1 β)
        ( b) ＝
      w →
      map-precomp-cohomology-Ab j A 2 w ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 θ →
      θ ＝ neg-Ab (cohomology-Ab 𝕊¹ A 1) (map-precomp-cohomology-Ab k A 1 β)
    eq-neg-map-precomp-eq-difference-map-cohomology-Ab-two-finite-Seifert-type
      β b j k K w θ α γ =
      is-injective-map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( ( inv γ) ∙
          ( ap (map-precomp-cohomology-Ab j A 2) (inv α)) ∙
          ( compute-map-precomp-difference-map-cohomology-Ab-two-finite-Seifert-type
            β b j k K))

    is-zero-is-zero-difference-map-cohomology-Ab-two-finite-Seifert-type :
      (β : type-cohomology-Ab pants-graph A 1)
      (b : type-cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2) →
      difference-map-cohomology-Ab f g A 2
        ( map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1 β)
        ( b) ＝
      zero-Ab (cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2) →
      β ＝ zero-Ab (cohomology-Ab pants-graph A 1)
    is-zero-is-zero-difference-map-cohomology-Ab-two-finite-Seifert-type
      β b α =
      is-injective-is-equiv
        ( is-equiv-map-restriction-boundary-cohomology-Ab-pants-graph A)
        ( eq-pair
          ( H (inl ∘ inl) first-boundary-map-pants-graph refl-htpy)
          ( H (inl ∘ inr) second-boundary-map-pants-graph refl-htpy))
      where
      H :
        (j : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
        (k : 𝕊¹ → pants-graph) → (f ∘ j) ~ map-product k id →
        map-precomp-cohomology-Ab k A 1 β ＝
        map-precomp-cohomology-Ab k A 1
          ( zero-Ab (cohomology-Ab pants-graph A 1))
      H j k K =
        ( inv (neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) _)) ∙
        ( ap
          ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
          ( inv
            ( eq-neg-map-precomp-eq-difference-map-cohomology-Ab-two-finite-Seifert-type
              ( β)
              ( b)
              ( j)
              ( k)
              ( K)
              ( _)
              ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
              ( α)
              ( ( preserves-zero-hom-Ab
                  ( cohomology-Ab
                    ( ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
                    ( A)
                    ( 2))
                  ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
                  ( hom-precomp-cohomology-Ab j A 2)) ∙
                ( inv
                  ( preserves-zero-hom-Ab
                    ( cohomology-Ab 𝕊¹ A 1)
                    ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
                    ( hom-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1))))))) ∙
        ( neg-zero-Ab (cohomology-Ab 𝕊¹ A 1)) ∙
        ( inv
          ( preserves-zero-hom-Ab
            ( cohomology-Ab pants-graph A 1)
            ( cohomology-Ab 𝕊¹ A 1)
            ( hom-precomp-cohomology-Ab k A 1)))
```

### The second cohomology group of a finite Seifert type is the cokernel of the difference map

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  opaque
    map-presentation-second-cohomology-Ab-finite-Seifert-type :
      tuple (type-cohomology-Ab 𝕊¹ A 1) 6 →
      type-cohomology-Ab (finite-Seifert-type p q r) A 2
    map-presentation-second-cohomology-Ab-finite-Seifert-type t =
      connecting-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 1)
        ( map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type A t)

    compute-map-presentation-second-cohomology-Ab-finite-Seifert-type :
      (t : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type t ＝
      connecting-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 1)
        ( map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type A t)
    compute-map-presentation-second-cohomology-Ab-finite-Seifert-type t = refl

  abstract
    is-surjective-connecting-map-cohomology-Ab-one-finite-Seifert-type :
      is-surjective
        ( connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 1))
    is-surjective-connecting-map-cohomology-Ab-one-finite-Seifert-type e =
      exists-class-is-zero-restriction-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 1)
        ( e)
        ( ( inv β) ∙
          ( ap
            ( map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1)
            ( is-zero-is-zero-difference-map-cohomology-Ab-two-finite-Seifert-type
              ( p)
              ( q)
              ( r)
              ( A)
              ( _)
              ( map-precomp-cohomology-Ab (inr-finite-Seifert-type p q r) A 2 e)
              ( ( ap
                  ( λ a →
                    difference-map-cohomology-Ab f g A 2 a
                      ( map-precomp-cohomology-Ab
                        ( inr-finite-Seifert-type p q r)
                        ( A)
                        ( 2)
                        ( e)))
                  ( β)) ∙
                ( is-zero-difference-map-restriction-cohomology-Ab f g
                  ( cocone-pushout f g)
                  ( up-pushout f g)
                  ( A)
                  ( 2)
                  ( e))))) ∙
          ( preserves-zero-hom-Ab
            ( cohomology-Ab pants-graph A 1)
            ( cohomology-Ab (pants-graph × 𝕊¹) A 2)
            ( hom-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1)))
        ( eq-is-contr
          ( is-contr-cohomology-Ab-succ-succ-coproduct-three-𝕊¹ A 0))
      where
      β :
        map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1
          ( pr2
            ( map-inv-equiv
              ( equiv-cohomology-Ab-product-𝕊¹ pants-graph A 1)
              ( map-precomp-cohomology-Ab
                ( inl-finite-Seifert-type p q r)
                ( A)
                ( 2)
                ( e)))) ＝
        map-precomp-cohomology-Ab (inl-finite-Seifert-type p q r) A 2 e
      β =
        is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr
          ( pants-graph)
          ( A)
          ( 1)
          ( is-contr-cohomology-Ab-succ-succ-pants-graph A 0)
          ( _)

    is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type :
      is-surjective map-presentation-second-cohomology-Ab-finite-Seifert-type
    is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type e =
      map-trunc-Prop
        ( λ (w , α) →
          ( coordinates-tori-cohomology-Ab-finite-Seifert-type A w ,
            ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type
              ( coordinates-tori-cohomology-Ab-finite-Seifert-type A w)) ∙
            ( ap
              ( connecting-map-cohomology-Ab f g
                ( cocone-pushout f g)
                ( up-pushout f g)
                ( A)
                ( 1))
              ( is-retraction-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
                ( A)
                ( w))) ∙
            ( α)))
        ( is-surjective-connecting-map-cohomology-Ab-one-finite-Seifert-type e)

    is-zero-map-presentation-difference-second-cohomology-Ab-finite-Seifert-type :
      (s : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type
        ( ev-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( difference-integer-linear-expression-finite-Seifert-type p q r)
          ( s)) ＝
      zero-Ab (cohomology-Ab (finite-Seifert-type p q r) A 2)
    is-zero-map-presentation-difference-second-cohomology-Ab-finite-Seifert-type
      s =
      ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type
        ( ev-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( difference-integer-linear-expression-finite-Seifert-type p q r)
          ( s))) ∙
      ( ap
        ( connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 1))
        ( is-injective-coordinates-tori-cohomology-Ab-finite-Seifert-type A
          ( ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
              ( A)
              ( _)) ∙
            ( ap
              ( ev-tuple-integer-linear-expression
                ( cohomology-Ab 𝕊¹ A 1)
                ( difference-integer-linear-expression-finite-Seifert-type
                  p q r))
              ( inv
                ( is-section-map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
                  ( A)
                  ( s)))) ∙
            ( inv
              ( compute-coordinates-tori-difference-map-cohomology-Ab-finite-Seifert-type
                ( p)
                ( q)
                ( r)
                ( A)
                ( pr1
                  ( map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
                    ( A)
                    ( s)))
                ( pr2
                  ( map-inv-coordinates-vertices-cohomology-Ab-finite-Seifert-type
                    ( A)
                    ( s)))))))) ∙
      ( is-zero-connecting-map-difference-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 1)
        ( _)
        ( _))

    exists-difference-is-zero-map-presentation-second-cohomology-Ab-finite-Seifert-type :
      (t : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type t ＝
      zero-Ab (cohomology-Ab (finite-Seifert-type p q r) A 2) →
      type-trunc-Prop
        ( Σ ( tuple (type-cohomology-Ab 𝕊¹ A 1) 6)
            ( λ s →
              ev-tuple-integer-linear-expression
                ( cohomology-Ab 𝕊¹ A 1)
                ( difference-integer-linear-expression-finite-Seifert-type
                  p q r)
                ( s) ＝
              t))
    exists-difference-is-zero-map-presentation-second-cohomology-Ab-finite-Seifert-type
      t α =
      map-trunc-Prop
        ( λ (a , b , β) →
          ( coordinates-vertices-cohomology-Ab-finite-Seifert-type A (a , b) ,
            ( inv
              ( compute-coordinates-tori-difference-map-cohomology-Ab-finite-Seifert-type
                p q r A a b)) ∙
            ( ap (coordinates-tori-cohomology-Ab-finite-Seifert-type A) β) ∙
            ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
              ( A)
              ( t))))
        ( exists-difference-is-zero-connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 1)
          ( map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type A t)
          ( ( inv
              ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type
                ( t))) ∙
            ( α)))

    preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type :
      (t t' : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type
        ( binary-map-tuple (add-Ab (cohomology-Ab 𝕊¹ A 1)) t t') ＝
      add-Ab
        ( cohomology-Ab (finite-Seifert-type p q r) A 2)
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type t)
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type t')
    preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type
      t t' =
      ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type
        ( binary-map-tuple (add-Ab (cohomology-Ab 𝕊¹ A 1)) t t')) ∙
      ( ap
        ( connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 1))
        ( is-injective-coordinates-tori-cohomology-Ab-finite-Seifert-type A
          ( ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
              ( A)
              ( _)) ∙
            ( inv
              ( ( preserves-add-map-tuple-precomp-cohomology-Ab A 1
                  ( circle-tuple-coproduct-three-torus)
                  ( _)
                  ( _)) ∙
                ( ap-binary
                  ( binary-map-tuple (add-Ab (cohomology-Ab 𝕊¹ A 1)))
                  ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
                    ( A)
                    ( t))
                  ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
                    ( A)
                    ( t')))))))) ∙
      ( preserves-add-hom-Ab
        ( cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 1)
        ( cohomology-Ab (finite-Seifert-type p q r) A 2)
        ( hom-connecting-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 1))) ∙
      ( inv
        ( ap-add-Ab
          ( cohomology-Ab (finite-Seifert-type p q r) A 2)
          ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type t)
          ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type
            ( t'))))
```

### The presentation of the second cohomology group is natural in the abelian group

```agda
module _
  (p q r : ℤ) {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  abstract
    naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type :
      (t : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      map-hom-cohomology-Ab (finite-Seifert-type p q r) A B φ 2
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type p q r A t) ＝
      map-presentation-second-cohomology-Ab-finite-Seifert-type p q r B
        ( map-tuple (map-hom-cohomology-Ab 𝕊¹ A B φ 1) t)
    naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type
      t =
      ( ap
        ( map-hom-cohomology-Ab (finite-Seifert-type p q r) A B φ 2)
        ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type
          p q r A t)) ∙
      ( naturality-hom-connecting-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( B)
        ( φ)
        ( 1)
        ( map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type A t)) ∙
      ( ap
        ( connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( B)
          ( 1))
        ( is-injective-coordinates-tori-cohomology-Ab-finite-Seifert-type B
          ( ( inv
              ( naturality-hom-map-tuple-precomp-cohomology-Ab A B φ 1
                ( circle-tuple-coproduct-three-torus)
                ( _))) ∙
            ( ap
              ( map-tuple (map-hom-cohomology-Ab 𝕊¹ A B φ 1))
              ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
                ( A)
                ( t))) ∙
            ( inv
              ( is-section-map-inv-coordinates-tori-cohomology-Ab-finite-Seifert-type
                ( B)
                ( _)))))) ∙
      ( inv
        ( compute-map-presentation-second-cohomology-Ab-finite-Seifert-type
          ( p)
          ( q)
          ( r)
          ( B)
          ( map-tuple (map-hom-cohomology-Ab 𝕊¹ A B φ 1) t)))
```

### The cohomology groups of a finite Seifert type are trivial in degrees at least four

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-succ-succ-succ-finite-Seifert-type :
      is-contr
        ( type-cohomology-Ab
          ( finite-Seifert-type p q r)
          ( A)
          ( succ-ℕ (succ-ℕ (succ-ℕ (succ-ℕ n)))))
    is-contr-cohomology-Ab-succ-succ-succ-succ-finite-Seifert-type =
      is-contr-cohomology-Ab-succ-universal-property-pushout
        ( left-map-span-finite-Seifert-type p q r)
        ( right-map-span-finite-Seifert-type p q r)
        ( cocone-pushout
          ( left-map-span-finite-Seifert-type p q r)
          ( right-map-span-finite-Seifert-type p q r))
        ( up-pushout
          ( left-map-span-finite-Seifert-type p q r)
          ( right-map-span-finite-Seifert-type p q r))
        ( A)
        ( succ-ℕ (succ-ℕ (succ-ℕ n)))
        ( is-contr-cohomology-Ab-succ-succ-succ-coproduct-three-torus A n)
        ( is-contr-cohomology-Ab-succ-succ-succ-product-pants-graph-𝕊¹ A
          ( succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-coproduct-three-𝕊¹ A
          ( succ-ℕ (succ-ℕ n)))
```
