# Cohomology of products with the circle

```agda
module synthetic-homotopy-theory.cohomology-products-with-circle where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.set-truncations
open import foundation.sets
open import foundation.transposition-identifications-along-equivalences
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups

open import structured-types.pointed-equivalences

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocycles-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces-function-types
open import synthetic-homotopy-theory.loop-spaces-function-types-products-with-circle
```

</details>

## Idea

The
[splitting map](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)

```text
  σ : Hⁿ⁺¹(X ; A) × Hⁿ(X ; A) ≃ Hⁿ⁺¹(X × 𝕊¹ ; A)
```

of a product with the [circle](synthetic-homotopy-theory.circle.md) restricts on
its first summand to the action of the projection `X × 𝕊¹ → X`. On the second
summand it gives, for `X` the unit type, equivalences

```text
  Hⁿ(1 ; A) ≃ Hⁿ⁺¹(𝕊¹ ; A).
```

For a [0-connected type](foundation.0-connected-types.md) `X` with a point `x`,
the first cohomology group of `X × 𝕊¹` is moreover determined by the
restrictions to the two **axes** `X × {base}` and `{x} × 𝕊¹`: the map

```text
  H¹(X ; A) × H¹(𝕊¹ ; A) → H¹(X × 𝕊¹ ; A)
  (a , θ) ↦ pr1* a + pr2* θ
```

is an [equivalence](foundation-core.equivalences.md), and its inverse restricts
a class to the two axes. In contrast to the splitting map, these coordinates
are natural in all maps between products with the circle that preserve the
axes.

## Definitions

### The axes of a product with the circle

```agda
module _
  {l1 : Level} {X : UU l1}
  where

  left-axis-product-𝕊¹ : X → X × 𝕊¹
  left-axis-product-𝕊¹ x = (x , base-𝕊¹)

  right-axis-product-𝕊¹ : X → 𝕊¹ → X × 𝕊¹
  right-axis-product-𝕊¹ x t = (x , t)
```

### The map `Hⁿ(1 ; A) → Hⁿ⁺¹(𝕊¹ ; A)`

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  map-cohomology-Ab-unit-𝕊¹ :
    type-cohomology-Ab unit A n → type-cohomology-Ab 𝕊¹ A (succ-ℕ n)
  map-cohomology-Ab-unit-𝕊¹ b =
    map-precomp-cohomology-Ab (right-axis-product-𝕊¹ star) A (succ-ℕ n)
      ( map-cohomology-Ab-product-𝕊¹ unit A n
        ( zero-Ab (cohomology-Ab unit A (succ-ℕ n)) , b))
```

### The restriction of cohomology classes to the axes

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (n : ℕ) (x : X)
  where

  map-restriction-axes-cohomology-Ab-product-𝕊¹ :
    type-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n) →
    type-cohomology-Ab X A (succ-ℕ n) × type-cohomology-Ab 𝕊¹ A (succ-ℕ n)
  map-restriction-axes-cohomology-Ab-product-𝕊¹ c =
    ( map-precomp-cohomology-Ab left-axis-product-𝕊¹ A (succ-ℕ n) c ,
      map-precomp-cohomology-Ab (right-axis-product-𝕊¹ x) A (succ-ℕ n) c)

module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  map-add-projections-cohomology-Ab-product-𝕊¹ :
    type-cohomology-Ab X A n × type-cohomology-Ab 𝕊¹ A n →
    type-cohomology-Ab (X × 𝕊¹) A n
  map-add-projections-cohomology-Ab-product-𝕊¹ (a , θ) =
    add-Ab
      ( cohomology-Ab (X × 𝕊¹) A n)
      ( map-precomp-cohomology-Ab pr1 A n a)
      ( map-precomp-cohomology-Ab pr2 A n θ)
```

## Properties

### The splitting map restricts to the action of the projection

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  abstract
    is-refl-map-inv-Ω-cocycle-Ab :
      map-inv-Ω-cocycle-Ab X A n refl ＝ refl
    is-refl-map-inv-Ω-cocycle-Ab =
      map-eq-transpose-equiv-inv
        ( equiv-Ω-cocycle-Ab X A n)
        ( inv
          ( preserves-refl-map-Ω
            ( pointed-map-postcomp-function-Pointed-Type X
              ( pointed-map-pointed-equiv
                ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n)))))

    compute-zero-right-map-cohomology-Ab-product-𝕊¹ :
      (a : type-cohomology-Ab X A (succ-ℕ n)) →
      map-cohomology-Ab-product-𝕊¹ X A n
        ( a , zero-Ab (cohomology-Ab X A n)) ＝
      map-precomp-cohomology-Ab pr1 A (succ-ℕ n) a
    compute-zero-right-map-cohomology-Ab-product-𝕊¹ =
      function-dependent-universal-property-trunc-Set
        ( λ a →
          set-Prop
            ( Id-Prop
              ( set-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
              ( map-cohomology-Ab-product-𝕊¹ X A n
                ( a , zero-Ab (cohomology-Ab X A n)))
              ( map-precomp-cohomology-Ab pr1 A (succ-ℕ n) a)))
        ( λ β →
          ( compute-class-map-cohomology-Ab-product-𝕊¹ X A n β refl) ∙
          ( ap
            ( class-cocycle-Ab (X × 𝕊¹) A (succ-ℕ n))
            ( ( ap
                ( λ w →
                  map-Ω-function-product-𝕊¹ X
                    ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
                    ( β , w))
                ( is-refl-map-inv-Ω-cocycle-Ab)) ∙
              ( ap
                ( map-precomp-cocycle-Ab pr1 A (succ-ℕ n) β ∙_)
                ( preserves-refl-map-Ω
                  ( pointed-map-loop-function-product-𝕊¹ X
                    ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))))) ∙
              ( right-unit))) ∙
          ( inv
            ( compute-class-map-precomp-cohomology-Ab pr1 A (succ-ℕ n) β)))
```

### The cohomology of a product with the circle is trivial if the cohomology of the type is trivial in two consecutive degrees

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-product-𝕊¹ :
      is-contr (type-cohomology-Ab X A (succ-ℕ n)) →
      is-contr (type-cohomology-Ab X A n) →
      is-contr (type-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
    is-contr-cohomology-Ab-product-𝕊¹ H K =
      is-contr-equiv'
        ( type-cohomology-Ab X A (succ-ℕ n) × type-cohomology-Ab X A n)
        ( equiv-cohomology-Ab-product-𝕊¹ X A n)
        ( is-contr-product H K)
```

### The map `Hⁿ(1 ; A) → Hⁿ⁺¹(𝕊¹ ; A)` is an equivalence

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-equiv-map-cohomology-Ab-unit-𝕊¹ :
      is-equiv (map-cohomology-Ab-unit-𝕊¹ A n)
    is-equiv-map-cohomology-Ab-unit-𝕊¹ =
      is-equiv-comp
        ( map-precomp-cohomology-Ab (right-axis-product-𝕊¹ star) A (succ-ℕ n))
        ( λ b →
          map-cohomology-Ab-product-𝕊¹ unit A n
            ( zero-Ab (cohomology-Ab unit A (succ-ℕ n)) , b))
        ( is-equiv-comp
          ( map-cohomology-Ab-product-𝕊¹ unit A n)
          ( λ b → (zero-Ab (cohomology-Ab unit A (succ-ℕ n)) , b))
          ( is-equiv-is-invertible
            ( pr2)
            ( λ (a , b) →
              eq-pair
                ( eq-is-contr
                  ( is-contr-cohomology-Ab-succ-is-contr unit A n
                    ( is-contr-unit)))
                ( refl))
            ( refl-htpy))
          ( is-equiv-map-equiv (equiv-cohomology-Ab-product-𝕊¹ unit A n)))
        ( is-equiv-map-precomp-cohomology-Ab-is-equiv
          ( right-axis-product-𝕊¹ star)
          ( A)
          ( succ-ℕ n)
          ( is-equiv-is-invertible pr2 refl-htpy refl-htpy))

  equiv-cohomology-Ab-unit-𝕊¹ :
    type-cohomology-Ab unit A n ≃ type-cohomology-Ab 𝕊¹ A (succ-ℕ n)
  equiv-cohomology-Ab-unit-𝕊¹ =
    ( map-cohomology-Ab-unit-𝕊¹ A n , is-equiv-map-cohomology-Ab-unit-𝕊¹)
```

### The restriction to the axes is a retraction of the sum of the actions of the projections

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (n : ℕ) (x : X)
  where

  abstract
    is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ :
      ( map-restriction-axes-cohomology-Ab-product-𝕊¹ A n x ∘
        map-add-projections-cohomology-Ab-product-𝕊¹ X A (succ-ℕ n)) ~
      id
    is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ (a , θ) =
      eq-pair
        ( ( preserves-add-hom-Ab
            ( cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
            ( cohomology-Ab X A (succ-ℕ n))
            ( hom-precomp-cohomology-Ab left-axis-product-𝕊¹ A (succ-ℕ n))) ∙
          ( ap-binary
            ( add-Ab (cohomology-Ab X A (succ-ℕ n)))
            ( ( inv
                ( preserves-comp-map-precomp-cohomology-Ab
                  ( pr1)
                  ( left-axis-product-𝕊¹)
                  ( A)
                  ( succ-ℕ n)
                  ( a))) ∙
              ( preserves-id-map-precomp-cohomology-Ab X A (succ-ℕ n) a))
            ( ( inv
                ( preserves-comp-map-precomp-cohomology-Ab
                  ( pr2)
                  ( left-axis-product-𝕊¹)
                  ( A)
                  ( succ-ℕ n)
                  ( θ))) ∙
              ( is-zero-map-precomp-cohomology-Ab-succ-const X base-𝕊¹ A n
                ( θ)))) ∙
          ( right-unit-law-add-Ab (cohomology-Ab X A (succ-ℕ n)) a))
        ( ( preserves-add-hom-Ab
            ( cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
            ( cohomology-Ab 𝕊¹ A (succ-ℕ n))
            ( hom-precomp-cohomology-Ab
              ( right-axis-product-𝕊¹ x)
              ( A)
              ( succ-ℕ n))) ∙
          ( ap-binary
            ( add-Ab (cohomology-Ab 𝕊¹ A (succ-ℕ n)))
            ( ( inv
                ( preserves-comp-map-precomp-cohomology-Ab
                  ( pr1)
                  ( right-axis-product-𝕊¹ x)
                  ( A)
                  ( succ-ℕ n)
                  ( a))) ∙
              ( is-zero-map-precomp-cohomology-Ab-succ-const 𝕊¹ x A n a))
            ( ( inv
                ( preserves-comp-map-precomp-cohomology-Ab
                  ( pr2)
                  ( right-axis-product-𝕊¹ x)
                  ( A)
                  ( succ-ℕ n)
                  ( θ))) ∙
              ( preserves-id-map-precomp-cohomology-Ab 𝕊¹ A (succ-ℕ n) θ))) ∙
          ( left-unit-law-add-Ab (cohomology-Ab 𝕊¹ A (succ-ℕ n)) θ))
```

### The first cohomology group of the product of a 0-connected type with the circle

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (H : is-0-connected X) (x : X)
  where

  abstract
    compute-zero-left-map-cohomology-Ab-product-𝕊¹-is-0-connected :
      (b : type-cohomology-Ab X A 0) →
      map-cohomology-Ab-product-𝕊¹ X A 0
        ( zero-Ab (cohomology-Ab X A 1) , b) ＝
      map-precomp-cohomology-Ab pr2 A 1
        ( map-cohomology-Ab-unit-𝕊¹ A 0
          ( map-precomp-cohomology-Ab (point x) A 0 b))
    compute-zero-left-map-cohomology-Ab-product-𝕊¹-is-0-connected b =
      ( ap
        ( map-cohomology-Ab-product-𝕊¹ X A 0)
        ( eq-pair
          ( inv
            ( preserves-zero-hom-Ab
              ( cohomology-Ab unit A 1)
              ( cohomology-Ab X A 1)
              ( hom-precomp-cohomology-Ab (terminal-map X) A 1)))
          ( inv
            ( is-retraction-map-precomp-cohomology-Ab-zero-terminal-map-is-0-connected
              ( A)
              ( H)
              ( x)
              ( b))))) ∙
      ( inv
        ( naturality-precomp-map-cohomology-Ab-product-𝕊¹
          ( terminal-map X)
          ( A)
          ( 0)
          ( zero-Ab (cohomology-Ab unit A 1))
          ( map-precomp-cohomology-Ab (point x) A 0 b))) ∙
      ( ap
        ( map-precomp-cohomology-Ab (map-product (terminal-map X) id) A 1)
        ( ( inv
            ( preserves-id-map-precomp-cohomology-Ab (unit × 𝕊¹) A 1 _)) ∙
          ( preserves-comp-map-precomp-cohomology-Ab
            ( right-axis-product-𝕊¹ star)
            ( pr2)
            ( A)
            ( 1)
            ( _)))) ∙
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( pr2)
          ( map-product (terminal-map X) id)
          ( A)
          ( 1)
          ( _)))

    is-section-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected :
      ( map-add-projections-cohomology-Ab-product-𝕊¹ X A 1 ∘
        map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0 x) ~
      id
    is-section-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected c =
      ( ap
        ( map-add-projections-cohomology-Ab-product-𝕊¹ X A 1 ∘
          map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0 x)
        ( α)) ∙
      ( ap
        ( map-add-projections-cohomology-Ab-product-𝕊¹ X A 1)
        ( is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0 x
          ( a , θ))) ∙
      ( inv α)
      where
      a : type-cohomology-Ab X A 1
      a = pr1 (map-inv-equiv (equiv-cohomology-Ab-product-𝕊¹ X A 0) c)
      b : type-cohomology-Ab X A 0
      b = pr2 (map-inv-equiv (equiv-cohomology-Ab-product-𝕊¹ X A 0) c)
      θ : type-cohomology-Ab 𝕊¹ A 1
      θ =
        map-cohomology-Ab-unit-𝕊¹ A 0
          ( map-precomp-cohomology-Ab (point x) A 0 b)
      α : c ＝ map-add-projections-cohomology-Ab-product-𝕊¹ X A 1 (a , θ)
      α =
        ( inv
          ( is-section-map-inv-equiv
            ( equiv-cohomology-Ab-product-𝕊¹ X A 0)
            ( c))) ∙
        ( ap
          ( map-cohomology-Ab-product-𝕊¹ X A 0)
          ( eq-pair
            ( inv (right-unit-law-add-Ab (cohomology-Ab X A 1) a))
            ( inv (left-unit-law-add-Ab (cohomology-Ab X A 0) b)))) ∙
        ( preserves-add-map-cohomology-Ab-product-𝕊¹ X A 0
          ( a)
          ( zero-Ab (cohomology-Ab X A 1))
          ( zero-Ab (cohomology-Ab X A 0))
          ( b)) ∙
        ( ap-binary
          ( add-Ab (cohomology-Ab (X × 𝕊¹) A 1))
          ( compute-zero-right-map-cohomology-Ab-product-𝕊¹ X A 0 a)
          ( compute-zero-left-map-cohomology-Ab-product-𝕊¹-is-0-connected b))

    is-equiv-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected :
      is-equiv (map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0 x)
    is-equiv-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected =
      is-equiv-is-invertible
        ( map-add-projections-cohomology-Ab-product-𝕊¹ X A 1)
        ( is-retraction-map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0 x)
        ( is-section-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected)
```

### The inclusion of `Hⁿ(X ; A)` in `Hⁿ⁺¹(X × 𝕊¹ ; A)`

The map `b ↦ σ (0 , b)` is an injective homomorphism of abelian groups, which
is natural in `X`. It is surjective if `Hⁿ⁺¹(X ; A)` is trivial.

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  map-right-summand-cohomology-Ab-product-𝕊¹ :
    type-cohomology-Ab X A n → type-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n)
  map-right-summand-cohomology-Ab-product-𝕊¹ b =
    map-cohomology-Ab-product-𝕊¹ X A n
      ( zero-Ab (cohomology-Ab X A (succ-ℕ n)) , b)

  hom-right-summand-cohomology-Ab-product-𝕊¹ :
    hom-Ab (cohomology-Ab X A n) (cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
  pr1 hom-right-summand-cohomology-Ab-product-𝕊¹ =
    map-right-summand-cohomology-Ab-product-𝕊¹
  pr2 hom-right-summand-cohomology-Ab-product-𝕊¹ {b} {b'} =
    ( ap
      ( λ z →
        map-cohomology-Ab-product-𝕊¹ X A n
          ( z , add-Ab (cohomology-Ab X A n) b b'))
      ( inv
        ( left-unit-law-add-Ab
          ( cohomology-Ab X A (succ-ℕ n))
          ( zero-Ab (cohomology-Ab X A (succ-ℕ n)))))) ∙
    ( preserves-add-map-cohomology-Ab-product-𝕊¹ X A n _ _ b b')

  abstract
    is-injective-map-right-summand-cohomology-Ab-product-𝕊¹ :
      is-injective map-right-summand-cohomology-Ab-product-𝕊¹
    is-injective-map-right-summand-cohomology-Ab-product-𝕊¹ p =
      ap pr2 (is-injective-equiv (equiv-cohomology-Ab-product-𝕊¹ X A n) p)

    is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr :
      is-contr (type-cohomology-Ab X A (succ-ℕ n)) →
      (c : type-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n)) →
      map-right-summand-cohomology-Ab-product-𝕊¹
        ( pr2 (map-inv-equiv (equiv-cohomology-Ab-product-𝕊¹ X A n) c)) ＝
      c
    is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr H c =
      ( ap
        ( map-cohomology-Ab-product-𝕊¹ X A n)
        ( eq-pair (eq-is-contr H) refl)) ∙
      ( is-section-map-inv-equiv (equiv-cohomology-Ab-product-𝕊¹ X A n) c)

module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  abstract
    naturality-precomp-map-right-summand-cohomology-Ab-product-𝕊¹ :
      (b : type-cohomology-Ab X A n) →
      map-precomp-cohomology-Ab (map-product h (id {A = 𝕊¹})) A (succ-ℕ n)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ X A n b) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ X' A n
        ( map-precomp-cohomology-Ab h A n b)
    naturality-precomp-map-right-summand-cohomology-Ab-product-𝕊¹ b =
      ( naturality-precomp-map-cohomology-Ab-product-𝕊¹ h A n _ b) ∙
      ( ap
        ( λ z →
          map-cohomology-Ab-product-𝕊¹ X' A n
            ( z , map-precomp-cohomology-Ab h A n b))
        ( preserves-zero-hom-Ab
          ( cohomology-Ab X A (succ-ℕ n))
          ( cohomology-Ab X' A (succ-ℕ n))
          ( hom-precomp-cohomology-Ab h A (succ-ℕ n))))

module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  abstract
    naturality-hom-map-right-summand-cohomology-Ab-product-𝕊¹ :
      (b : type-cohomology-Ab X A n) →
      map-hom-cohomology-Ab (X × 𝕊¹) A B φ (succ-ℕ n)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ X A n b) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ X B n
        ( map-hom-cohomology-Ab X A B φ n b)
    naturality-hom-map-right-summand-cohomology-Ab-product-𝕊¹ b =
      ( naturality-hom-map-cohomology-Ab-product-𝕊¹ X A B φ n _ b) ∙
      ( ap
        ( λ z →
          map-cohomology-Ab-product-𝕊¹ X B n
            ( z , map-hom-cohomology-Ab X A B φ n b))
        ( preserves-zero-hom-Ab
          ( cohomology-Ab X A (succ-ℕ n))
          ( cohomology-Ab X B (succ-ℕ n))
          ( hom-hom-cohomology-Ab X A B φ (succ-ℕ n))))
```

### The map `Hⁿ(1 ; A) → Hⁿ⁺¹(𝕊¹ ; A)` preserves addition and is natural in the abelian group

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    preserves-add-map-cohomology-Ab-unit-𝕊¹ :
      (b b' : type-cohomology-Ab unit A n) →
      map-cohomology-Ab-unit-𝕊¹ A n (add-Ab (cohomology-Ab unit A n) b b') ＝
      add-Ab
        ( cohomology-Ab 𝕊¹ A (succ-ℕ n))
        ( map-cohomology-Ab-unit-𝕊¹ A n b)
        ( map-cohomology-Ab-unit-𝕊¹ A n b')
    preserves-add-map-cohomology-Ab-unit-𝕊¹ b b' =
      ( ap
        ( map-precomp-cohomology-Ab (right-axis-product-𝕊¹ star) A (succ-ℕ n))
        ( preserves-add-hom-Ab
          ( cohomology-Ab unit A n)
          ( cohomology-Ab (unit × 𝕊¹) A (succ-ℕ n))
          ( hom-right-summand-cohomology-Ab-product-𝕊¹ unit A n))) ∙
      ( preserves-add-hom-Ab
        ( cohomology-Ab (unit × 𝕊¹) A (succ-ℕ n))
        ( cohomology-Ab 𝕊¹ A (succ-ℕ n))
        ( hom-precomp-cohomology-Ab (right-axis-product-𝕊¹ star) A (succ-ℕ n)))

module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B) (n : ℕ)
  where

  abstract
    naturality-hom-map-cohomology-Ab-unit-𝕊¹ :
      (b : type-cohomology-Ab unit A n) →
      map-hom-cohomology-Ab 𝕊¹ A B φ (succ-ℕ n)
        ( map-cohomology-Ab-unit-𝕊¹ A n b) ＝
      map-cohomology-Ab-unit-𝕊¹ B n (map-hom-cohomology-Ab unit A B φ n b)
    naturality-hom-map-cohomology-Ab-unit-𝕊¹ b =
      ( inv
        ( coherence-square-map-hom-map-precomp-cohomology-Ab
          ( right-axis-product-𝕊¹ star)
          ( A)
          ( B)
          ( φ)
          ( succ-ℕ n)
          ( map-right-summand-cohomology-Ab-product-𝕊¹ unit A n b))) ∙
      ( ap
        ( map-precomp-cohomology-Ab (right-axis-product-𝕊¹ star) B (succ-ℕ n))
        ( naturality-hom-map-right-summand-cohomology-Ab-product-𝕊¹ unit A B φ
          ( n)
          ( b)))
```

### The restriction of the difference map applied to a class of the right summand

Consider maps `f : S → W × 𝕊¹` and `g : S → B` such that `Hⁿ⁺¹(B ; A)` is
trivial, and a map `j : T × 𝕊¹ → S` such that `f ∘ j` is of the form `k × id`.
Then the restriction along `j` of the difference of the class `σ β` and any
class in `Hⁿ⁺¹(B ; A)` is `σ (- k* β)`.

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {W : UU l2} {B : UU l3} {T : UU l4}
  (f : S → W × 𝕊¹) (g : S → B) (A : Ab l5) (n : ℕ)
  (H : is-contr (type-cohomology-Ab B A (succ-ℕ n)))
  (j : T × 𝕊¹ → S) (k : T → W) (K : f ∘ j ~ map-product k id)
  where

  abstract
    compute-map-precomp-difference-map-right-summand-cohomology-Ab-product-𝕊¹ :
      (β : type-cohomology-Ab W A n) (b : type-cohomology-Ab B A (succ-ℕ n)) →
      map-precomp-cohomology-Ab j A (succ-ℕ n)
        ( difference-map-cohomology-Ab f g A (succ-ℕ n)
          ( map-right-summand-cohomology-Ab-product-𝕊¹ W A n β)
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ T A n
        ( neg-Ab (cohomology-Ab T A n) (map-precomp-cohomology-Ab k A n β))
    compute-map-precomp-difference-map-right-summand-cohomology-Ab-product-𝕊¹
      β b =
      ( compute-map-precomp-difference-map-cohomology-Ab f g j A (succ-ℕ n)
        ( _)
        ( b)) ∙
      ( ap
        ( difference-map-cohomology-Ab (f ∘ j) (g ∘ j) A (succ-ℕ n) _)
        ( eq-is-contr H)) ∙
      ( right-zero-law-difference-map-cohomology-Ab (f ∘ j) (g ∘ j) A
        ( succ-ℕ n)
        ( _)) ∙
      ( ap
        ( neg-Ab (cohomology-Ab (T × 𝕊¹) A (succ-ℕ n)))
        ( ( htpy-map-precomp-cohomology-Ab A (succ-ℕ n) K _) ∙
          ( naturality-precomp-map-right-summand-cohomology-Ab-product-𝕊¹ k A n
            ( β)))) ∙
      ( inv
        ( preserves-negatives-hom-Ab
          ( cohomology-Ab T A n)
          ( cohomology-Ab (T × 𝕊¹) A (succ-ℕ n))
          ( hom-right-summand-cohomology-Ab-product-𝕊¹ T A n)))
```
