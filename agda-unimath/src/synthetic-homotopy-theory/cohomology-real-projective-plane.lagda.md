# Cohomology of the real projective plane

```agda
module synthetic-homotopy-theory.cohomology-real-projective-plane where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.existential-quantification
open import foundation.functoriality-propositional-truncation
open import foundation.identity-types
open import foundation.propositional-truncations
open import foundation.sets
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cofibers-of-maps
open import synthetic-homotopy-theory.cohomology-circle
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.real-projective-plane
```

</details>

## Idea

The [real projective plane](synthetic-homotopy-theory.real-projective-plane.md)
`ℝP²` is the [cofiber](synthetic-homotopy-theory.cofibers-of-maps.md) of the
[squaring map](synthetic-homotopy-theory.power-maps-circle.md) of the
[circle](synthetic-homotopy-theory.circle.md), which acts on
`Γ := H¹(𝕊¹ ; A)` by
[multiplication by `2`](synthetic-homotopy-theory.cohomology-circle.md). The
Mayer–Vietoris sequence of the
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
of this cofiber therefore reads

```text
                     2
  0 → H¹(ℝP² ; A) → Γ ---> Γ → H²(ℝP² ; A) → 0,
```

and `Hⁿ(ℝP² ; A)` is trivial for `n ≥ 3`. In other words:

- The restriction `H¹(ℝP² ; A) → Γ` to the circle is injective, and its image
  consists of the elements `θ` such that `2θ = 0`.
- The connecting homomorphism `Γ → H²(ℝP² ; A)` is surjective, and its kernel
  consists of the elements of the form `2θ`.

## Definitions

### The connecting homomorphism `H¹(𝕊¹ ; A) → H²(ℝP² ; A)`

```agda
module _
  {l : Level} (A : Ab l)
  where

  hom-connecting-cohomology-Ab-real-projective-plane :
    hom-Ab (cohomology-Ab 𝕊¹ A 1) (cohomology-Ab real-projective-plane A 2)
  hom-connecting-cohomology-Ab-real-projective-plane =
    hom-connecting-cohomology-Ab
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
      ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
      ( A)
      ( 1)

  connecting-map-cohomology-Ab-real-projective-plane :
    type-cohomology-Ab 𝕊¹ A 1 → type-cohomology-Ab real-projective-plane A 2
  connecting-map-cohomology-Ab-real-projective-plane =
    map-hom-Ab
      ( cohomology-Ab 𝕊¹ A 1)
      ( cohomology-Ab real-projective-plane A 2)
      ( hom-connecting-cohomology-Ab-real-projective-plane)
```

## Properties

### The difference map of the real projective plane in degree one

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-difference-map-cohomology-Ab-real-projective-plane :
      (θ : type-cohomology-Ab 𝕊¹ A 1) (b : type-cohomology-Ab unit A 1) →
      difference-map-cohomology-Ab
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( A)
        ( 1)
        ( θ)
        ( b) ＝
      neg-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) θ)
    compute-difference-map-cohomology-Ab-real-projective-plane θ b =
      ( ap
        ( difference-map-cohomology-Ab
          ( power-int-𝕊¹ (int-ℕ 2))
          ( terminal-map 𝕊¹)
          ( A)
          ( 1)
          ( θ))
        ( eq-is-contr
          ( is-contr-cohomology-Ab-succ-is-contr unit A 0 is-contr-unit))) ∙
      ( right-zero-law-difference-map-cohomology-Ab
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( A)
        ( 1)
        ( θ)) ∙
      ( ap
        ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( compute-map-precomp-cohomology-Ab-power-int-𝕊¹ A (int-ℕ 2) θ))
```

### The first cohomology group of the real projective plane

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-injective-map-precomp-cohomology-Ab-inl-real-projective-plane :
      (c c' : type-cohomology-Ab real-projective-plane A 1) →
      map-precomp-cohomology-Ab inl-real-projective-plane A 1 c ＝
      map-precomp-cohomology-Ab inl-real-projective-plane A 1 c' →
      c ＝ c'
    is-injective-map-precomp-cohomology-Ab-inl-real-projective-plane c c' p =
      eq-eq-restriction-cohomology-Ab
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( A)
        ( 0)
        ( λ w →
          unit-trunc-Prop
            ( zero-Ab (cohomology-Ab 𝕊¹ A 0) ,
              map-precomp-cohomology-Ab (point base-𝕊¹) A 0 w ,
              ( left-zero-law-difference-map-cohomology-Ab
                ( power-int-𝕊¹ (int-ℕ 2))
                ( terminal-map 𝕊¹)
                ( A)
                ( 0)
                ( _)) ∙
              ( is-retraction-map-precomp-cohomology-Ab-zero-terminal-map-is-0-connected
                ( A)
                ( is-0-connected-𝕊¹)
                ( base-𝕊¹)
                ( w))))
        ( c)
        ( c')
        ( p)
        ( eq-is-contr
          ( is-contr-cohomology-Ab-succ-is-contr unit A 0 is-contr-unit))

    is-zero-integer-multiple-two-map-precomp-cohomology-Ab-inl-real-projective-plane :
      (c : type-cohomology-Ab real-projective-plane A 1) →
      integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( int-ℕ 2)
        ( map-precomp-cohomology-Ab inl-real-projective-plane A 1 c) ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1)
    is-zero-integer-multiple-two-map-precomp-cohomology-Ab-inl-real-projective-plane
      c =
      ( inv (neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) _)) ∙
      ( ap
        ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( ( inv
            ( compute-difference-map-cohomology-Ab-real-projective-plane A
              ( _)
              ( _))) ∙
          ( is-zero-difference-map-restriction-cohomology-Ab
            ( power-int-𝕊¹ (int-ℕ 2))
            ( terminal-map 𝕊¹)
            ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
            ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
            ( A)
            ( 1)
            ( c)))) ∙
      ( neg-zero-Ab (cohomology-Ab 𝕊¹ A 1))

    exists-class-is-zero-integer-multiple-two-cohomology-Ab-real-projective-plane :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) θ ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1) →
      exists
        ( type-cohomology-Ab real-projective-plane A 1)
        ( λ c →
          Id-Prop
            ( set-cohomology-Ab 𝕊¹ A 1)
            ( map-precomp-cohomology-Ab inl-real-projective-plane A 1 c)
            ( θ))
    exists-class-is-zero-integer-multiple-two-cohomology-Ab-real-projective-plane
      θ p =
      map-trunc-Prop
        ( λ (c , q , _) → (c , q))
        ( exists-class-is-zero-difference-map-cohomology-Ab
          ( power-int-𝕊¹ (int-ℕ 2))
          ( terminal-map 𝕊¹)
          ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
          ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
          ( A)
          ( 1)
          ( θ)
          ( zero-Ab (cohomology-Ab unit A 1))
          ( ( compute-difference-map-cohomology-Ab-real-projective-plane A
              ( θ)
              ( _)) ∙
            ( ap (neg-Ab (cohomology-Ab 𝕊¹ A 1)) p) ∙
            ( neg-zero-Ab (cohomology-Ab 𝕊¹ A 1))))
```

### The second cohomology group of the real projective plane

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-surjective-connecting-map-cohomology-Ab-real-projective-plane :
      (e : type-cohomology-Ab real-projective-plane A 2) →
      exists
        ( type-cohomology-Ab 𝕊¹ A 1)
        ( λ θ →
          Id-Prop
            ( set-cohomology-Ab real-projective-plane A 2)
            ( connecting-map-cohomology-Ab-real-projective-plane A θ)
            ( e))
    is-surjective-connecting-map-cohomology-Ab-real-projective-plane e =
      exists-class-is-zero-restriction-cohomology-Ab
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( A)
        ( 1)
        ( e)
        ( eq-is-contr (is-contr-cohomology-Ab-succ-succ-𝕊¹ A 0))
        ( eq-is-contr
          ( is-contr-cohomology-Ab-succ-is-contr unit A 1 is-contr-unit))

    is-zero-connecting-map-integer-multiple-two-cohomology-Ab-real-projective-plane :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      connecting-map-cohomology-Ab-real-projective-plane A
        ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) θ) ＝
      zero-Ab (cohomology-Ab real-projective-plane A 2)
    is-zero-connecting-map-integer-multiple-two-cohomology-Ab-real-projective-plane
      θ =
      ( inv (neg-neg-Ab (cohomology-Ab real-projective-plane A 2) _)) ∙
      ( ap
        ( neg-Ab (cohomology-Ab real-projective-plane A 2))
        ( ( inv
            ( preserves-negatives-hom-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( cohomology-Ab real-projective-plane A 2)
              ( hom-connecting-cohomology-Ab-real-projective-plane A))) ∙
          ( ap
            ( connecting-map-cohomology-Ab-real-projective-plane A)
            ( inv
              ( compute-difference-map-cohomology-Ab-real-projective-plane A
                ( θ)
                ( zero-Ab (cohomology-Ab unit A 1))))) ∙
          ( is-zero-connecting-map-difference-map-cohomology-Ab
            ( power-int-𝕊¹ (int-ℕ 2))
            ( terminal-map 𝕊¹)
            ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
            ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
            ( A)
            ( 1)
            ( θ)
            ( zero-Ab (cohomology-Ab unit A 1))))) ∙
      ( neg-zero-Ab (cohomology-Ab real-projective-plane A 2))

    exists-integer-multiple-two-is-zero-connecting-map-cohomology-Ab-real-projective-plane :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      connecting-map-cohomology-Ab-real-projective-plane A θ ＝
      zero-Ab (cohomology-Ab real-projective-plane A 2) →
      exists
        ( type-cohomology-Ab 𝕊¹ A 1)
        ( λ θ' →
          Id-Prop
            ( set-cohomology-Ab 𝕊¹ A 1)
            ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) θ')
            ( θ))
    exists-integer-multiple-two-is-zero-connecting-map-cohomology-Ab-real-projective-plane
      θ p =
      map-trunc-Prop
        ( λ (a , b , q) →
          ( neg-Ab (cohomology-Ab 𝕊¹ A 1) a ,
            ( ap
              ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2))
              ( inv (integer-multiple-neg-one-Ab (cohomology-Ab 𝕊¹ A 1) a))) ∙
            ( swap-integer-multiple-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( int-ℕ 2)
              ( neg-one-ℤ)
              ( a)) ∙
            ( integer-multiple-neg-one-Ab (cohomology-Ab 𝕊¹ A 1) _) ∙
            ( inv
              ( compute-difference-map-cohomology-Ab-real-projective-plane A
                ( a)
                ( b))) ∙
            ( q)))
        ( exists-difference-is-zero-connecting-map-cohomology-Ab
          ( power-int-𝕊¹ (int-ℕ 2))
          ( terminal-map 𝕊¹)
          ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
          ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
          ( A)
          ( 1)
          ( θ)
          ( p))
```

### The cohomology groups of the real projective plane are trivial in degrees at least three

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-succ-succ-real-projective-plane :
      is-contr
        ( type-cohomology-Ab real-projective-plane A
          ( succ-ℕ (succ-ℕ (succ-ℕ n))))
    is-contr-cohomology-Ab-succ-succ-succ-real-projective-plane =
      is-contr-cohomology-Ab-succ-universal-property-pushout
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( A)
        ( succ-ℕ (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n)
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-is-contr unit A
          ( succ-ℕ (succ-ℕ n))
          ( is-contr-unit))
```

### The connecting homomorphism `H¹(𝕊¹ ; A) → H²(ℝP² ; A)` is natural in the abelian group

```agda
module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  where

  abstract
    naturality-hom-connecting-map-cohomology-Ab-real-projective-plane :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-hom-cohomology-Ab real-projective-plane A B φ 2
        ( connecting-map-cohomology-Ab-real-projective-plane A θ) ＝
      connecting-map-cohomology-Ab-real-projective-plane B
        ( map-hom-cohomology-Ab 𝕊¹ A B φ 1 θ)
    naturality-hom-connecting-map-cohomology-Ab-real-projective-plane =
      naturality-hom-connecting-map-cohomology-Ab
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
        ( A)
        ( B)
        ( φ)
        ( 1)
```
