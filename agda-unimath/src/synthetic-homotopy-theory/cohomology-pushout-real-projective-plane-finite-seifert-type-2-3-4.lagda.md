# The cohomology of the pushout of the real projective plane and the finite Seifert type `M(2 , 3 , 4)`

```agda
module synthetic-homotopy-theory.cohomology-pushout-real-projective-plane-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.difference-integers
open import elementary-number-theory.divisibility-integers
open import elementary-number-theory.group-of-integers
open import elementary-number-theory.integers
open import elementary-number-theory.modular-arithmetic
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.natural-numbers
open import elementary-number-theory.parity-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.standard-cyclic-groups

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-propositional-truncation
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.sets
open import foundation.surjective-maps
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.abelian-groups-isomorphic-to-standard-cyclic-groups
open import group-theory.free-groups-with-one-generator
open import group-theory.homomorphisms-abelian-groups
open import group-theory.homomorphisms-standard-cyclic-group-of-order-two-abelian-groups
open import group-theory.integer-linear-expressions-abelian-groups
open import group-theory.integer-matrices-of-odd-determinant-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups
open import group-theory.integer-powers-of-elements-groups
open import group-theory.multiples-of-elements-abelian-groups

open import linear-algebra.constant-tuples

open import lists.functoriality-tuples
open import lists.tuples

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.circle-bundle-real-projective-plane
open import synthetic-homotopy-theory.cohomology-circle
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-finite-seifert-type-2-2-4
open import synthetic-homotopy-theory.cohomology-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.cohomology-finite-seifert-types
open import synthetic-homotopy-theory.cohomology-real-projective-plane
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.real-projective-plane
open import synthetic-homotopy-theory.third-cohomology-group-three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4
```

</details>

## Idea

Consider the
[pushout](synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4.md)

```text
                  p
    M(2 , 2 , 4) -----> M(2 , 3 , 4)
         |                   |
       q |                   |
         ∨                 ⌜ ∨
        ℝP² ---------------> E
```

of the circle bundle `q` and the three-sheeted cover `p`, and an
[abelian group](group-theory.abelian-groups.md) `A`. We show that the
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
`H²(E ; A)`, `H³(E ; A)` and `H⁴(E ; A)` are trivial if multiplication by `3` is
an [equivalence](foundation-core.equivalences.md) on `A`.

By the Mayer–Vietoris sequence it suffices to show that the difference maps

```text
  dₙ : Hⁿ(ℝP² ; A) × Hⁿ(M(2 , 3 , 4) ; A) → Hⁿ(M(2 , 2 , 4) ; A)
```

are surjective for `n = 1, 2, 3` and have trivial kernel for `n = 2, 3, 4`.

- The type `E` is 1-connected, so `H¹(E ; A)` is trivial and `d₁` has trivial
  kernel. In the coordinates of the three types, `d₁` is given by an integer
  matrix acting on the elements `x` of `Γ := H¹(𝕊¹ ; A)` with `2x ＝ 0`. Its
  entries are read off from the group `ℤ/2`, and they do not depend on `A`,
  because every such `x` is the image of the generator under a homomorphism
  `ℤ/2 → A`. For `A := ℤ/2` we see that the matrix reflects evenness, so its
  determinant is odd and `d₁` is surjective.
- Multiplication by `2` is zero on `H²(ℝP² ; ℤ)` and on `H²(M(2 , 3 , 4) ; ℤ)`,
  and `H¹(M(2 , 2 , 4) ; ℤ)` is trivial. Hence every class in `H²(E ; ℤ)`
  vanishes after multiplication by `2`. Since the map `K(ℤ , 2) → K(ℤ , 2)`
  induced by multiplication by `2` is 1-truncated and `E` is 1-connected,
  `H²(E ; ℤ)` is trivial. Therefore `d₂` has trivial kernel for `A := ℤ`. As
  before, `d₂` is given by an integer matrix acting on `Γ/2Γ`, with entries read
  off from the group `ℤ`, and this matrix reflects evenness. Hence `d₂` is
  surjective and has trivial kernel for every `A`.
- The group `H³(ℝP² ; A)` is trivial, and
  [the three-sheeted cover](synthetic-homotopy-theory.third-cohomology-group-three-sheeted-cover-finite-seifert-type-2-3-4.md)
  induces a bijection on `H³` if multiplication by `3` is an equivalence on `A`.
- The groups `H⁴(ℝP² ; A)` and `H⁴(M(2 , 3 , 4) ; A)` are trivial.

## Properties

### The first cohomology group of the pushout is trivial

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-contr-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 1))
    is-contr-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-contr-cohomology-Ab-succ-is-merely-null-homotopic-map
        ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( A)
        ( 0)
        ( λ f →
          unit-trunc-Prop
            ( is-null-homotopic-map-is-1-type-pushout-real-projective-plane-finite-Seifert-type-2-3-4
              ( is-trunc-eilenberg-mac-lane-space-Ab A 0)
              ( f)))
```

### Homomorphisms from `ℤ` and `ℤ/2` determined by classes in the first cohomology group of the circle

```agda
module _
  {l : Level} (A : Ab l) (x : type-cohomology-Ab 𝕊¹ A 1)
  where

  hom-element-first-cohomology-ℤ-Ab-𝕊¹ : hom-Ab ℤ-Ab A
  hom-element-first-cohomology-ℤ-Ab-𝕊¹ =
    hom-element-Group
      ( group-Ab A)
      ( map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)

  abstract
    compute-map-hom-element-first-cohomology-ℤ-Ab-𝕊¹ :
      map-hom-cohomology-Ab 𝕊¹ ℤ-Ab A hom-element-first-cohomology-ℤ-Ab-𝕊¹ 1
        ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ) ＝
      x
    compute-map-hom-element-first-cohomology-ℤ-Ab-𝕊¹ =
      ( naturality-hom-map-first-cohomology-Ab-𝕊¹ ℤ-Ab A
        ( hom-element-first-cohomology-ℤ-Ab-𝕊¹)
        ( one-ℤ)) ∙
      ( ap
        ( map-first-cohomology-Ab-𝕊¹ A)
        ( integer-power-one-Group
          ( group-Ab A)
          ( map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x))) ∙
      ( is-section-map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)

module _
  {l : Level} (A : Ab l) (x : type-cohomology-Ab 𝕊¹ A 1)
  ( p :
    integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) x ＝
    zero-Ab (cohomology-Ab 𝕊¹ A 1))
  where

  abstract
    is-zero-integer-multiple-two-map-inv-first-cohomology-Ab-𝕊¹ :
      integer-multiple-Ab A
        ( int-ℕ 2)
        ( map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x) ＝
      zero-Ab A
    is-zero-integer-multiple-two-map-inv-first-cohomology-Ab-𝕊¹ =
      is-injective-equiv
        ( equiv-first-cohomology-Ab-𝕊¹ A)
        ( ( preserves-integer-multiples-hom-Ab A
            ( cohomology-Ab 𝕊¹ A 1)
            ( hom-first-cohomology-Ab-𝕊¹ A)
            ( int-ℕ 2)
            ( map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)) ∙
          ( ap
            ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2))
            ( is-section-map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)) ∙
          ( p) ∙
          ( inv
            ( preserves-zero-hom-Ab A
              ( cohomology-Ab 𝕊¹ A 1)
              ( hom-first-cohomology-Ab-𝕊¹ A))))

  hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ : hom-Ab (ℤ-Mod-Ab 2) A
  hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ =
    hom-element-ℤ-Mod-2-Ab A
      ( map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)
      ( is-zero-integer-multiple-two-map-inv-first-cohomology-Ab-𝕊¹)

  abstract
    compute-map-hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ :
      map-hom-cohomology-Ab 𝕊¹
        ( ℤ-Mod-Ab 2)
        ( A)
        ( hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹)
        ( 1)
        ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2)) ＝
      x
    compute-map-hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ =
      ( naturality-hom-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) A
        ( hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹)
        ( one-ℤ-Mod 2)) ∙
      ( is-section-map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)
```

### Multiplication by `2` on coefficients is zero on the second cohomology groups of `ℝP²` and of `M(2 , 3 , 4)`

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-zero-map-hom-integer-multiple-two-cohomology-Ab-two-real-projective-plane :
      (e : type-cohomology-Ab real-projective-plane A 2) →
      map-hom-cohomology-Ab real-projective-plane A A
        ( hom-integer-multiple-Ab A (int-ℕ 2))
        ( 2)
        ( e) ＝
      zero-Ab (cohomology-Ab real-projective-plane A 2)
    is-zero-map-hom-integer-multiple-two-cohomology-Ab-two-real-projective-plane
      e =
      apply-universal-property-trunc-Prop
        ( is-surjective-connecting-map-cohomology-Ab-real-projective-plane A e)
        ( Id-Prop
          ( set-cohomology-Ab real-projective-plane A 2)
          ( _)
          ( _))
        ( λ (θ , r) →
          ( ap
            ( map-hom-cohomology-Ab real-projective-plane A A
              ( hom-integer-multiple-Ab A (int-ℕ 2))
              ( 2))
            ( inv r)) ∙
          ( naturality-hom-connecting-map-cohomology-Ab-real-projective-plane
            ( A)
            ( A)
            ( hom-integer-multiple-Ab A (int-ℕ 2))
            ( θ)) ∙
          ( ap
            ( connecting-map-cohomology-Ab-real-projective-plane A)
            ( compute-map-hom-integer-multiple-first-cohomology-Ab-𝕊¹ A
              ( int-ℕ 2)
              ( θ))) ∙
          ( is-zero-connecting-map-integer-multiple-two-cohomology-Ab-real-projective-plane
            ( A)
            ( θ)))

    is-zero-map-hom-integer-multiple-two-cohomology-Ab-two-finite-Seifert-type-2-3-4 :
      (e : type-cohomology-Ab finite-Seifert-type-2-3-4 A 2) →
      map-hom-cohomology-Ab finite-Seifert-type-2-3-4 A A
        ( hom-integer-multiple-Ab A (int-ℕ 2))
        ( 2)
        ( e) ＝
      zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2)
    is-zero-map-hom-integer-multiple-two-cohomology-Ab-two-finite-Seifert-type-2-3-4
      e =
      apply-universal-property-trunc-Prop
        ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
          ( A)
          ( e))
        ( Id-Prop
          ( set-cohomology-Ab finite-Seifert-type-2-3-4 A 2)
          ( _)
          ( _))
        ( λ where
          ( θ ∷ empty-tuple , r) →
            ( ap
              ( map-hom-cohomology-Ab finite-Seifert-type-2-3-4 A A
                ( hom-integer-multiple-Ab A (int-ℕ 2))
                ( 2))
              ( inv r)) ∙
            ( naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
              ( A)
              ( A)
              ( hom-integer-multiple-Ab A (int-ℕ 2))
              ( θ ∷ empty-tuple)) ∙
            ( ap
              ( λ t →
                map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
                  ( A)
                  ( t ∷ empty-tuple))
              ( compute-map-hom-integer-multiple-first-cohomology-Ab-𝕊¹ A
                ( int-ℕ 2)
                ( θ))) ∙
            ( is-zero-map-presentation-relations-second-cohomology-Ab-finite-Seifert-type-2-3-4
              ( A)
              ( θ ∷ empty-tuple)))
```

### The first cohomology group of `M(2 , 2 , 4)` with coefficients in `ℤ` is trivial

```agda
abstract
  is-contr-cohomology-Ab-one-finite-Seifert-type-2-2-4-ℤ :
    is-contr (type-cohomology-Ab finite-Seifert-type-2-2-4 ℤ-Ab 1)
  pr1 is-contr-cohomology-Ab-one-finite-Seifert-type-2-2-4-ℤ =
    zero-Ab (cohomology-Ab finite-Seifert-type-2-2-4 ℤ-Ab 1)
  pr2 is-contr-cohomology-Ab-one-finite-Seifert-type-2-2-4-ℤ c =
    is-injective-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
      ( ℤ-Ab)
      ( ( preserves-zero-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
          ( ℤ-Ab)) ∙
        ( inv
          ( f ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
                ( ℤ-Ab)
                ( c))
              ( is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
                ( ℤ-Ab)
                ( c)))))
    where
    f :
      (t : tuple (type-cohomology-Ab 𝕊¹ ℤ-Ab 1) 2) →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
        ( relations-kernel-difference-finite-Seifert-type-2-2-4)
        ( t) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ ℤ-Ab 1)) →
      t ＝ constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ ℤ-Ab 1))
    f (x ∷ y ∷ empty-tuple) r =
      ap-binary _∷_
        ( is-zero-is-zero-integer-multiple-two-is-equiv-hom-ℤ-Ab
          ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
          ( hom-first-cohomology-Ab-𝕊¹ ℤ-Ab)
          ( is-equiv-map-first-cohomology-Ab-𝕊¹ ℤ-Ab)
          ( x)
          ( ap head-tuple r))
        ( ap
          ( _∷ empty-tuple)
          ( is-zero-is-zero-integer-multiple-two-is-equiv-hom-ℤ-Ab
            ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
            ( hom-first-cohomology-Ab-𝕊¹ ℤ-Ab)
            ( is-equiv-map-first-cohomology-Ab-𝕊¹ ℤ-Ab)
            ( y)
            ( ap (head-tuple ∘ tail-tuple) r)))
```

### The second cohomology group of the pushout with coefficients in `ℤ` is trivial

```agda
abstract
  is-injective-map-hom-integer-multiple-two-ℤ-Ab :
    is-injective
      ( map-hom-Ab ℤ-Ab ℤ-Ab (hom-integer-multiple-Ab ℤ-Ab (int-ℕ 2)))
  is-injective-map-hom-integer-multiple-two-ℤ-Ab {x} {y} r =
    is-injective-left-mul-ℤ
      ( int-ℕ 2)
      ( λ ())
      ( ( inv (compute-integer-multiple-ℤ-Ring (int-ℕ 2) x)) ∙
        ( r) ∙
        ( compute-integer-multiple-ℤ-Ring (int-ℕ 2) y))

  is-contr-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4-ℤ :
    is-contr
      ( type-cohomology-Ab
        ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( ℤ-Ab)
        ( 2))
  pr1
    is-contr-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4-ℤ =
    zero-Ab
      ( cohomology-Ab
        ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( ℤ-Ab)
        ( 2))
  pr2
    is-contr-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4-ℤ
    e =
    inv
      ( is-zero-is-zero-map-hom-cohomology-Ab-two-is-injective
        ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( ℤ-Ab)
        ( ℤ-Ab)
        ( hom-integer-multiple-Ab ℤ-Ab (int-ℕ 2))
        ( is-injective-map-hom-integer-multiple-two-ℤ-Ab)
        ( λ T K g →
          unit-trunc-Prop
            ( is-null-homotopic-map-is-1-type-pushout-real-projective-plane-finite-Seifert-type-2-3-4
              ( K)
              ( g)))
        ( e)
        ( is-zero-is-zero-restriction-cohomology-Ab
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( cocone-pushout
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( up-pushout
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( ℤ-Ab)
          ( 1)
          ( λ w →
            unit-trunc-Prop
              ( zero-Ab (cohomology-Ab real-projective-plane ℤ-Ab 1) ,
                zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab 1) ,
                eq-is-contr
                  ( is-contr-cohomology-Ab-one-finite-Seifert-type-2-2-4-ℤ)))
          ( map-hom-cohomology-Ab
            ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( ℤ-Ab)
            ( ℤ-Ab)
            ( hom-integer-multiple-Ab ℤ-Ab (int-ℕ 2))
            ( 2)
            ( e))
          ( ( coherence-square-map-hom-map-precomp-cohomology-Ab
              ( inl-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( ℤ-Ab)
              ( ℤ-Ab)
              ( hom-integer-multiple-Ab ℤ-Ab (int-ℕ 2))
              ( 2)
              ( e)) ∙
            ( is-zero-map-hom-integer-multiple-two-cohomology-Ab-two-real-projective-plane
              ( ℤ-Ab)
              ( _)))
          ( ( coherence-square-map-hom-map-precomp-cohomology-Ab
              ( inr-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( ℤ-Ab)
              ( ℤ-Ab)
              ( hom-integer-multiple-Ab ℤ-Ab (int-ℕ 2))
              ( 2)
              ( e)) ∙
            ( is-zero-map-hom-integer-multiple-two-cohomology-Ab-two-finite-Seifert-type-2-3-4
              ( ℤ-Ab)
              ( _)))))
```

### The difference map of the pushout

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    type-cohomology-Ab real-projective-plane A n →
    type-cohomology-Ab finite-Seifert-type-2-3-4 A n →
    type-cohomology-Ab finite-Seifert-type-2-2-4 A n
  difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    difference-map-cohomology-Ab
      ( map-circle-bundle-real-projective-plane)
      ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( A)
      ( n)
```

### Naturality of the coordinates of the difference map in degree one

```agda
module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  where

  abstract
    naturality-hom-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      (u : type-cohomology-Ab real-projective-plane A 1)
      (v : type-cohomology-Ab finite-Seifert-type-2-3-4 A 1) →
      coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 B
        ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( B)
          ( 1)
          ( map-hom-cohomology-Ab real-projective-plane A B φ 1 u)
          ( map-hom-cohomology-Ab finite-Seifert-type-2-3-4 A B φ 1 v)) ＝
      map-tuple
        ( map-hom-cohomology-Ab 𝕊¹ A B φ 1)
        ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 1)
            ( u)
            ( v)))
    naturality-hom-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      u v =
      ( ap
        ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 B)
        ( inv
          ( naturality-hom-difference-map-cohomology-Ab
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
            ( A)
            ( B)
            ( φ)
            ( 1)
            ( u)
            ( v)))) ∙
      ( inv
        ( naturality-hom-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( B)
          ( φ)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 1)
            ( u)
            ( v))))
```

### The integer matrix of the difference map in degree one

We fix classes `u₁ : H¹(ℝP² ; ℤ/2)` and `v₁ : H¹(M(2 , 3 , 4) ; ℤ/2)` whose
coordinates are the generator of `H¹(𝕊¹ ; ℤ/2)`.

```agda
module _
  (u₁ : type-cohomology-Ab real-projective-plane (ℤ-Mod-Ab 2) 1)
  ( r₁ :
    map-precomp-cohomology-Ab inl-real-projective-plane (ℤ-Mod-Ab 2) 1 u₁ ＝
    map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))
  (v₁ : type-cohomology-Ab finite-Seifert-type-2-3-4 (ℤ-Mod-Ab 2) 1)
  ( s₁ :
    coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4 (ℤ-Mod-Ab 2) v₁ ＝
    map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2) ∷ empty-tuple)
  where

  coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ :
    type-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1 → ℤ
  coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ x =
    pr1
      ( is-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab 2
        ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
        ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
        ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
        ( x))

  left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    tuple (type-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1) 2
  left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 (ℤ-Mod-Ab 2)
      ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        ( ℤ-Mod-Ab 2)
        ( 1)
        ( u₁)
        ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 (ℤ-Mod-Ab 2) 1)))

  right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    tuple (type-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1) 2
  right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 (ℤ-Mod-Ab 2)
      ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        ( ℤ-Mod-Ab 2)
        ( 1)
        ( zero-Ab (cohomology-Ab real-projective-plane (ℤ-Mod-Ab 2) 1))
        ( v₁))

  first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
      ( head-tuple
        ( left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))

  second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
      ( head-tuple
        ( tail-tuple
          ( left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)))

  first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
      ( head-tuple
        ( right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))

  second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
      ( head-tuple
        ( tail-tuple
          ( right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)))

  abstract
    eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ :
      (t : tuple (type-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1) 2) →
      t ＝
      ( integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
        ( coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ (head-tuple t))
        ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))) ∷
      ( integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
        ( coefficient-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
          ( head-tuple (tail-tuple t)))
        ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))) ∷
      empty-tuple
    eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
      ( x ∷ y ∷ empty-tuple) =
      inv
        ( ap-binary _∷_
          ( pr2
            ( is-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab 2
              ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
              ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( x)))
          ( ap
            ( _∷ empty-tuple)
            ( pr2
              ( is-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab 2
                ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
                ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
                ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
                ( y)))))
```

### The coordinates of the difference map in degree one

```agda
  module _
    {l : Level} (A : Ab l)
    where

    abstract
      compute-left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (u : type-cohomology-Ab real-projective-plane A 1) →
        coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 1)
            ( u)
            ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 1))) ＝
        ( integer-multiple-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( map-precomp-cohomology-Ab inl-real-projective-plane A 1 u)) ∷
        ( integer-multiple-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( map-precomp-cohomology-Ab inl-real-projective-plane A 1 u)) ∷
        empty-tuple
      compute-left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        u =
        ( ap
          ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A)
          ( ap-binary
            ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
              ( A)
              ( 1))
            ( inv
              ( is-injective-map-precomp-cohomology-Ab-inl-real-projective-plane
                ( A)
                ( map-hom-cohomology-Ab real-projective-plane
                  ( ℤ-Mod-Ab 2)
                  ( A)
                  ( φ)
                  ( 1)
                  ( u₁))
                ( u)
                ( ( coherence-square-map-hom-map-precomp-cohomology-Ab
                    ( inl-real-projective-plane)
                    ( ℤ-Mod-Ab 2)
                    ( A)
                    ( φ)
                    ( 1)
                    ( u₁)) ∙
                  ( ap (map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1) r₁) ∙
                  ( α))))
            ( inv
              ( preserves-zero-hom-Ab
                ( cohomology-Ab finite-Seifert-type-2-3-4 (ℤ-Mod-Ab 2) 1)
                ( cohomology-Ab finite-Seifert-type-2-3-4 A 1)
                ( hom-hom-cohomology-Ab finite-Seifert-type-2-3-4
                  ( ℤ-Mod-Ab 2)
                  ( A)
                  ( φ)
                  ( 1)))))) ∙
        ( naturality-hom-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( ℤ-Mod-Ab 2)
          ( A)
          ( φ)
          ( u₁)
          ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 (ℤ-Mod-Ab 2) 1))) ∙
        ( ap
          ( map-tuple (map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1))
          ( eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
            ( left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))) ∙
        ( ap-binary _∷_
          ( β
            ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
          ( ap
            ( _∷ empty-tuple)
            ( β
              ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))))
        where
        x : type-cohomology-Ab 𝕊¹ A 1
        x = map-precomp-cohomology-Ab inl-real-projective-plane A 1 u
        p :
          integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) x ＝
          zero-Ab (cohomology-Ab 𝕊¹ A 1)
        p =
          is-zero-integer-multiple-two-map-precomp-cohomology-Ab-inl-real-projective-plane
            ( A)
            ( u)
        φ : hom-Ab (ℤ-Mod-Ab 2) A
        φ = hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ A x p
        α :
          map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1
            ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2)) ＝
          x
        α = compute-map-hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ A x p
        β :
          (k : ℤ) →
          map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1
            ( integer-multiple-Ab
              ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
              ( k)
              ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))) ＝
          integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k x
        β k =
          ( preserves-integer-multiples-hom-Ab
            ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
            ( cohomology-Ab 𝕊¹ A 1)
            ( hom-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1)
            ( k)
            ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))) ∙
          ( ap (integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k) α)

      compute-right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (v : type-cohomology-Ab finite-Seifert-type-2-3-4 A 1)
        (y : type-cohomology-Ab 𝕊¹ A 1) →
        coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4 A v ＝
        y ∷ empty-tuple →
        coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 1)
            ( zero-Ab (cohomology-Ab real-projective-plane A 1))
            ( v)) ＝
        ( integer-multiple-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( y)) ∷
        ( integer-multiple-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( y)) ∷
        empty-tuple
      compute-right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        v y s =
        ( ap
          ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A)
          ( ap-binary
            ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
              ( A)
              ( 1))
            ( inv
              ( preserves-zero-hom-Ab
                ( cohomology-Ab real-projective-plane (ℤ-Mod-Ab 2) 1)
                ( cohomology-Ab real-projective-plane A 1)
                ( hom-hom-cohomology-Ab real-projective-plane
                  ( ℤ-Mod-Ab 2)
                  ( A)
                  ( φ)
                  ( 1))))
            ( inv
              ( is-injective-coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
                ( A)
                ( ( inv
                    ( naturality-hom-coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
                      ( ℤ-Mod-Ab 2)
                      ( A)
                      ( φ)
                      ( v₁))) ∙
                  ( ap
                    ( map-tuple (map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1))
                    ( s₁)) ∙
                  ( ap (_∷ empty-tuple) α) ∙
                  ( inv s)))))) ∙
        ( naturality-hom-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( ℤ-Mod-Ab 2)
          ( A)
          ( φ)
          ( zero-Ab (cohomology-Ab real-projective-plane (ℤ-Mod-Ab 2) 1))
          ( v₁)) ∙
        ( ap
          ( map-tuple (map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1))
          ( eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Mod-2-Ab-𝕊¹
            ( right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))) ∙
        ( ap-binary _∷_
          ( β
            ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
          ( ap
            ( _∷ empty-tuple)
            ( β
              ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))))
        where
        p :
          integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) y ＝
          zero-Ab (cohomology-Ab 𝕊¹ A 1)
        p =
          ap
            ( head-tuple)
            ( ( ap
                ( ev-tuple-integer-linear-expression
                  ( cohomology-Ab 𝕊¹ A 1)
                  ( relations-kernel-difference-finite-Seifert-type-2-3-4))
                ( inv s)) ∙
              ( is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
                ( A)
                ( v)))
        φ : hom-Ab (ℤ-Mod-Ab 2) A
        φ = hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ A y p
        α :
          map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1
            ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2)) ＝
          y
        α = compute-map-hom-element-first-cohomology-ℤ-Mod-2-Ab-𝕊¹ A y p
        β :
          (k : ℤ) →
          map-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1
            ( integer-multiple-Ab
              ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
              ( k)
              ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))) ＝
          integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k y
        β k =
          ( preserves-integer-multiples-hom-Ab
            ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
            ( cohomology-Ab 𝕊¹ A 1)
            ( hom-hom-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) A φ 1)
            ( k)
            ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))) ∙
          ( ap (integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k) α)

      compute-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (u : type-cohomology-Ab real-projective-plane A 1)
        (v : type-cohomology-Ab finite-Seifert-type-2-3-4 A 1)
        (x y : type-cohomology-Ab 𝕊¹ A 1) →
        map-precomp-cohomology-Ab inl-real-projective-plane A 1 u ＝ x →
        coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4 A v ＝
        y ∷ empty-tuple →
        coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 1)
            ( u)
            ( v)) ＝
        ( first-map-integer-matrix-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( x)
          ( y)) ∷
        ( second-map-integer-matrix-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( x)
          ( y)) ∷
        empty-tuple
      compute-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        u v .(map-precomp-cohomology-Ab inl-real-projective-plane A 1 u) y
        refl s =
        ( ap
          ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A)
          ( eq-add-zero-difference-map-cohomology-Ab
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
            ( A)
            ( 1)
            ( u)
            ( v))) ∙
        ( preserves-add-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 1)
            ( u)
            ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 1)))
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 1)
            ( zero-Ab (cohomology-Ab real-projective-plane A 1))
            ( v))) ∙
        ( ap-binary
          ( binary-map-tuple (add-Ab (cohomology-Ab 𝕊¹ A 1)))
          ( compute-left-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( u))
          ( compute-right-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( v)
            ( y)
            ( s)))
```

### The integer matrix of the difference map in degree one reflects evenness

```agda
  abstract
    reflects-is-even-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      reflects-is-even-matrix-ℤ
        ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
    reflects-is-even-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      s t H K =
      apply-twice-universal-property-trunc-Prop
        ( exists-class-is-zero-integer-multiple-two-cohomology-Ab-real-projective-plane
          ( ℤ-Mod-Ab 2)
          ( x)
          ( is-zero-integer-multiple-two-is-equiv-hom-ℤ-Mod-2-Ab
            ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
            ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            ( x)))
        ( exists-class-is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
          ( ℤ-Mod-Ab 2)
          ( y ∷ empty-tuple)
          ( ap
            ( _∷ empty-tuple)
            ( is-zero-integer-multiple-two-is-equiv-hom-ℤ-Mod-2-Ab
              ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
              ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( y))))
        ( product-Prop
          ( is-even-ℤ s , is-prop-div-ℤ (int-ℕ 2) s (λ ()))
          ( is-even-ℤ t , is-prop-div-ℤ (int-ℕ 2) t (λ ())))
        ( λ (u , r) (v , r') →
          ( div-is-zero-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab
            ( 2)
            ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
            ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            ( s)
            ( ( inv r) ∙
              ( ap
                ( map-precomp-cohomology-Ab
                  ( inl-real-projective-plane)
                  ( ℤ-Mod-Ab 2)
                  ( 1))
                ( pr1 (γ u v r r'))) ∙
              ( preserves-zero-hom-Ab
                ( cohomology-Ab real-projective-plane (ℤ-Mod-Ab 2) 1)
                ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
                ( hom-precomp-cohomology-Ab
                  ( inl-real-projective-plane)
                  ( ℤ-Mod-Ab 2)
                  ( 1)))) ,
            div-is-zero-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab
              ( 2)
              ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
              ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( t)
              ( ap
                ( head-tuple)
                ( ( inv r') ∙
                  ( ap
                    ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
                      ( ℤ-Mod-Ab 2))
                    ( pr2 (γ u v r r'))) ∙
                  ( preserves-zero-coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
                    ( ℤ-Mod-Ab 2))))))
      where
      x : type-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1
      x =
        integer-multiple-Ab (cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1) s
          ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))
      y : type-cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1
      y =
        integer-multiple-Ab (cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1) t
          ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))
      γ :
        (u : type-cohomology-Ab real-projective-plane (ℤ-Mod-Ab 2) 1)
        (v : type-cohomology-Ab finite-Seifert-type-2-3-4 (ℤ-Mod-Ab 2) 1) →
        map-precomp-cohomology-Ab inl-real-projective-plane (ℤ-Mod-Ab 2) 1 u ＝
        x →
        coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
          ( ℤ-Mod-Ab 2)
          ( v) ＝
        y ∷ empty-tuple →
        ( u ＝ zero-Ab (cohomology-Ab real-projective-plane (ℤ-Mod-Ab 2) 1)) ×
        ( v ＝ zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 (ℤ-Mod-Ab 2) 1))
      γ u v r r' =
        is-zero-is-zero-difference-map-cohomology-Ab-is-contr
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( cocone-pushout
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( up-pushout
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( ℤ-Mod-Ab 2)
          ( 1)
          ( is-contr-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( ℤ-Mod-Ab 2))
          ( u)
          ( v)
          ( is-injective-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
            ( ℤ-Mod-Ab 2)
            ( ( compute-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                ( ℤ-Mod-Ab 2)
                ( u)
                ( v)
                ( x)
                ( y)
                ( r)
                ( r')) ∙
              ( ap-binary _∷_
                ( ( compute-first-map-integer-matrix-integer-multiple-Ab
                    ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
                    ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( s)
                    ( t)
                    ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))) ∙
                  ( is-zero-integer-multiple-map-one-div-is-equiv-hom-ℤ-Mod-Ab
                    ( 2)
                    ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
                    ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
                    ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
                    ( _)
                    ( H)))
                ( ap
                  ( _∷ empty-tuple)
                  ( ( compute-second-map-integer-matrix-integer-multiple-Ab
                      ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
                      ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( s)
                      ( t)
                      ( map-first-cohomology-Ab-𝕊¹
                        ( ℤ-Mod-Ab 2)
                        ( one-ℤ-Mod 2))) ∙
                    ( is-zero-integer-multiple-map-one-div-is-equiv-hom-ℤ-Mod-Ab
                      ( 2)
            ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
            ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            _ K)))) ∙
              ( inv
                ( preserves-zero-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
                  ( ℤ-Mod-Ab 2)))))
```

### The difference map in degree one is surjective

```agda
  module _
    {l : Level} (A : Ab l)
    where

    abstract
      exists-eq-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (t : tuple (type-cohomology-Ab 𝕊¹ A 1) 2) →
        ev-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( relations-kernel-difference-finite-Seifert-type-2-2-4)
          ( t) ＝
        constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1)) →
        type-trunc-Prop
          ( Σ ( type-cohomology-Ab real-projective-plane A 1)
              ( λ u →
                Σ ( type-cohomology-Ab finite-Seifert-type-2-3-4 A 1)
                  ( λ v →
                    coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
                      ( A)
                      ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                        ( A)
                        ( 1)
                        ( u)
                        ( v)) ＝
                    t)))
      exists-eq-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        ( m ∷ n ∷ empty-tuple) ρ =
        apply-twice-universal-property-trunc-Prop
          ( exists-class-is-zero-integer-multiple-two-cohomology-Ab-real-projective-plane
            ( A)
            ( first-map-adjugate-integer-matrix-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( m)
              ( n))
            ( is-zero-integer-multiple-two-first-map-adjugate-integer-matrix-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( is-even-pred-determinant-reflects-is-even-matrix-ℤ
                ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( reflects-is-even-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
              ( m)
              ( n)
              ( ap head-tuple ρ)
              ( ap (head-tuple ∘ tail-tuple) ρ)))
          ( exists-class-is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
            ( A)
            ( ( second-map-adjugate-integer-matrix-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( m)
                ( n)) ∷
              ( empty-tuple))
            ( ap
              ( _∷ empty-tuple)
              ( is-zero-integer-multiple-two-second-map-adjugate-integer-matrix-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( is-even-pred-determinant-reflects-is-even-matrix-ℤ
                ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( reflects-is-even-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
                ( m)
                ( n)
                ( ap head-tuple ρ)
                ( ap (head-tuple ∘ tail-tuple) ρ))))
          ( trunc-Prop _)
          ( λ (u , r) (v , r') →
            unit-trunc-Prop
              ( u ,
                v ,
                ( compute-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                  ( A)
                  ( u)
                  ( v)
                  ( _)
                  ( _)
                  ( r)
                  ( r')) ∙
                ( ap-binary _∷_
                  ( compute-first-map-integer-matrix-adjugate-is-zero-integer-multiple-two-Ab
                    ( cohomology-Ab 𝕊¹ A 1)
                    ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( is-even-pred-determinant-reflects-is-even-matrix-ℤ
                ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( reflects-is-even-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
                    ( m)
                    ( n)
                    ( ap head-tuple ρ)
                    ( ap (head-tuple ∘ tail-tuple) ρ))
                  ( ap
                    ( _∷ empty-tuple)
                    ( compute-second-map-integer-matrix-adjugate-is-zero-integer-multiple-two-Ab
                      ( cohomology-Ab 𝕊¹ A 1)
                      ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( is-even-pred-determinant-reflects-is-even-matrix-ℤ
                ( first-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( reflects-is-even-matrix-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
                      ( m)
                      ( n)
                      ( ap head-tuple ρ)
                      ( ap (head-tuple ∘ tail-tuple) ρ))))))

      is-surjective-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4' :
        (w : type-cohomology-Ab finite-Seifert-type-2-2-4 A 1) →
        type-trunc-Prop
          ( Σ ( type-cohomology-Ab real-projective-plane A 1)
              ( λ u →
                Σ ( type-cohomology-Ab finite-Seifert-type-2-3-4 A 1)
                  ( λ v →
                    difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                      ( A)
                      ( 1)
                      ( u)
                      ( v) ＝
                    w)))
      is-surjective-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4'
        w =
        map-trunc-Prop
          ( λ (u , v , r) →
            ( u ,
              v ,
              is-injective-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
                ( A)
                ( r)))
          ( exists-eq-coordinates-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4 A w)
            ( is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-2-4
              ( A)
              ( w)))

module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-surjective-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      (w : type-cohomology-Ab finite-Seifert-type-2-2-4 A 1) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab real-projective-plane A 1)
            ( λ u →
              Σ ( type-cohomology-Ab finite-Seifert-type-2-3-4 A 1)
                ( λ v →
                  difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                    ( A)
                    ( 1)
                    ( u)
                    ( v) ＝
                  w)))
    is-surjective-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      w =
      apply-twice-universal-property-trunc-Prop
        ( exists-class-is-zero-integer-multiple-two-cohomology-Ab-real-projective-plane
          ( ℤ-Mod-Ab 2)
          ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))
          ( is-zero-integer-multiple-two-is-equiv-hom-ℤ-Mod-2-Ab
            ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
            ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
            ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2))))
        ( exists-class-is-zero-relations-coordinates-first-cohomology-Ab-finite-Seifert-type-2-3-4
          ( ℤ-Mod-Ab 2)
          ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2) ∷ empty-tuple)
          ( ap
            ( _∷ empty-tuple)
            ( is-zero-integer-multiple-two-is-equiv-hom-ℤ-Mod-2-Ab
              ( cohomology-Ab 𝕊¹ (ℤ-Mod-Ab 2) 1)
              ( hom-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( is-equiv-map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2))
              ( map-first-cohomology-Ab-𝕊¹ (ℤ-Mod-Ab 2) (one-ℤ-Mod 2)))))
        ( trunc-Prop _)
        ( λ (u₁ , r₁) (v₁ , s₁) →
          is-surjective-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4'
            ( u₁)
            ( r₁)
            ( v₁)
            ( s₁)
            ( A)
            ( w))
```

### The presentation of the second cohomology group of `M(2 , 2 , 4)` is invariant under adding multiples of `2`

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-map-presentation-add-integer-multiple-two-second-cohomology-Ab-finite-Seifert-type-2-2-4 :
      (z z' m n : type-cohomology-Ab 𝕊¹ A 1) →
      map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A
        ( ( add-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) z)
            ( m)) ∷
          ( add-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) z')
            ( n)) ∷
          ( empty-tuple)) ＝
      map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
        ( A)
        ( m ∷ n ∷ empty-tuple)
    compute-map-presentation-add-integer-multiple-two-second-cohomology-Ab-finite-Seifert-type-2-2-4
      z z' m n =
      ( preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
        ( A)
        ( ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) z) ∷
          ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) z') ∷
          ( empty-tuple))
        ( m ∷ n ∷ empty-tuple)) ∙
      ( ap
        ( λ u →
          add-Ab
            ( cohomology-Ab finite-Seifert-type-2-2-4 A 2)
            ( u)
            ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
              ( A)
              ( m ∷ n ∷ empty-tuple)))
        ( is-zero-map-presentation-relations-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( z ∷ z' ∷ empty-tuple))) ∙
      ( left-unit-law-add-Ab
        ( cohomology-Ab finite-Seifert-type-2-2-4 A 2)
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( m ∷ n ∷ empty-tuple)))
```

### The integer matrix of the difference map in degree two

We fix tuples `t₁` and `t₂` of classes in `H¹(𝕊¹ ; ℤ)` presenting the images of
the generators of `H²(ℝP² ; ℤ)` and `H²(M(2 , 3 , 4) ; ℤ)` under the difference
map.

```agda
module _
  (t₁ t₂ : tuple (type-cohomology-Ab 𝕊¹ ℤ-Ab 1) 2)
  ( r₁ :
    map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 ℤ-Ab t₁ ＝
    difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      ( ℤ-Ab)
      ( 2)
      ( connecting-map-cohomology-Ab-real-projective-plane
        ( ℤ-Ab)
        ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ))
      ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab 2)))
  ( r₂ :
    map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 ℤ-Ab t₂ ＝
    difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      ( ℤ-Ab)
      ( 2)
      ( zero-Ab (cohomology-Ab real-projective-plane ℤ-Ab 2))
      ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
        ( ℤ-Ab)
        ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ ∷ empty-tuple)))
  where

  coefficient-first-cohomology-ℤ-Ab-𝕊¹ : type-cohomology-Ab 𝕊¹ ℤ-Ab 1 → ℤ
  coefficient-first-cohomology-ℤ-Ab-𝕊¹ x =
    pr1
      ( is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab
        ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
        ( hom-first-cohomology-Ab-𝕊¹ ℤ-Ab)
        ( is-equiv-map-first-cohomology-Ab-𝕊¹ ℤ-Ab)
        ( x))

  first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Ab-𝕊¹ (head-tuple t₁)

  second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Ab-𝕊¹ (head-tuple (tail-tuple t₁))

  first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Ab-𝕊¹ (head-tuple t₂)

  second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    ℤ
  second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    coefficient-first-cohomology-ℤ-Ab-𝕊¹ (head-tuple (tail-tuple t₂))

  abstract
    eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Ab-𝕊¹ :
      (t : tuple (type-cohomology-Ab 𝕊¹ ℤ-Ab 1) 2) →
      t ＝
      ( integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
        ( coefficient-first-cohomology-ℤ-Ab-𝕊¹ (head-tuple t))
        ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∷
      ( integer-multiple-Ab
        ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
        ( coefficient-first-cohomology-ℤ-Ab-𝕊¹ (head-tuple (tail-tuple t)))
        ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∷
      empty-tuple
    eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Ab-𝕊¹
      ( x ∷ y ∷ empty-tuple) =
      inv
        ( ap-binary _∷_
          ( pr2
            ( is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab
              ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
              ( hom-first-cohomology-Ab-𝕊¹ ℤ-Ab)
              ( is-equiv-map-first-cohomology-Ab-𝕊¹ ℤ-Ab)
              ( x)))
          ( ap
            ( _∷ empty-tuple)
            ( pr2
              ( is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab
                ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
                ( hom-first-cohomology-Ab-𝕊¹ ℤ-Ab)
                ( is-equiv-map-first-cohomology-Ab-𝕊¹ ℤ-Ab)
                ( y)))))
```

### The difference map in degree two in terms of presentations

```agda
  module _
    {l : Level} (A : Ab l)
    where

    abstract
      compute-map-hom-element-integer-multiple-first-cohomology-ℤ-Ab-𝕊¹ :
        (x : type-cohomology-Ab 𝕊¹ A 1) (k : ℤ) →
        map-hom-cohomology-Ab 𝕊¹ ℤ-Ab A
          ( hom-element-first-cohomology-ℤ-Ab-𝕊¹ A x)
          ( 1)
          ( integer-multiple-Ab
            ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
            ( k)
            ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ＝
        integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k x
      compute-map-hom-element-integer-multiple-first-cohomology-ℤ-Ab-𝕊¹ x k =
        ( preserves-integer-multiples-hom-Ab
          ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
          ( cohomology-Ab 𝕊¹ A 1)
          ( hom-hom-cohomology-Ab 𝕊¹ ℤ-Ab A
            ( hom-element-first-cohomology-ℤ-Ab-𝕊¹ A x)
            ( 1))
          ( k)
          ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∙
        ( ap
          ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k)
          ( compute-map-hom-element-first-cohomology-ℤ-Ab-𝕊¹ A x))

      compute-left-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (x : type-cohomology-Ab 𝕊¹ A 1) →
        difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( 2)
          ( connecting-map-cohomology-Ab-real-projective-plane A x)
          ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2)) ＝
        map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A
          ( ( integer-multiple-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( x)) ∷
            ( integer-multiple-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( x)) ∷
            ( empty-tuple))
      compute-left-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        x =
        ( ap-binary
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 2))
          ( inv
            ( ( naturality-hom-connecting-map-cohomology-Ab-real-projective-plane
                ( ℤ-Ab)
                ( A)
                ( φ)
                ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∙
              ( ap
                ( connecting-map-cohomology-Ab-real-projective-plane A)
                ( compute-map-hom-element-first-cohomology-ℤ-Ab-𝕊¹ A x))))
          ( inv
            ( preserves-zero-hom-Ab
              ( cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab 2)
              ( cohomology-Ab finite-Seifert-type-2-3-4 A 2)
              ( hom-hom-cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab A φ 2)))) ∙
        ( inv
          ( naturality-hom-difference-map-cohomology-Ab
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
            ( ℤ-Ab)
            ( A)
            ( φ)
            ( 2)
            ( connecting-map-cohomology-Ab-real-projective-plane
              ( ℤ-Ab)
              ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ))
            ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab 2)))) ∙
        ( ap
          ( map-hom-cohomology-Ab finite-Seifert-type-2-2-4 ℤ-Ab A φ 2)
          ( inv r₁)) ∙
        ( naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( ℤ-Ab)
          ( A)
          ( φ)
          ( t₁)) ∙
        ( ap
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A)
          ( ( ap
              ( map-tuple (map-hom-cohomology-Ab 𝕊¹ ℤ-Ab A φ 1))
              ( eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Ab-𝕊¹
                ( t₁))) ∙
            ( ap-binary _∷_
              ( compute-map-hom-element-integer-multiple-first-cohomology-ℤ-Ab-𝕊¹
                ( x)
                ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
              ( ap
                ( _∷ empty-tuple)
                ( compute-map-hom-element-integer-multiple-first-cohomology-ℤ-Ab-𝕊¹
                  ( x)
                  ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4))))))
        where
        φ : hom-Ab ℤ-Ab A
        φ = hom-element-first-cohomology-ℤ-Ab-𝕊¹ A x

      compute-right-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (y : type-cohomology-Ab 𝕊¹ A 1) →
        difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( 2)
          ( zero-Ab (cohomology-Ab real-projective-plane A 2))
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
            ( A)
            ( y ∷ empty-tuple)) ＝
        map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A
          ( ( integer-multiple-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( y)) ∷
            ( integer-multiple-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( y)) ∷
            ( empty-tuple))
      compute-right-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        y =
        ( ap-binary
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( A)
            ( 2))
          ( inv
            ( preserves-zero-hom-Ab
              ( cohomology-Ab real-projective-plane ℤ-Ab 2)
              ( cohomology-Ab real-projective-plane A 2)
              ( hom-hom-cohomology-Ab real-projective-plane ℤ-Ab A φ 2)))
          ( inv
            ( ( naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
                ( ℤ-Ab)
                ( A)
                ( φ)
                ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ ∷ empty-tuple)) ∙
              ( ap
                ( λ z →
                  map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
                    ( A)
                    ( z ∷ empty-tuple))
                ( compute-map-hom-element-first-cohomology-ℤ-Ab-𝕊¹ A y))))) ∙
        ( inv
          ( naturality-hom-difference-map-cohomology-Ab
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
            ( ℤ-Ab)
            ( A)
            ( φ)
            ( 2)
            ( zero-Ab (cohomology-Ab real-projective-plane ℤ-Ab 2))
            ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
              ( ℤ-Ab)
              ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ ∷ empty-tuple)))) ∙
        ( ap
          ( map-hom-cohomology-Ab finite-Seifert-type-2-2-4 ℤ-Ab A φ 2)
          ( inv r₂)) ∙
        ( naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( ℤ-Ab)
          ( A)
          ( φ)
          ( t₂)) ∙
        ( ap
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A)
          ( ( ap
              ( map-tuple (map-hom-cohomology-Ab 𝕊¹ ℤ-Ab A φ 1))
              ( eq-integer-multiple-coefficient-tuple-first-cohomology-ℤ-Ab-𝕊¹
                ( t₂))) ∙
            ( ap-binary _∷_
              ( compute-map-hom-element-integer-multiple-first-cohomology-ℤ-Ab-𝕊¹
                ( y)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
              ( ap
                ( _∷ empty-tuple)
                ( compute-map-hom-element-integer-multiple-first-cohomology-ℤ-Ab-𝕊¹
                  ( y)
                  ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4))))))
        where
        φ : hom-Ab ℤ-Ab A
        φ = hom-element-first-cohomology-ℤ-Ab-𝕊¹ A y

      compute-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (x y : type-cohomology-Ab 𝕊¹ A 1) →
        difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( 2)
          ( connecting-map-cohomology-Ab-real-projective-plane A x)
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
            ( A)
            ( y ∷ empty-tuple)) ＝
        map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A
          ( ( first-map-integer-matrix-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( x)
              ( y)) ∷
            ( second-map-integer-matrix-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( x)
              ( y)) ∷
            ( empty-tuple))
      compute-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        x y =
        ( eq-add-zero-difference-map-cohomology-Ab
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( 2)
          ( connecting-map-cohomology-Ab-real-projective-plane A x)
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
            ( A)
            ( y ∷ empty-tuple))) ∙
        ( ap-binary
          ( add-Ab (cohomology-Ab finite-Seifert-type-2-2-4 A 2))
          ( compute-left-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( x))
          ( compute-right-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( y))) ∙
        ( inv
          ( preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
            ( A)
            ( ( integer-multiple-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( x)) ∷
              ( integer-multiple-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( x)) ∷
              ( empty-tuple))
            ( ( integer-multiple-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( y)) ∷
              ( integer-multiple-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( y)) ∷
              ( empty-tuple))))
```

### The integer matrix of the difference map in degree two reflects evenness

```agda
  abstract
    reflects-is-even-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      reflects-is-even-matrix-ℤ
        ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
    reflects-is-even-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      s t H K =
      apply-twice-universal-property-trunc-Prop
        ( exists-integer-multiple-two-is-zero-connecting-map-cohomology-Ab-real-projective-plane
          ( ℤ-Ab)
          ( x)
          ( pr1 γ))
        ( exists-relation-is-zero-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
          ( ℤ-Ab)
          ( y ∷ empty-tuple)
          ( pr2 γ))
        ( product-Prop
          ( is-even-ℤ s , is-prop-div-ℤ (int-ℕ 2) s (λ ()))
          ( is-even-ℤ t , is-prop-div-ℤ (int-ℕ 2) t (λ ())))
        ( δ)
      where
      x : type-cohomology-Ab 𝕊¹ ℤ-Ab 1
      x =
        integer-multiple-Ab
          ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
          ( s)
          ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)
      y : type-cohomology-Ab 𝕊¹ ℤ-Ab 1
      y =
        integer-multiple-Ab
          ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
          ( t)
          ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)
      γ :
        ( connecting-map-cohomology-Ab-real-projective-plane ℤ-Ab x ＝
          zero-Ab (cohomology-Ab real-projective-plane ℤ-Ab 2)) ×
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
          ( ℤ-Ab)
          ( y ∷ empty-tuple) ＝
          zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab 2))
      γ =
        is-zero-is-zero-difference-map-cohomology-Ab-is-contr
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( cocone-pushout
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( up-pushout
            ( map-circle-bundle-real-projective-plane)
            ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( ℤ-Ab)
          ( 2)
          ( is-contr-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4-ℤ)
          ( connecting-map-cohomology-Ab-real-projective-plane ℤ-Ab x)
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
            ( ℤ-Ab)
            ( y ∷ empty-tuple))
          ( ( compute-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
              ( ℤ-Ab)
              ( x)
              ( y)) ∙
            ( ap
              ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
                ( ℤ-Ab))
              ( ap-binary _∷_
                ( ( compute-first-map-integer-matrix-integer-multiple-Ab
                    ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
                    ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                    ( s)
                    ( t)
                    ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∙
                  ( eq-integer-multiple-two-is-even-Ab
                    ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
                    ( ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 *ℤ
                        s) +ℤ
                      ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 *ℤ
                        t))
                    ( H)
                    ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)))
                ( ap
                  ( _∷ empty-tuple)
                  ( ( compute-second-map-integer-matrix-integer-multiple-Ab
                      ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
                      ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( s)
                      ( t)
                      ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∙
                    ( eq-integer-multiple-two-is-even-Ab
                      ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
                      ( ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 *ℤ
                          s) +ℤ
                        ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 *ℤ
                          t))
                      ( K)
                      ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)))))) ∙
            ( is-zero-map-presentation-relations-second-cohomology-Ab-finite-Seifert-type-2-2-4
              ( ℤ-Ab)
              ( ( integer-multiple-Ab (cohomology-Ab 𝕊¹ ℤ-Ab 1) (pr1 H)
                  ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∷
                ( integer-multiple-Ab (cohomology-Ab 𝕊¹ ℤ-Ab 1) (pr1 K)
                  ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ)) ∷
                ( empty-tuple))))
      δ :
        Σ ( type-cohomology-Ab 𝕊¹ ℤ-Ab 1)
          ( λ θ →
            integer-multiple-Ab (cohomology-Ab 𝕊¹ ℤ-Ab 1) (int-ℕ 2) θ ＝ x) →
        Σ ( tuple (type-cohomology-Ab 𝕊¹ ℤ-Ab 1) 1)
          ( λ w →
            ev-tuple-integer-linear-expression
              ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
              ( relations-cokernel-difference-finite-Seifert-type-2-3-4)
              ( w) ＝
            y ∷ empty-tuple) →
        is-even-ℤ s × is-even-ℤ t
      δ (θ , ρ) (θ' ∷ empty-tuple , ρ') =
        ( is-even-eq-integer-multiple-two-map-one-is-equiv-hom-ℤ-Ab
          ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
          ( hom-first-cohomology-Ab-𝕊¹ ℤ-Ab)
          ( is-equiv-map-first-cohomology-Ab-𝕊¹ ℤ-Ab)
          ( s)
          ( θ)
          ( ρ) ,
          is-even-eq-integer-multiple-two-map-one-is-equiv-hom-ℤ-Ab
            ( cohomology-Ab 𝕊¹ ℤ-Ab 1)
            ( hom-first-cohomology-Ab-𝕊¹ ℤ-Ab)
            ( is-equiv-map-first-cohomology-Ab-𝕊¹ ℤ-Ab)
            ( t)
            ( θ')
            ( ap head-tuple ρ'))

    is-even-pred-determinant-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-even-ℤ
        ( pred-ℤ
          ( ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 *ℤ
              second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4) -ℤ
            ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 *ℤ
              second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)))
    is-even-pred-determinant-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-even-pred-determinant-reflects-is-even-matrix-ℤ
        ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( reflects-is-even-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
```

### The difference map in degree two is surjective and has trivial kernel

```agda
  module _
    {l : Level} (A : Ab l)
    where

    abstract
      is-zero-is-zero-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4' :
        (e : type-cohomology-Ab real-projective-plane A 2)
        (e' : type-cohomology-Ab finite-Seifert-type-2-3-4 A 2) →
        difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( 2)
          ( e)
          ( e') ＝
        zero-Ab (cohomology-Ab finite-Seifert-type-2-2-4 A 2) →
        ( e ＝ zero-Ab (cohomology-Ab real-projective-plane A 2)) ×
        ( e' ＝ zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2))
      is-zero-is-zero-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4'
        e e' ρ =
        apply-twice-universal-property-trunc-Prop
          ( is-surjective-connecting-map-cohomology-Ab-real-projective-plane
            ( A)
            ( e))
          ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
            ( A)
            ( e'))
          ( product-Prop
            ( Id-Prop
              ( set-cohomology-Ab real-projective-plane A 2)
              ( e)
              ( zero-Ab (cohomology-Ab real-projective-plane A 2)))
            ( Id-Prop
              ( set-cohomology-Ab finite-Seifert-type-2-3-4 A 2)
              ( e')
              ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2))))
          ( λ where
            ( x , r) (y ∷ empty-tuple , r') →
              apply-universal-property-trunc-Prop
                ( exists-relation-is-zero-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
                  ( A)
                  ( ( first-map-integer-matrix-Ab
                      ( cohomology-Ab 𝕊¹ A 1)
                      ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( x)
                      ( y)) ∷
                    ( second-map-integer-matrix-Ab
                      ( cohomology-Ab 𝕊¹ A 1)
                      ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                      ( x)
                      ( y)) ∷
                    ( empty-tuple))
                  ( ( inv
                      ( compute-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                        ( A)
                        ( x)
                        ( y))) ∙
                    ( ap-binary
                      ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                        ( A)
                        ( 2))
                      ( r)
                      ( r')) ∙
                    ( ρ)))
                ( product-Prop
                  ( Id-Prop
                    ( set-cohomology-Ab real-projective-plane A 2)
                    ( e)
                    ( zero-Ab (cohomology-Ab real-projective-plane A 2)))
                  ( Id-Prop
                    ( set-cohomology-Ab finite-Seifert-type-2-3-4 A 2)
                    ( e')
                    ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2))))
                ( λ where
                  ( w ∷ w' ∷ empty-tuple , σ) →
                    ε x y r r'
                      ( is-integer-multiple-two-is-integer-multiple-two-map-integer-matrix-Ab
                        ( cohomology-Ab 𝕊¹ A 1)
                        ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                        ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                        ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                        ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                        ( is-even-pred-determinant-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                        ( x)
                        ( y)
                        ( w)
                        ( w')
                        ( inv (ap head-tuple σ))
                        ( inv (ap (head-tuple ∘ tail-tuple) σ)))))
        where
        ε :
          (x y : type-cohomology-Ab 𝕊¹ A 1) →
          connecting-map-cohomology-Ab-real-projective-plane A x ＝ e →
          map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
            ( A)
            ( y ∷ empty-tuple) ＝
          e' →
          Σ ( type-cohomology-Ab 𝕊¹ A 1)
            ( λ z →
              integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) z ＝ x) ×
          Σ ( type-cohomology-Ab 𝕊¹ A 1)
            ( λ z →
              integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (int-ℕ 2) z ＝ y) →
          ( e ＝ zero-Ab (cohomology-Ab real-projective-plane A 2)) ×
          ( e' ＝ zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2))
        ε x y r r' ((z , ζ) , (z' , ζ')) =
          ( ( inv r) ∙
            ( ap
              ( connecting-map-cohomology-Ab-real-projective-plane A)
              ( inv ζ)) ∙
            ( is-zero-connecting-map-integer-multiple-two-cohomology-Ab-real-projective-plane
              ( A)
              ( z)) ,
            ( inv r') ∙
            ( ap
              ( λ u →
                map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
                  ( A)
                  ( u ∷ empty-tuple))
              ( inv ζ')) ∙
            ( is-zero-map-presentation-relations-second-cohomology-Ab-finite-Seifert-type-2-3-4
              ( A)
              ( z' ∷ empty-tuple)))

      compute-difference-map-adjugate-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
        (m n : type-cohomology-Ab 𝕊¹ A 1) →
        difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( 2)
          ( connecting-map-cohomology-Ab-real-projective-plane A
            ( first-map-adjugate-integer-matrix-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( m)
              ( n)))
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4 A
            ( ( second-map-adjugate-integer-matrix-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( m)
                ( n)) ∷
              ( empty-tuple))) ＝
        map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( m ∷ n ∷ empty-tuple)
      compute-difference-map-adjugate-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        m n =
        ( compute-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( first-map-adjugate-integer-matrix-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( m)
            ( n))
          ( second-map-adjugate-integer-matrix-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
            ( m)
            ( n))) ∙
        ( ap
          ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A)
          ( ap-binary _∷_
            ( compute-first-map-integer-matrix-adjugate-is-even-pred-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( is-even-pred-determinant-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
              ( m)
              ( n))
            ( ap
              ( _∷ empty-tuple)
              ( compute-second-map-integer-matrix-adjugate-is-even-pred-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( is-even-pred-determinant-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( m)
                ( n))))) ∙
        ( compute-map-presentation-add-integer-multiple-two-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( A)
          ( integer-multiple-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( pr1
              ( is-even-pred-determinant-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
            ( m))
          ( integer-multiple-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( pr1
              ( is-even-pred-determinant-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
            ( n))
          ( m)
          ( n))

      is-surjective-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4' :
        (w : type-cohomology-Ab finite-Seifert-type-2-2-4 A 2) →
        type-trunc-Prop
          ( Σ ( type-cohomology-Ab real-projective-plane A 2)
              ( λ e →
                Σ ( type-cohomology-Ab finite-Seifert-type-2-3-4 A 2)
                  ( λ e' →
                    difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                      ( A)
                      ( 2)
                      ( e)
                      ( e') ＝
                    w)))
      is-surjective-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4'
        w =
        map-trunc-Prop
          ( ε)
          ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
            ( A)
            ( w))
        where
        ε :
          fiber
            ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4 A)
            ( w) →
          Σ ( type-cohomology-Ab real-projective-plane A 2)
            ( λ e →
              Σ ( type-cohomology-Ab finite-Seifert-type-2-3-4 A 2)
                ( λ e' →
                  difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                    ( A)
                    ( 2)
                    ( e)
                    ( e') ＝
                  w))
        ε (m ∷ n ∷ empty-tuple , r) =
          ( connecting-map-cohomology-Ab-real-projective-plane A
              ( first-map-adjugate-integer-matrix-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                ( m)
                ( n)) ,
            map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4 A
              ( ( second-map-adjugate-integer-matrix-Ab
                  ( cohomology-Ab 𝕊¹ A 1)
                  ( first-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                  ( first-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                  ( second-left-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                  ( second-right-entry-matrix-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
                  ( m)
                  ( n)) ∷
                ( empty-tuple)) ,
            ( compute-difference-map-adjugate-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
              ( m)
              ( n)) ∙
            ( r))

module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-zero-is-zero-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      (e : type-cohomology-Ab real-projective-plane A 2)
      (e' : type-cohomology-Ab finite-Seifert-type-2-3-4 A 2) →
      difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        ( A)
        ( 2)
        ( e)
        ( e') ＝
      zero-Ab (cohomology-Ab finite-Seifert-type-2-2-4 A 2) →
      ( e ＝ zero-Ab (cohomology-Ab real-projective-plane A 2)) ×
      ( e' ＝ zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2))
    is-zero-is-zero-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      e e' ρ =
      apply-twice-universal-property-trunc-Prop
        ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( ℤ-Ab)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( ℤ-Ab)
            ( 2)
            ( connecting-map-cohomology-Ab-real-projective-plane
              ( ℤ-Ab)
              ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ))
            ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab 2))))
        ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( ℤ-Ab)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( ℤ-Ab)
            ( 2)
            ( zero-Ab (cohomology-Ab real-projective-plane ℤ-Ab 2))
            ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
              ( ℤ-Ab)
              ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ ∷ empty-tuple))))
        ( product-Prop
          ( Id-Prop
            ( set-cohomology-Ab real-projective-plane A 2)
            ( e)
            ( zero-Ab (cohomology-Ab real-projective-plane A 2)))
          ( Id-Prop
            ( set-cohomology-Ab finite-Seifert-type-2-3-4 A 2)
            ( e')
            ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 2))))
        ( λ (t₁ , r₁) (t₂ , r₂) →
          is-zero-is-zero-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4'
            ( t₁)
            ( t₂)
            ( r₁)
            ( r₂)
            ( A)
            ( e)
            ( e')
            ( ρ))

    is-surjective-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      (w : type-cohomology-Ab finite-Seifert-type-2-2-4 A 2) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab real-projective-plane A 2)
            ( λ e →
              Σ ( type-cohomology-Ab finite-Seifert-type-2-3-4 A 2)
                ( λ e' →
                  difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                    ( A)
                    ( 2)
                    ( e)
                    ( e') ＝
                  w)))
    is-surjective-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      w =
      apply-twice-universal-property-trunc-Prop
        ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( ℤ-Ab)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( ℤ-Ab)
            ( 2)
            ( connecting-map-cohomology-Ab-real-projective-plane
              ( ℤ-Ab)
              ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ))
            ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 ℤ-Ab 2))))
        ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type-2-2-4
          ( ℤ-Ab)
          ( difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
            ( ℤ-Ab)
            ( 2)
            ( zero-Ab (cohomology-Ab real-projective-plane ℤ-Ab 2))
            ( map-presentation-second-cohomology-Ab-finite-Seifert-type-2-3-4
              ( ℤ-Ab)
              ( map-first-cohomology-Ab-𝕊¹ ℤ-Ab one-ℤ ∷ empty-tuple))))
        ( trunc-Prop _)
        ( λ (t₁ , r₁) (t₂ , r₂) →
          is-surjective-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4'
            ( t₁)
            ( t₂)
            ( r₁)
            ( r₂)
            ( A)
            ( w))
```

### The difference map in degree three is surjective and has trivial kernel

```agda
module _
  {l : Level} (A : Ab l) (H : is-equiv (multiple-Ab A 3))
  where

  abstract
    is-zero-is-zero-map-precomp-map-three-sheeted-cover-third-cohomology-Ab-finite-Seifert-type-2-3-4 :
      (e : type-cohomology-Ab finite-Seifert-type-2-3-4 A 3) →
      map-precomp-cohomology-Ab
        ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( A)
        ( 3)
        ( e) ＝
      zero-Ab (cohomology-Ab finite-Seifert-type-2-2-4 A 3) →
      e ＝ zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 3)
    is-zero-is-zero-map-precomp-map-three-sheeted-cover-third-cohomology-Ab-finite-Seifert-type-2-3-4
      e r =
      is-zero-is-zero-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( is-equiv-multiple-first-cohomology-Ab-𝕊¹ A 3 H)
        ( e)
        ( is-injective-is-equiv
          ( is-equiv-map-precomp-cohomology-Ab-is-equiv
            ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
            ( A)
            ( 3)
            ( is-equiv-map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( ( inv
              ( preserves-comp-map-precomp-cohomology-Ab
                ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
                ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( A)
                ( 3)
                ( e))) ∙
            ( r) ∙
            ( inv
              ( preserves-zero-hom-Ab
                ( cohomology-Ab
                  ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                  ( A)
                  ( 3))
                ( cohomology-Ab finite-Seifert-type-2-2-4 A 3)
                ( hom-precomp-cohomology-Ab
                  ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                  ( A)
                  ( 3))))))

    is-surjective-map-precomp-map-three-sheeted-cover-third-cohomology-Ab-finite-Seifert-type-2-3-4 :
      is-surjective
        ( map-precomp-cohomology-Ab
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( 3))
    is-surjective-map-precomp-map-three-sheeted-cover-third-cohomology-Ab-finite-Seifert-type-2-3-4
      w =
      map-trunc-Prop
        ( λ (v , r) →
          ( v ,
            ( preserves-comp-map-precomp-cohomology-Ab
              ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
              ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 3)
              ( v)) ∙
            ( ap
              ( map-precomp-cohomology-Ab
                ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( A)
                ( 3))
              ( r)) ∙
            ( is-section-map-inv-is-equiv
              ( is-equiv-map-precomp-cohomology-Ab-is-equiv
                ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( A)
                ( 3)
                ( is-equiv-map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
              ( w))))
        ( is-surjective-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( A)
          ( is-equiv-multiple-first-cohomology-Ab-𝕊¹ A 3 H)
          ( map-inv-is-equiv
            ( is-equiv-map-precomp-cohomology-Ab-is-equiv
              ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 3)
              ( is-equiv-map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
            ( w)))

    is-zero-is-zero-difference-map-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      (e : type-cohomology-Ab real-projective-plane A 3)
      (e' : type-cohomology-Ab finite-Seifert-type-2-3-4 A 3) →
      difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        ( A)
        ( 3)
        ( e)
        ( e') ＝
      zero-Ab (cohomology-Ab finite-Seifert-type-2-2-4 A 3) →
      ( e ＝ zero-Ab (cohomology-Ab real-projective-plane A 3)) ×
      ( e' ＝ zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 3))
    is-zero-is-zero-difference-map-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      e e' ρ =
      ( eq-is-contr
        ( is-contr-cohomology-Ab-succ-succ-succ-real-projective-plane A 0) ,
        is-zero-is-zero-map-precomp-map-three-sheeted-cover-third-cohomology-Ab-finite-Seifert-type-2-3-4
          ( e')
          ( ( inv
              ( left-zero-law-difference-map-cohomology-Ab
                ( map-circle-bundle-real-projective-plane)
                ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( A)
                ( 3)
                ( e'))) ∙
            ( ap
              ( λ t →
                difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                  ( A)
                  ( 3)
                  ( t)
                  ( e'))
              ( eq-is-contr
                ( is-contr-cohomology-Ab-succ-succ-succ-real-projective-plane
                  ( A)
                  ( 0)))) ∙
            ( ρ)))

    is-surjective-difference-map-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      (w : type-cohomology-Ab finite-Seifert-type-2-2-4 A 3) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab real-projective-plane A 3)
            ( λ e →
              Σ ( type-cohomology-Ab finite-Seifert-type-2-3-4 A 3)
                ( λ e' →
                  difference-map-cohomology-Ab-pushout-real-projective-plane-finite-Seifert-type-2-3-4
                    ( A)
                    ( 3)
                    ( e)
                    ( e') ＝
                  w)))
    is-surjective-difference-map-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4
      w =
      map-trunc-Prop
        ( λ (v , r) →
          ( zero-Ab (cohomology-Ab real-projective-plane A 3) ,
            v ,
            ( left-zero-law-difference-map-cohomology-Ab
              ( map-circle-bundle-real-projective-plane)
              ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 3)
              ( v)) ∙
            ( r)))
        ( is-surjective-map-precomp-map-three-sheeted-cover-third-cohomology-Ab-finite-Seifert-type-2-3-4
          ( w))
```

### The cohomology groups of the pushout in degrees two, three and four are trivial

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-contr-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 2))
    is-contr-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-contr-cohomology-Ab-succ-is-surjective-is-injective-difference-map
        ( map-circle-bundle-real-projective-plane)
        ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( cocone-pushout
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
        ( up-pushout
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
        ( A)
        ( 1)
        ( is-surjective-difference-map-cohomology-Ab-one-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A))
        ( is-zero-is-zero-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A))

module _
  {l : Level} (A : Ab l) (H : is-equiv (multiple-Ab A 3))
  where

  abstract
    is-contr-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 3))
    is-contr-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-contr-cohomology-Ab-succ-is-surjective-is-injective-difference-map
        ( map-circle-bundle-real-projective-plane)
        ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( cocone-pushout
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
        ( up-pushout
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
        ( A)
        ( 2)
        ( is-surjective-difference-map-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A))
        ( is-zero-is-zero-difference-map-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( H))

    is-contr-cohomology-Ab-four-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 4))
    is-contr-cohomology-Ab-four-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-contr-cohomology-Ab-succ-is-surjective-is-injective-difference-map
        ( map-circle-bundle-real-projective-plane)
        ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( cocone-pushout
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
        ( up-pushout
          ( map-circle-bundle-real-projective-plane)
          ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
        ( A)
        ( 3)
        ( is-surjective-difference-map-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( H))
        ( λ e e' _ →
          ( eq-is-contr
            ( is-contr-cohomology-Ab-succ-succ-succ-real-projective-plane
              ( A)
              ( 1)) ,
            eq-is-contr
              ( is-contr-cohomology-Ab-succ-succ-succ-succ-finite-Seifert-type
                ( int-ℕ 2)
                ( int-ℕ 3)
                ( int-ℕ 4)
                ( A)
                ( 0))))
```

### The cohomology groups of the total space `E₃` in degrees two, three and four are trivial

The pushout is
[equivalent](synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4.md)
to the total space `E₃` of the family of fibers over the pushout of the
truncations.

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-contr-cohomology-Ab-two-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 2))
    is-contr-cohomology-Ab-two-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-contr-is-equiv
        ( type-cohomology-Ab
          ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 2))
        ( map-precomp-cohomology-Ab
          ( map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( A)
          ( 2))
        ( is-equiv-map-precomp-cohomology-Ab-is-equiv
          ( map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( A)
          ( 2)
          ( is-equiv-map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)))
        ( is-contr-cohomology-Ab-two-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A))

module _
  {l : Level} (A : Ab l) (H : is-equiv (multiple-Ab A 3))
  where

  abstract
    is-contr-cohomology-Ab-three-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 3))
    is-contr-cohomology-Ab-three-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-contr-is-equiv
        ( type-cohomology-Ab
          ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 3))
        ( map-precomp-cohomology-Ab
          ( map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( A)
          ( 3))
        ( is-equiv-map-precomp-cohomology-Ab-is-equiv
          ( map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( A)
          ( 3)
          ( is-equiv-map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)))
        ( is-contr-cohomology-Ab-three-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( H))

    is-contr-cohomology-Ab-four-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 4))
    is-contr-cohomology-Ab-four-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
      is-contr-is-equiv
        ( type-cohomology-Ab
          ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
          ( A)
          ( 4))
        ( map-precomp-cohomology-Ab
          ( map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( A)
          ( 4))
        ( is-equiv-map-precomp-cohomology-Ab-is-equiv
          ( map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
          ( A)
          ( 4)
          ( is-equiv-map-equiv
            ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)))
        ( is-contr-cohomology-Ab-four-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( A)
          ( H))
```
