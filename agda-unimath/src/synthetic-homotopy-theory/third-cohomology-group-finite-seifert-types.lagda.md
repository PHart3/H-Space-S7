# The third cohomology group of finite Seifert types

```agda
module synthetic-homotopy-theory.third-cohomology-group-finite-seifert-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositional-truncations
open import foundation.surjective-maps
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-linear-expressions-abelian-groups

open import lists.tuples

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cohomology-circle
open import synthetic-homotopy-theory.cohomology-coproduct-types
open import synthetic-homotopy-theory.cohomology-finite-seifert-types
open import synthetic-homotopy-theory.cohomology-pants-graph
open import synthetic-homotopy-theory.cohomology-products-with-circle
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.pushouts
```

</details>

## Idea

Let `M` be a
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md) and let
`A` be an [abelian group](group-theory.abelian-groups.md). The second
[cohomology group](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
of each of the three tori `𝕊¹ × 𝕊¹` of the defining span of `M` is `H¹(𝕊¹ ; A)`,
and the connecting map of the Mayer–Vietoris sequence induces a surjective
additive map

```text
  π : H¹(𝕊¹ ; A) × H¹(𝕊¹ ; A) × H¹(𝕊¹ ; A) → H³(M ; A)
```

such that `π (a , b , c) ＝ 0` whenever `a + b + c ＝ 0`. Consequently
`θ ↦ π (0 , 0 , θ)` is a surjective homomorphism `H¹(𝕊¹ ; A) → H³(M ; A)`, which
sends `a + b + c` to `π (a , b , c)`.

## Definitions

### The classes in the second cohomology group of a coproduct of three tori

```agda
module _
  {l : Level} (A : Ab l)
  where

  map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus :
    (a b c : type-cohomology-Ab 𝕊¹ A 1) →
    type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2
  map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus a b c =
    map-inv-cohomology-Ab-coproduct-three (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) A 2
      ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a)
      ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 b)
      ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 c)

  coordinate-second-cohomology-Ab-coproduct-three-torus :
    (j : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) →
    type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2 →
    type-cohomology-Ab 𝕊¹ A 1
  coordinate-second-cohomology-Ab-coproduct-three-torus j w =
    pr2
      ( map-inv-equiv
        ( equiv-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
        ( map-precomp-cohomology-Ab j A 2 w))
```

### The presentation of the third cohomology group of a finite Seifert type

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  opaque
    map-presentation-third-cohomology-Ab-finite-Seifert-type :
      (a b c : type-cohomology-Ab 𝕊¹ A 1) →
      type-cohomology-Ab (finite-Seifert-type p q r) A 3
    map-presentation-third-cohomology-Ab-finite-Seifert-type a b c =
      connecting-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 2)
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a b c)

    compute-map-presentation-third-cohomology-Ab-finite-Seifert-type :
      (a b c : type-cohomology-Ab 𝕊¹ A 1) →
      map-presentation-third-cohomology-Ab-finite-Seifert-type a b c ＝
      connecting-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 2)
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a b c)
    compute-map-presentation-third-cohomology-Ab-finite-Seifert-type a b c =
      refl
```

## Properties

### The second cohomology group of a coproduct of three tori

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-inl-inl-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus :
      (a b c : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab (inl ∘ inl) A 2
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a b c) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a
    compute-inl-inl-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
      a b c =
      compute-inl-inl-map-inv-cohomology-Ab-coproduct-three
        ( 𝕊¹ × 𝕊¹)
        ( 𝕊¹ × 𝕊¹)
        ( 𝕊¹ × 𝕊¹)
        ( A)
        ( 2)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 b)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 c)

    compute-inl-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus :
      (a b c : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab (inl ∘ inr) A 2
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a b c) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 b
    compute-inl-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
      a b c =
      compute-inl-inr-map-inv-cohomology-Ab-coproduct-three
        ( 𝕊¹ × 𝕊¹)
        ( 𝕊¹ × 𝕊¹)
        ( 𝕊¹ × 𝕊¹)
        ( A)
        ( 2)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 b)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 c)

    compute-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus :
      (a b c : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab inr A 2
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a b c) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 c
    compute-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
      a b c =
      compute-inr-map-inv-cohomology-Ab-coproduct-three
        ( 𝕊¹ × 𝕊¹)
        ( 𝕊¹ × 𝕊¹)
        ( 𝕊¹ × 𝕊¹)
        ( A)
        ( 2)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 b)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 c)

    eq-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus :
      (a b c : type-cohomology-Ab 𝕊¹ A 1)
      (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2) →
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a ＝
      map-precomp-cohomology-Ab (inl ∘ inl) A 2 w →
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 b ＝
      map-precomp-cohomology-Ab (inl ∘ inr) A 2 w →
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 c ＝
      map-precomp-cohomology-Ab inr A 2 w →
      map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A a b c ＝
      w
    eq-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
      a b c w α β γ =
      eq-cohomology-Ab-coproduct-three (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) A 2
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a b c)
        ( w)
        ( ( compute-inl-inl-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a b c) ∙
          ( α))
        ( ( compute-inl-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a b c) ∙
          ( β))
        ( ( compute-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a b c) ∙
          ( γ))

    compute-coordinate-second-cohomology-Ab-coproduct-three-torus :
      (j : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
      (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2) →
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A j w) ＝
      map-precomp-cohomology-Ab j A 2 w
    compute-coordinate-second-cohomology-Ab-coproduct-three-torus j w =
      is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr 𝕊¹ A 1
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A 0)
        ( map-precomp-cohomology-Ab j A 2 w)

    is-section-coordinate-second-cohomology-Ab-coproduct-three-torus :
      (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2) →
      map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inl) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inr) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A inr w) ＝
      w
    is-section-coordinate-second-cohomology-Ab-coproduct-three-torus w =
      eq-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inl) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inr) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A inr w)
        ( w)
        ( compute-coordinate-second-cohomology-Ab-coproduct-three-torus
          ( inl ∘ inl)
          ( w))
        ( compute-coordinate-second-cohomology-Ab-coproduct-three-torus
          ( inl ∘ inr)
          ( w))
        ( compute-coordinate-second-cohomology-Ab-coproduct-three-torus inr w)

    preserves-add-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus :
      (a a' b b' c c' : type-cohomology-Ab 𝕊¹ A 1) →
      map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) a a')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) b b')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) c c') ＝
      add-Ab
        ( cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2)
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a b c)
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          a' b' c')
    preserves-add-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
      a a' b b' c c' =
      eq-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) a a')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) b b')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) c c')
        ( _)
        ( H (inl ∘ inl) a a'
          ( compute-inl-inl-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a b c)
          ( compute-inl-inl-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a' b' c'))
        ( H (inl ∘ inr) b b'
          ( compute-inl-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a b c)
          ( compute-inl-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a' b' c'))
        ( H inr c c'
          ( compute-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a b c)
          ( compute-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
            a' b' c'))
      where
      H :
        (j : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
        (x x' : type-cohomology-Ab 𝕊¹ A 1)
        {w w' : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2} →
        map-precomp-cohomology-Ab j A 2 w ＝
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 x →
        map-precomp-cohomology-Ab j A 2 w' ＝
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 x' →
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
          ( add-Ab (cohomology-Ab 𝕊¹ A 1) x x') ＝
        map-precomp-cohomology-Ab j A 2
          ( add-Ab
            ( cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2)
            ( w)
            ( w'))
      H j x x' α β =
        ( preserves-add-hom-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
          ( hom-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)) ∙
        ( inv
          ( ( preserves-add-hom-Ab
              ( cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2)
              ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
              ( hom-precomp-cohomology-Ab j A 2)) ∙
            ( ap-add-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2) α β)))
```

### The presentation of the third cohomology group of a finite Seifert type is surjective

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  abstract
    eq-map-presentation-third-cohomology-Ab-finite-Seifert-type :
      (a b c : type-cohomology-Ab 𝕊¹ A 1)
      (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2) →
      map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A a b c ＝
      w →
      map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A a b c ＝
      connecting-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 2)
        ( w)
    eq-map-presentation-third-cohomology-Ab-finite-Seifert-type a b c w α =
      ( compute-map-presentation-third-cohomology-Ab-finite-Seifert-type
        p q r A a b c) ∙
      ( ap
        ( connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 2))
        ( α))

    is-surjective-connecting-map-cohomology-Ab-two-finite-Seifert-type :
      is-surjective
        ( connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 2))
    is-surjective-connecting-map-cohomology-Ab-two-finite-Seifert-type e =
      exists-class-is-zero-restriction-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 2)
        ( e)
        ( eq-is-contr
          ( is-contr-cohomology-Ab-succ-succ-succ-product-pants-graph-𝕊¹ A 0))
        ( eq-is-contr
          ( is-contr-cohomology-Ab-succ-succ-coproduct-three-𝕊¹ A 1))

    compute-map-presentation-coordinate-third-cohomology-Ab-finite-Seifert-type :
      (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2) →
      map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inl) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inr) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A inr w) ＝
      connecting-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 2)
        ( w)
    compute-map-presentation-coordinate-third-cohomology-Ab-finite-Seifert-type
      w =
      eq-map-presentation-third-cohomology-Ab-finite-Seifert-type
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inl) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inr) w)
        ( coordinate-second-cohomology-Ab-coproduct-three-torus A inr w)
        ( w)
        ( is-section-coordinate-second-cohomology-Ab-coproduct-three-torus A w)

    exists-map-presentation-third-cohomology-Ab-finite-Seifert-type :
      (e : type-cohomology-Ab (finite-Seifert-type p q r) A 3) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab 𝕊¹ A 1)
            ( λ a →
              Σ ( type-cohomology-Ab 𝕊¹ A 1)
                ( λ b →
                  Σ ( type-cohomology-Ab 𝕊¹ A 1)
                    ( λ c →
                      map-presentation-third-cohomology-Ab-finite-Seifert-type
                        p q r A a b c ＝
                      e))))
    exists-map-presentation-third-cohomology-Ab-finite-Seifert-type e =
      map-trunc-Prop
        ( λ t → H (pr1 t) (pr2 t))
        ( is-surjective-connecting-map-cohomology-Ab-two-finite-Seifert-type e)
      where
      H :
        (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2) →
        connecting-map-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 2)
          ( w) ＝
        e →
        Σ ( type-cohomology-Ab 𝕊¹ A 1)
          ( λ a →
            Σ ( type-cohomology-Ab 𝕊¹ A 1)
              ( λ b →
                Σ ( type-cohomology-Ab 𝕊¹ A 1)
                  ( λ c →
                    map-presentation-third-cohomology-Ab-finite-Seifert-type
                      p q r A a b c ＝
                    e)))
      pr1 (H w α) =
        coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inl) w
      pr1 (pr2 (H w α)) =
        coordinate-second-cohomology-Ab-coproduct-three-torus A (inl ∘ inr) w
      pr1 (pr2 (pr2 (H w α))) =
        coordinate-second-cohomology-Ab-coproduct-three-torus A inr w
      pr2 (pr2 (pr2 (H w α))) =
        ( compute-map-presentation-coordinate-third-cohomology-Ab-finite-Seifert-type
          ( w)) ∙
        ( α)
```

### The presentation of the third cohomology group of a finite Seifert type vanishes on triples with sum zero

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  abstract
    is-zero-map-presentation-third-cohomology-Ab-is-zero-sum-finite-Seifert-type :
      (a b c : type-cohomology-Ab 𝕊¹ A 1) →
      add-Ab (cohomology-Ab 𝕊¹ A 1) (add-Ab (cohomology-Ab 𝕊¹ A 1) a b) c ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1) →
      map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A a b c ＝
      zero-Ab (cohomology-Ab (finite-Seifert-type p q r) A 3)
    is-zero-map-presentation-third-cohomology-Ab-is-zero-sum-finite-Seifert-type
      a b c α =
      ( eq-map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
        ( a)
        ( b)
        ( c)
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1 β)
          ( zero-Ab (cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2)))
        ( eq-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          ( a)
          ( b)
          ( c)
          ( difference-map-cohomology-Ab f g A 2
            ( map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1 β)
            ( zero-Ab (cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2)))
          ( ( ap
              ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( ( inv (neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) a)) ∙
                ( ap (neg-Ab (cohomology-Ab 𝕊¹ A 1)) (inv (ap pr1 H))))) ∙
            ( inv
              ( compute-map-precomp-difference-map-cohomology-Ab-two-finite-Seifert-type
                p q r A β
                ( zero-Ab (cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2))
                ( inl ∘ inl)
                ( first-boundary-map-pants-graph)
                ( refl-htpy))))
          ( ( ap
              ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( ( inv (neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) b)) ∙
                ( ap (neg-Ab (cohomology-Ab 𝕊¹ A 1)) (inv (ap pr2 H))))) ∙
            ( inv
              ( compute-map-precomp-difference-map-cohomology-Ab-two-finite-Seifert-type
                p q r A β
                ( zero-Ab (cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2))
                ( inl ∘ inr)
                ( second-boundary-map-pants-graph)
                ( refl-htpy))))
          ( ( ap
              ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( ( eq-ev-eq-coefficients-integer-linear-expression
                  ( cohomology-Ab 𝕊¹ A 1)
                  ( var-two-integer-linear-expression)
                  ( add-integer-linear-expression
                    ( add-integer-linear-expression
                      ( add-integer-linear-expression
                        ( var-zero-integer-linear-expression)
                        ( var-one-integer-linear-expression))
                      ( var-two-integer-linear-expression))
                    ( neg-integer-linear-expression
                      ( neg-integer-linear-expression
                        ( add-integer-linear-expression
                          ( neg-integer-linear-expression
                            ( var-zero-integer-linear-expression))
                          ( neg-integer-linear-expression
                            ( var-one-integer-linear-expression))))))
                  ( refl)
                  ( a ∷ b ∷ c ∷ empty-tuple)) ∙
                ( ap
                  ( λ z →
                    add-Ab
                      ( cohomology-Ab 𝕊¹ A 1)
                      ( z)
                      ( neg-Ab
                        ( cohomology-Ab 𝕊¹ A 1)
                        ( neg-Ab
                          ( cohomology-Ab 𝕊¹ A 1)
                          ( add-Ab
                            ( cohomology-Ab 𝕊¹ A 1)
                            ( neg-Ab (cohomology-Ab 𝕊¹ A 1) a)
                            ( neg-Ab (cohomology-Ab 𝕊¹ A 1) b)))))
                  ( α)) ∙
                ( left-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) _) ∙
                ( ap
                  ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
                  ( ( ap
                      ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
                      ( inv
                        ( ap-add-Ab
                          ( cohomology-Ab 𝕊¹ A 1)
                          ( ap pr1 H)
                          ( ap pr2 H)))) ∙
                    ( inv
                      ( compute-third-boundary-cohomology-Ab-pants-graph A
                        ( β))))))) ∙
            ( inv
              ( compute-map-precomp-difference-map-cohomology-Ab-two-finite-Seifert-type
                p q r A β
                ( zero-Ab (cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2))
                ( inr)
                ( third-boundary-map-pants-graph)
                ( refl-htpy)))))) ∙
      ( is-zero-connecting-map-difference-map-cohomology-Ab f g
        ( cocone-pushout f g)
        ( up-pushout f g)
        ( A)
        ( 2)
        ( map-right-summand-cohomology-Ab-product-𝕊¹ pants-graph A 1 β)
        ( zero-Ab (cohomology-Ab ((𝕊¹ + 𝕊¹) + 𝕊¹) A 2)))
      where
      β : type-cohomology-Ab pants-graph A 1
      β =
        map-inv-restriction-boundary-cohomology-Ab-pants-graph A 1
          ( neg-Ab (cohomology-Ab 𝕊¹ A 1) a , neg-Ab (cohomology-Ab 𝕊¹ A 1) b)
      H :
        map-restriction-boundary-cohomology-Ab-pants-graph A 1 β ＝
        ( neg-Ab (cohomology-Ab 𝕊¹ A 1) a , neg-Ab (cohomology-Ab 𝕊¹ A 1) b)
      H =
        is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph A
          ( neg-Ab (cohomology-Ab 𝕊¹ A 1) a , neg-Ab (cohomology-Ab 𝕊¹ A 1) b)
```

### The presentation of the third cohomology group of a finite Seifert type preserves addition

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  (let f = left-map-span-finite-Seifert-type p q r)
  (let g = right-map-span-finite-Seifert-type p q r)
  where

  abstract
    preserves-add-map-presentation-third-cohomology-Ab-finite-Seifert-type :
      (a a' b b' c c' : type-cohomology-Ab 𝕊¹ A 1) →
      map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) a a')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) b b')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) c c') ＝
      add-Ab
        ( cohomology-Ab (finite-Seifert-type p q r) A 3)
        ( map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
          a b c)
        ( map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
          a' b' c')
    preserves-add-map-presentation-third-cohomology-Ab-finite-Seifert-type
      a a' b b' c c' =
      ( eq-map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) a a')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) b b')
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) c c')
        ( add-Ab
          ( cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2)
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            a b c)
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            a' b' c'))
        ( preserves-add-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
          A a a' b b' c c')) ∙
      ( preserves-add-hom-Ab
        ( cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2)
        ( cohomology-Ab (finite-Seifert-type p q r) A 3)
        ( hom-connecting-cohomology-Ab f g
          ( cocone-pushout f g)
          ( up-pushout f g)
          ( A)
          ( 2))) ∙
      ( inv
        ( ap-add-Ab
          ( cohomology-Ab (finite-Seifert-type p q r) A 3)
          ( compute-map-presentation-third-cohomology-Ab-finite-Seifert-type
            p q r A a b c)
          ( compute-map-presentation-third-cohomology-Ab-finite-Seifert-type
            p q r A a' b' c')))
```

### The homomorphism from the first cohomology group of the circle to the third cohomology group of a finite Seifert type

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  where

  map-third-cohomology-Ab-finite-Seifert-type :
    type-cohomology-Ab 𝕊¹ A 1 →
    type-cohomology-Ab (finite-Seifert-type p q r) A 3
  map-third-cohomology-Ab-finite-Seifert-type =
    map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
      ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
      ( zero-Ab (cohomology-Ab 𝕊¹ A 1))

  abstract
    preserves-add-map-third-cohomology-Ab-finite-Seifert-type :
      (θ θ' : type-cohomology-Ab 𝕊¹ A 1) →
      map-third-cohomology-Ab-finite-Seifert-type
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) θ θ') ＝
      add-Ab
        ( cohomology-Ab (finite-Seifert-type p q r) A 3)
        ( map-third-cohomology-Ab-finite-Seifert-type θ)
        ( map-third-cohomology-Ab-finite-Seifert-type θ')
    preserves-add-map-third-cohomology-Ab-finite-Seifert-type θ θ' =
      ( ap-binary
        ( λ x y →
          map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A x y
            ( add-Ab (cohomology-Ab 𝕊¹ A 1) θ θ'))
        ( inv
          ( left-unit-law-add-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))))
        ( inv
          ( left-unit-law-add-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))))) ∙
      ( preserves-add-map-presentation-third-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( A)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( θ)
        ( θ'))

  hom-third-cohomology-Ab-finite-Seifert-type :
    hom-Ab
      ( cohomology-Ab 𝕊¹ A 1)
      ( cohomology-Ab (finite-Seifert-type p q r) A 3)
  pr1 hom-third-cohomology-Ab-finite-Seifert-type =
    map-third-cohomology-Ab-finite-Seifert-type
  pr2 hom-third-cohomology-Ab-finite-Seifert-type {θ} {θ'} =
    preserves-add-map-third-cohomology-Ab-finite-Seifert-type θ θ'

  abstract
    compute-map-third-cohomology-Ab-finite-Seifert-type :
      (a b c : type-cohomology-Ab 𝕊¹ A 1) →
      map-third-cohomology-Ab-finite-Seifert-type
        ( add-Ab (cohomology-Ab 𝕊¹ A 1) (add-Ab (cohomology-Ab 𝕊¹ A 1) a b) c) ＝
      map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A a b c
    compute-map-third-cohomology-Ab-finite-Seifert-type a b c =
      ( inv
        ( left-unit-law-add-Ab
          ( cohomology-Ab (finite-Seifert-type p q r) A 3)
          ( _))) ∙
      ( ap
        ( λ z →
          add-Ab
            ( cohomology-Ab (finite-Seifert-type p q r) A 3)
            ( z)
            ( map-third-cohomology-Ab-finite-Seifert-type
              ( add-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b)
                ( c))))
        ( inv
          ( is-zero-map-presentation-third-cohomology-Ab-is-zero-sum-finite-Seifert-type
            ( p)
            ( q)
            ( r)
            ( A)
            ( a)
            ( b)
            ( neg-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b))
            ( right-inverse-law-add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b))))) ∙
      ( inv
        ( preserves-add-map-presentation-third-cohomology-Ab-finite-Seifert-type
          ( p)
          ( q)
          ( r)
          ( A)
          ( a)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( b)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( neg-Ab (cohomology-Ab 𝕊¹ A 1) (add-Ab (cohomology-Ab 𝕊¹ A 1) a b))
          ( add-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b)
            ( c)))) ∙
      ( ap
        ( λ x →
          map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A x
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( b)
              ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( neg-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b))
              ( add-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b)
                ( c))))
        ( right-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) a)) ∙
      ( ap
        ( λ y →
          map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A a y
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( neg-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b))
              ( add-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab (cohomology-Ab 𝕊¹ A 1) a b)
                ( c))))
        ( right-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) b)) ∙
      ( ap
        ( map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A a b)
        ( eq-ev-eq-coefficients-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( add-integer-linear-expression
            ( neg-integer-linear-expression
              ( add-integer-linear-expression
                ( var-zero-integer-linear-expression)
                ( var-one-integer-linear-expression)))
            ( add-integer-linear-expression
              ( add-integer-linear-expression
                ( var-zero-integer-linear-expression)
                ( var-one-integer-linear-expression))
              ( var-two-integer-linear-expression)))
          ( var-two-integer-linear-expression)
          ( refl)
          ( a ∷ b ∷ c ∷ empty-tuple)))

    is-surjective-map-third-cohomology-Ab-finite-Seifert-type :
      is-surjective map-third-cohomology-Ab-finite-Seifert-type
    is-surjective-map-third-cohomology-Ab-finite-Seifert-type e =
      map-trunc-Prop
        ( λ t →
          H (pr1 t) (pr1 (pr2 t)) (pr1 (pr2 (pr2 t))) (pr2 (pr2 (pr2 t))))
        ( exists-map-presentation-third-cohomology-Ab-finite-Seifert-type
          p q r A e)
      where
      H :
        (a b c : type-cohomology-Ab 𝕊¹ A 1) →
        map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
          a b c ＝
        e →
        fiber map-third-cohomology-Ab-finite-Seifert-type e
      pr1 (H a b c α) =
        add-Ab (cohomology-Ab 𝕊¹ A 1) (add-Ab (cohomology-Ab 𝕊¹ A 1) a b) c
      pr2 (H a b c α) =
        compute-map-third-cohomology-Ab-finite-Seifert-type a b c ∙ α
```

### The homomorphism to the third cohomology group of a finite Seifert type in terms of the second torus

```agda
module _
  (p q r : ℤ) {l : Level} (A : Ab l)
  where

  abstract
    compute-second-torus-map-third-cohomology-Ab-finite-Seifert-type :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-third-cohomology-Ab-finite-Seifert-type p q r A θ ＝
      map-presentation-third-cohomology-Ab-finite-Seifert-type p q r A
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( θ)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
    compute-second-torus-map-third-cohomology-Ab-finite-Seifert-type θ =
      ( ap
        ( map-third-cohomology-Ab-finite-Seifert-type p q r A)
        ( inv
          ( ( right-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) _) ∙
            ( left-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) θ)))) ∙
      ( compute-map-third-cohomology-Ab-finite-Seifert-type p q r A
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( θ)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))
```
