# Restriction of first cohomology classes along loops

```agda
module synthetic-homotopy-theory.restriction-first-cohomology-classes-along-loops where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-propositional-truncation
open import foundation.functoriality-set-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.precomposition-functions
open import foundation.propositional-truncations
open import foundation.set-truncations
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.abelian-groups

open import structured-types.pointed-types

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-pants-graph
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles

open import univalent-combinatorics.finite-choice
open import univalent-combinatorics.finite-types
```

</details>

## Idea

A loop `l : x ＝ x` in a type `X` determines a map `𝕊¹ → X` out of the
[circle](synthetic-homotopy-theory.circle.md), and hence a
{{#concept "restriction map" Disambiguation="of first cohomology classes along a loop" Agda=map-restriction-loop-cohomology-Ab}}

```text
  H¹(X ; A) → H¹(𝕊¹ ; A)
```

on
[cohomology](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
with coefficients in an [abelian group](group-theory.abelian-groups.md) `A`.
Every map `f : 𝕊¹ → X` that
[has the free loop](synthetic-homotopy-theory.free-loops-of-maps-out-of-circle.md)
`(x , l)` acts on first cohomology by the restriction map along `l`. The
restriction along the constant loop is zero, the restriction along `inv l` is
the negative of the restriction along `l`, and the restriction along `l ∙ l'` is
the sum of the restrictions along `l` and `l'`.

## Definitions

### Restriction of first cohomology classes along loops

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) {x : X} (l : x ＝ x)
  where

  map-restriction-loop-cohomology-Ab :
    type-cohomology-Ab X A 1 → type-cohomology-Ab 𝕊¹ A 1
  map-restriction-loop-cohomology-Ab =
    map-precomp-cohomology-Ab (map-apply-universal-property-𝕊¹ x l) A 1
```

## Properties

### Maps out of the circle act on first cohomology by restriction along their free loop

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (f : 𝕊¹ → X) {x : X} {l : x ＝ x}
  (E : has-free-loop-map-𝕊¹ f (x , l))
  where

  compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ :
    map-precomp-cohomology-Ab f A 1 ~ map-restriction-loop-cohomology-Ab A l
  compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ =
    htpy-map-precomp-cohomology-Ab A 1
      ( htpy-has-free-loop-map-𝕊¹ f
        ( map-apply-universal-property-𝕊¹ x l)
        ( x , l)
        ( E)
        ( has-free-loop-map-apply-universal-property-𝕊¹ x l))
```

### Restriction along the loop of the circle is the identity

```agda
module _
  {l : Level} (A : Ab l)
  where

  is-id-map-restriction-loop-cohomology-Ab-loop-𝕊¹ :
    map-restriction-loop-cohomology-Ab A loop-𝕊¹ ~ id
  is-id-map-restriction-loop-cohomology-Ab-loop-𝕊¹ c =
    ( inv
      ( compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ A id
        ( refl , right-unit ∙ ap-id loop-𝕊¹)
        ( c))) ∙
    ( preserves-id-map-precomp-cohomology-Ab 𝕊¹ A 1 c)
```

### Restriction along the constant loop is zero

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (x : X)
  where

  abstract
    is-zero-map-restriction-loop-cohomology-Ab-refl :
      (c : type-cohomology-Ab X A 1) →
      map-restriction-loop-cohomology-Ab A (refl {x = x}) c ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1)
    is-zero-map-restriction-loop-cohomology-Ab-refl c =
      ( inv
        ( compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ A
          ( λ _ → x)
          ( refl , right-unit ∙ ap-const x loop-𝕊¹)
          ( c))) ∙
      ( is-zero-map-precomp-cohomology-Ab-succ-const 𝕊¹ x A 0 c)
```

### Restriction along the inverse of a concatenation of loops

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) {x : X} (u v : x ＝ x)
  where

  loop-bouquet-structure-two-loops : unit + unit → x ＝ x
  loop-bouquet-structure-two-loops (inl _) = u
  loop-bouquet-structure-two-loops (inr _) = v

  map-pants-graph-two-loops : pants-graph → X
  map-pants-graph-two-loops =
    map-inv-is-equiv
      ( up-bouquet-structure-pants-graph X)
      ( x , loop-bouquet-structure-two-loops)

  Eq-bouquet-structure-map-pants-graph-two-loops :
    Eq-bouquet-structure
      ( ev-bouquet-structure
        ( bouquet-structure-pants-graph)
        ( X)
        ( map-pants-graph-two-loops))
      ( x , loop-bouquet-structure-two-loops)
  Eq-bouquet-structure-map-pants-graph-two-loops =
    Eq-eq-bouquet-structure _ _
      ( is-section-map-inv-is-equiv
        ( up-bouquet-structure-pants-graph X)
        ( x , loop-bouquet-structure-two-loops))

  abstract
    compute-map-restriction-loop-cohomology-Ab-inv-concat :
      (c : type-cohomology-Ab X A 1) →
      map-restriction-loop-cohomology-Ab A (inv (u ∙ v)) c ＝
      neg-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( add-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( map-restriction-loop-cohomology-Ab A u c)
          ( map-restriction-loop-cohomology-Ab A v c))
    compute-map-restriction-loop-cohomology-Ab-inv-concat c =
      ( inv
        ( compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ A
          ( χ ∘ third-boundary-map-pants-graph)
          ( has-free-loop-concat-map-𝕊¹
            ( χ ∘ third-boundary-map-pants-graph)
            ( has-free-loop-comp-map-𝕊¹ χ
              ( third-boundary-map-pants-graph)
              ( has-free-loop-third-boundary-map-pants-graph))
            ( pr1 E)
            ( coherence-square-ap-inv-concat-Id χ
              ( first-loop-pants-graph)
              ( second-loop-pants-graph)
              ( pr1 E)
              ( pr1 E)
              ( pr1 E)
              ( u)
              ( v)
              ( pr2 E (inl star))
              ( pr2 E (inr star))))
          ( c))) ∙
      ( preserves-comp-map-precomp-cohomology-Ab χ
        ( third-boundary-map-pants-graph)
        ( A)
        ( 1)
        ( c)) ∙
      ( compute-third-boundary-cohomology-Ab-pants-graph A
        ( map-precomp-cohomology-Ab χ A 1 c)) ∙
      ( ap
        ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( ap-binary
          ( add-Ab (cohomology-Ab 𝕊¹ A 1))
          ( ( inv
              ( preserves-comp-map-precomp-cohomology-Ab χ
                ( first-boundary-map-pants-graph)
                ( A)
                ( 1)
                ( c))) ∙
            ( compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ A
              ( χ ∘ first-boundary-map-pants-graph)
              ( has-free-loop-concat-map-𝕊¹
                ( χ ∘ first-boundary-map-pants-graph)
                ( has-free-loop-comp-map-𝕊¹ χ
                  ( first-boundary-map-pants-graph)
                  ( has-free-loop-first-boundary-map-pants-graph))
                ( pr1 E)
                ( pr2 E (inl star)))
              ( c)))
          ( ( inv
              ( preserves-comp-map-precomp-cohomology-Ab χ
                ( second-boundary-map-pants-graph)
                ( A)
                ( 1)
                ( c))) ∙
            ( compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ A
              ( χ ∘ second-boundary-map-pants-graph)
              ( has-free-loop-concat-map-𝕊¹
                ( χ ∘ second-boundary-map-pants-graph)
                ( has-free-loop-comp-map-𝕊¹ χ
                  ( second-boundary-map-pants-graph)
                  ( has-free-loop-second-boundary-map-pants-graph))
                ( pr1 E)
                ( pr2 E (inr star)))
              ( c)))))
      where
      χ : pants-graph → X
      χ = map-pants-graph-two-loops
      E :
        Eq-bouquet-structure
          ( ev-bouquet-structure bouquet-structure-pants-graph X χ)
          ( x , loop-bouquet-structure-two-loops)
      E = Eq-bouquet-structure-map-pants-graph-two-loops
```

### Restriction along the inverse of a loop

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) {x : X} (u : x ＝ x)
  where

  abstract
    compute-map-restriction-loop-cohomology-Ab-inv :
      (c : type-cohomology-Ab X A 1) →
      map-restriction-loop-cohomology-Ab A (inv u) c ＝
      neg-Ab (cohomology-Ab 𝕊¹ A 1) (map-restriction-loop-cohomology-Ab A u c)
    compute-map-restriction-loop-cohomology-Ab-inv c =
      ( ap
        ( λ l → map-restriction-loop-cohomology-Ab A (inv l) c)
        ( inv right-unit)) ∙
      ( compute-map-restriction-loop-cohomology-Ab-inv-concat A u refl c) ∙
      ( ap
        ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( ( ap
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( map-restriction-loop-cohomology-Ab A u c))
            ( is-zero-map-restriction-loop-cohomology-Ab-refl A _ c)) ∙
          ( right-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) _)))
```

### Restriction along a concatenation of loops

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) {x : X} (u v : x ＝ x)
  where

  abstract
    compute-map-restriction-loop-cohomology-Ab-concat :
      (c : type-cohomology-Ab X A 1) →
      map-restriction-loop-cohomology-Ab A (u ∙ v) c ＝
      add-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( map-restriction-loop-cohomology-Ab A u c)
        ( map-restriction-loop-cohomology-Ab A v c)
    compute-map-restriction-loop-cohomology-Ab-concat c =
      ( ap
        ( λ l → map-restriction-loop-cohomology-Ab A l c)
        ( inv (inv-inv (u ∙ v)))) ∙
      ( compute-map-restriction-loop-cohomology-Ab-inv A (inv (u ∙ v)) c) ∙
      ( ap
        ( neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( compute-map-restriction-loop-cohomology-Ab-inv-concat A u v c)) ∙
      ( neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) _)
```

### Restriction along the loops of a finite bouquet of circles is surjective

Consider a type `X` with the
[universal property of the bouquet of circles](synthetic-homotopy-theory.universal-property-bouquets-of-circles.md)
indexed by a [finite type](univalent-combinatorics.finite-types.md) `I`. Then
for every family of classes `a : I → H¹(𝕊¹ ; A)` there is a class in `H¹(X ; A)`
that restricts to `a i` along the `i`-th loop, for every `i : I`.

```agda
module _
  {l1 l2 l3 : Level} {I : UU l1} {X : UU l2} (s : bouquet-structure I X)
  (up-s : universal-property-bouquet-of-circles s) (A : Ab l3)
  (let K = type-eilenberg-mac-lane-space-Ab A 0)
  (let k = point-Pointed-Type (eilenberg-mac-lane-space-Ab A 0))
  (f : I → 𝕊¹ → K) (p : (i : I) → f i base-𝕊¹ ＝ k)
  where

  loop-bouquet-structure-family-pointed-maps-𝕊¹ : I → k ＝ k
  loop-bouquet-structure-family-pointed-maps-𝕊¹ i =
    inv (p i) ∙ (ap (f i) loop-𝕊¹ ∙ p i)

  map-bouquet-structure-family-pointed-maps-𝕊¹ : X → K
  map-bouquet-structure-family-pointed-maps-𝕊¹ =
    map-inv-is-equiv
      ( up-s K)
      ( k , loop-bouquet-structure-family-pointed-maps-𝕊¹)

  Eq-bouquet-structure-map-bouquet-structure-family-pointed-maps-𝕊¹ :
    Eq-bouquet-structure
      ( ev-bouquet-structure s K map-bouquet-structure-family-pointed-maps-𝕊¹)
      ( k , loop-bouquet-structure-family-pointed-maps-𝕊¹)
  Eq-bouquet-structure-map-bouquet-structure-family-pointed-maps-𝕊¹ =
    Eq-eq-bouquet-structure _ _
      ( is-section-map-inv-is-equiv
        ( up-s K)
        ( k , loop-bouquet-structure-family-pointed-maps-𝕊¹))

  htpy-map-bouquet-structure-family-pointed-maps-𝕊¹ :
    (i : I) →
    ( map-bouquet-structure-family-pointed-maps-𝕊¹ ∘
      map-apply-universal-property-𝕊¹
        ( base-bouquet-structure s)
        ( loop-bouquet-structure s i)) ~
    f i
  htpy-map-bouquet-structure-family-pointed-maps-𝕊¹ i =
    htpy-has-free-loop-map-𝕊¹
      ( map-bouquet-structure-family-pointed-maps-𝕊¹ ∘
        map-apply-universal-property-𝕊¹
          ( base-bouquet-structure s)
          ( loop-bouquet-structure s i))
      ( f i)
      ( k , loop-bouquet-structure-family-pointed-maps-𝕊¹ i)
      ( has-free-loop-concat-map-𝕊¹
        ( map-bouquet-structure-family-pointed-maps-𝕊¹ ∘
          map-apply-universal-property-𝕊¹
            ( base-bouquet-structure s)
            ( loop-bouquet-structure s i))
        ( has-free-loop-comp-map-𝕊¹
          ( map-bouquet-structure-family-pointed-maps-𝕊¹)
          ( map-apply-universal-property-𝕊¹
            ( base-bouquet-structure s)
            ( loop-bouquet-structure s i))
          ( has-free-loop-map-apply-universal-property-𝕊¹
            ( base-bouquet-structure s)
            ( loop-bouquet-structure s i)))
        ( pr1 Eq-bouquet-structure-map-bouquet-structure-family-pointed-maps-𝕊¹)
        ( pr2
          ( Eq-bouquet-structure-map-bouquet-structure-family-pointed-maps-𝕊¹)
          ( i)))
      ( p i , inv (is-section-inv-concat (p i) (ap (f i) loop-𝕊¹ ∙ p i)))

  class-bouquet-structure-family-pointed-maps-𝕊¹ : type-cohomology-Ab X A 1
  class-bouquet-structure-family-pointed-maps-𝕊¹ =
    map-inv-equiv
      ( equiv-trunc-map-cohomology-Ab-succ X A 0)
      ( unit-trunc-Set map-bouquet-structure-family-pointed-maps-𝕊¹)

  abstract
    compute-map-restriction-loop-class-bouquet-structure-family-pointed-maps-𝕊¹ :
      (i : I) →
      map-equiv
        ( equiv-trunc-map-cohomology-Ab-succ 𝕊¹ A 0)
        ( map-restriction-loop-cohomology-Ab A
          ( loop-bouquet-structure s i)
          ( class-bouquet-structure-family-pointed-maps-𝕊¹)) ＝
      unit-trunc-Set (f i)
    compute-map-restriction-loop-class-bouquet-structure-family-pointed-maps-𝕊¹
      i =
      ( naturality-precomp-map-equiv-trunc-map-cohomology-Ab-succ
        ( map-apply-universal-property-𝕊¹
          ( base-bouquet-structure s)
          ( loop-bouquet-structure s i))
        ( A)
        ( 0)
        ( class-bouquet-structure-family-pointed-maps-𝕊¹)) ∙
      ( ap
        ( map-trunc-Set
          ( precomp
            ( map-apply-universal-property-𝕊¹
              ( base-bouquet-structure s)
              ( loop-bouquet-structure s i))
            ( K)))
        ( is-section-map-inv-equiv
          ( equiv-trunc-map-cohomology-Ab-succ X A 0)
          ( unit-trunc-Set map-bouquet-structure-family-pointed-maps-𝕊¹))) ∙
      ( naturality-unit-trunc-Set
        ( precomp
          ( map-apply-universal-property-𝕊¹
            ( base-bouquet-structure s)
            ( loop-bouquet-structure s i))
          ( K))
        ( map-bouquet-structure-family-pointed-maps-𝕊¹)) ∙
      ( ap
        ( unit-trunc-Set)
        ( eq-htpy (htpy-map-bouquet-structure-family-pointed-maps-𝕊¹ i)))

module _
  {l : Level} (A : Ab l) (a : type-cohomology-Ab 𝕊¹ A 1)
  where

  pointed-map-class-first-cohomology-Ab-𝕊¹ : UU (lsuc l)
  pointed-map-class-first-cohomology-Ab-𝕊¹ =
    Σ ( 𝕊¹ → type-eilenberg-mac-lane-space-Ab A 0)
      ( λ f →
        ( f base-𝕊¹ ＝ point-Pointed-Type (eilenberg-mac-lane-space-Ab A 0)) ×
        ( map-equiv (equiv-trunc-map-cohomology-Ab-succ 𝕊¹ A 0) a ＝
          unit-trunc-Set f))

  abstract
    exists-pointed-map-class-first-cohomology-Ab-𝕊¹ :
      type-trunc-Prop pointed-map-class-first-cohomology-Ab-𝕊¹
    exists-pointed-map-class-first-cohomology-Ab-𝕊¹ =
      apply-universal-property-trunc-Prop
        ( is-surjective-unit-trunc-Set
          ( 𝕊¹ → type-eilenberg-mac-lane-space-Ab A 0)
          ( map-equiv (equiv-trunc-map-cohomology-Ab-succ 𝕊¹ A 0) a))
        ( trunc-Prop pointed-map-class-first-cohomology-Ab-𝕊¹)
        ( λ (f , q) →
          map-trunc-Prop
            ( λ p → (f , p , inv q))
            ( mere-eq-is-0-connected
              ( is-0-connected-eilenberg-mac-lane-space-Ab A 0)
              ( f base-𝕊¹)
              ( point-Pointed-Type (eilenberg-mac-lane-space-Ab A 0))))

module _
  {l1 l2 l3 : Level} {I : UU l1} {X : UU l2} (s : bouquet-structure I X)
  (up-s : universal-property-bouquet-of-circles s) (A : Ab l3)
  (a : I → type-cohomology-Ab 𝕊¹ A 1)
  where

  class-eq-map-restriction-loop-cohomology-Ab-bouquet-structure :
    UU (l1 ⊔ l2 ⊔ lsuc l3)
  class-eq-map-restriction-loop-cohomology-Ab-bouquet-structure =
    Σ ( type-cohomology-Ab X A 1)
      ( λ β →
        (i : I) →
        map-restriction-loop-cohomology-Ab A (loop-bouquet-structure s i) β ＝
        a i)

  abstract
    class-eq-map-restriction-loop-family-pointed-map-class-first-cohomology-Ab-𝕊¹ :
      ((i : I) → pointed-map-class-first-cohomology-Ab-𝕊¹ A (a i)) →
      class-eq-map-restriction-loop-cohomology-Ab-bouquet-structure
    pr1
      ( class-eq-map-restriction-loop-family-pointed-map-class-first-cohomology-Ab-𝕊¹
        u) =
      class-bouquet-structure-family-pointed-maps-𝕊¹ s up-s A
        ( λ i → pr1 (u i))
        ( λ i → pr1 (pr2 (u i)))
    pr2
      ( class-eq-map-restriction-loop-family-pointed-map-class-first-cohomology-Ab-𝕊¹
        u)
      i =
      is-injective-equiv
        ( equiv-trunc-map-cohomology-Ab-succ 𝕊¹ A 0)
        ( ( compute-map-restriction-loop-class-bouquet-structure-family-pointed-maps-𝕊¹
            ( s)
            ( up-s)
            ( A)
            ( λ i → pr1 (u i))
            ( λ i → pr1 (pr2 (u i)))
            ( i)) ∙
          ( inv (pr2 (pr2 (u i)))))

    exists-class-eq-map-restriction-loop-cohomology-Ab-bouquet-structure :
      is-finite I →
      type-trunc-Prop
        ( class-eq-map-restriction-loop-cohomology-Ab-bouquet-structure)
    exists-class-eq-map-restriction-loop-cohomology-Ab-bouquet-structure H =
      map-trunc-Prop
        ( class-eq-map-restriction-loop-family-pointed-map-class-first-cohomology-Ab-𝕊¹)
        ( finite-choice H
          ( λ i → exists-pointed-map-class-first-cohomology-Ab-𝕊¹ A (a i)))
```
