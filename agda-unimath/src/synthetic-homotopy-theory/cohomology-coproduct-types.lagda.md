# Cohomology of coproduct types

```agda
module synthetic-homotopy-theory.cohomology-coproduct-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.function-types
open import foundation.functoriality-set-truncation
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.set-truncations
open import foundation.sets
open import foundation.universal-property-coproduct-types
open import foundation.universe-levels

open import group-theory.abelian-groups

open import synthetic-homotopy-theory.cocycles-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
```

</details>

## Idea

The
[cohomology group](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
`Hⁿ(X + Y ; A)` of a [coproduct](foundation-core.coproduct-types.md) is the
product of the cohomology groups `Hⁿ(X ; A)` and `Hⁿ(Y ; A)`: the map

```text
  Hⁿ(X + Y ; A) → Hⁿ(X ; A) × Hⁿ(Y ; A)
```

induced by the two inclusions is an
[equivalence](foundation-core.equivalences.md). This holds already for
cocycles, by the
[universal property of coproducts](foundation.universal-property-coproduct-types.md).

## Definitions

### The restriction maps of a coproduct

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (Y : UU l2) (A : Ab l3) (n : ℕ)
  where

  map-cocycle-Ab-coproduct :
    cocycle-Ab (X + Y) A n → cocycle-Ab X A n × cocycle-Ab Y A n
  map-cocycle-Ab-coproduct e =
    ( map-precomp-cocycle-Ab inl A n e , map-precomp-cocycle-Ab inr A n e)

  map-cohomology-Ab-coproduct :
    type-cohomology-Ab (X + Y) A n →
    type-cohomology-Ab X A n × type-cohomology-Ab Y A n
  map-cohomology-Ab-coproduct c =
    ( map-precomp-cohomology-Ab inl A n c ,
      map-precomp-cohomology-Ab inr A n c)
```

## Properties

### The restriction maps of a coproduct form an equivalence

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (Y : UU l2) (A : Ab l3) (n : ℕ)
  where

  abstract
    is-equiv-map-cocycle-Ab-coproduct :
      is-equiv (map-cocycle-Ab-coproduct X Y A n)
    is-equiv-map-cocycle-Ab-coproduct =
      is-equiv-htpy
        ( pair-eq ∘
          ap (ev-inl-inr (λ _ → type-eilenberg-mac-lane-space-Ab A n)))
        ( λ e →
          eq-pair
            ( ap-comp
              ( pr1)
              ( ev-inl-inr (λ _ → type-eilenberg-mac-lane-space-Ab A n))
              ( e))
            ( ap-comp
              ( pr2)
              ( ev-inl-inr (λ _ → type-eilenberg-mac-lane-space-Ab A n))
              ( e)))
        ( is-equiv-comp
          ( pair-eq)
          ( ap (ev-inl-inr (λ _ → type-eilenberg-mac-lane-space-Ab A n)))
          ( is-emb-is-equiv
            ( universal-property-coproduct
              ( type-eilenberg-mac-lane-space-Ab A n))
            ( _)
            ( _))
          ( is-equiv-pair-eq _ _))

    is-equiv-map-cohomology-Ab-coproduct :
      is-equiv (map-cohomology-Ab-coproduct X Y A n)
    is-equiv-map-cohomology-Ab-coproduct =
      is-equiv-htpy
        ( map-equiv-distributive-trunc-product-Set
            ( cocycle-Ab X A n)
            ( cocycle-Ab Y A n) ∘
          map-trunc-Set (map-cocycle-Ab-coproduct X Y A n))
        ( function-dependent-universal-property-trunc-Set
          ( λ c →
            set-Prop
              ( Id-Prop
                ( product-Set
                  ( set-cohomology-Ab X A n)
                  ( set-cohomology-Ab Y A n))
                ( map-cohomology-Ab-coproduct X Y A n c)
                ( map-equiv-distributive-trunc-product-Set
                  ( cocycle-Ab X A n)
                  ( cocycle-Ab Y A n)
                  ( map-trunc-Set (map-cocycle-Ab-coproduct X Y A n) c))))
          ( λ e →
            ( eq-pair
              ( compute-class-map-precomp-cohomology-Ab inl A n e)
              ( compute-class-map-precomp-cohomology-Ab inr A n e)) ∙
            ( inv
              ( triangle-distributive-trunc-product-Set
                ( cocycle-Ab X A n)
                ( cocycle-Ab Y A n)
                ( map-cocycle-Ab-coproduct X Y A n e))) ∙
            ( inv
              ( ap
                ( map-equiv-distributive-trunc-product-Set
                  ( cocycle-Ab X A n)
                  ( cocycle-Ab Y A n))
                ( naturality-unit-trunc-Set
                  ( map-cocycle-Ab-coproduct X Y A n)
                  ( e))))))
        ( is-equiv-comp
          ( map-equiv-distributive-trunc-product-Set
            ( cocycle-Ab X A n)
            ( cocycle-Ab Y A n))
          ( map-trunc-Set (map-cocycle-Ab-coproduct X Y A n))
          ( is-equiv-map-equiv
            ( equiv-trunc-Set
              ( map-cocycle-Ab-coproduct X Y A n ,
                is-equiv-map-cocycle-Ab-coproduct)))
          ( is-equiv-map-equiv
            ( equiv-distributive-trunc-product-Set
              ( cocycle-Ab X A n)
              ( cocycle-Ab Y A n))))

  equiv-cohomology-Ab-coproduct :
    type-cohomology-Ab (X + Y) A n ≃
    type-cohomology-Ab X A n × type-cohomology-Ab Y A n
  equiv-cohomology-Ab-coproduct =
    ( map-cohomology-Ab-coproduct X Y A n ,
      is-equiv-map-cohomology-Ab-coproduct)
```

### Cohomology classes of a coproduct with equal restrictions are equal

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (Y : UU l2) (A : Ab l3) (n : ℕ)
  where

  eq-cohomology-Ab-coproduct :
    (c c' : type-cohomology-Ab (X + Y) A n) →
    map-precomp-cohomology-Ab inl A n c ＝
    map-precomp-cohomology-Ab inl A n c' →
    map-precomp-cohomology-Ab inr A n c ＝
    map-precomp-cohomology-Ab inr A n c' →
    c ＝ c'
  eq-cohomology-Ab-coproduct c c' p q =
    is-injective-equiv (equiv-cohomology-Ab-coproduct X Y A n) (eq-pair p q)
```

### The cohomology of a coproduct of types with trivial cohomology is trivial

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (Y : UU l2) (A : Ab l3) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-coproduct :
      is-contr (type-cohomology-Ab X A n) →
      is-contr (type-cohomology-Ab Y A n) →
      is-contr (type-cohomology-Ab (X + Y) A n)
    is-contr-cohomology-Ab-coproduct H K =
      is-contr-equiv
        ( type-cohomology-Ab X A n × type-cohomology-Ab Y A n)
        ( equiv-cohomology-Ab-coproduct X Y A n)
        ( is-contr-product H K)
```

### Cohomology of coproducts of three types

A cohomology class on `(X + Y) + Z` is determined by its restrictions to `X`,
`Y` and `Z`, and every triple of classes arises in this way.

```agda
module _
  {l1 l2 l3 l4 : Level} (X : UU l1) (Y : UU l2) (Z : UU l3) (A : Ab l4) (n : ℕ)
  where

  map-inv-cohomology-Ab-coproduct-three :
    type-cohomology-Ab X A n → type-cohomology-Ab Y A n →
    type-cohomology-Ab Z A n → type-cohomology-Ab ((X + Y) + Z) A n
  map-inv-cohomology-Ab-coproduct-three a b c =
    map-inv-equiv
      ( equiv-cohomology-Ab-coproduct (X + Y) Z A n)
      ( map-inv-equiv (equiv-cohomology-Ab-coproduct X Y A n) (a , b) , c)

  abstract
    compute-inl-inl-map-inv-cohomology-Ab-coproduct-three :
      (a : type-cohomology-Ab X A n) (b : type-cohomology-Ab Y A n)
      (c : type-cohomology-Ab Z A n) →
      map-precomp-cohomology-Ab (inl ∘ inl) A n
        ( map-inv-cohomology-Ab-coproduct-three a b c) ＝
      a
    compute-inl-inl-map-inv-cohomology-Ab-coproduct-three a b c =
      ( preserves-comp-map-precomp-cohomology-Ab inl inl A n _) ∙
      ( ap
        ( map-precomp-cohomology-Ab inl A n)
        ( ap
          ( pr1)
          ( is-section-map-inv-equiv
            ( equiv-cohomology-Ab-coproduct (X + Y) Z A n)
            ( _ , c)))) ∙
      ( ap
        ( pr1)
        ( is-section-map-inv-equiv
          ( equiv-cohomology-Ab-coproduct X Y A n)
          ( a , b)))

    compute-inl-inr-map-inv-cohomology-Ab-coproduct-three :
      (a : type-cohomology-Ab X A n) (b : type-cohomology-Ab Y A n)
      (c : type-cohomology-Ab Z A n) →
      map-precomp-cohomology-Ab (inl ∘ inr) A n
        ( map-inv-cohomology-Ab-coproduct-three a b c) ＝
      b
    compute-inl-inr-map-inv-cohomology-Ab-coproduct-three a b c =
      ( preserves-comp-map-precomp-cohomology-Ab inl inr A n _) ∙
      ( ap
        ( map-precomp-cohomology-Ab inr A n)
        ( ap
          ( pr1)
          ( is-section-map-inv-equiv
            ( equiv-cohomology-Ab-coproduct (X + Y) Z A n)
            ( _ , c)))) ∙
      ( ap
        ( pr2)
        ( is-section-map-inv-equiv
          ( equiv-cohomology-Ab-coproduct X Y A n)
          ( a , b)))

    compute-inr-map-inv-cohomology-Ab-coproduct-three :
      (a : type-cohomology-Ab X A n) (b : type-cohomology-Ab Y A n)
      (c : type-cohomology-Ab Z A n) →
      map-precomp-cohomology-Ab inr A n
        ( map-inv-cohomology-Ab-coproduct-three a b c) ＝
      c
    compute-inr-map-inv-cohomology-Ab-coproduct-three a b c =
      ap
        ( pr2)
        ( is-section-map-inv-equiv
          ( equiv-cohomology-Ab-coproduct (X + Y) Z A n)
          ( _ , c))

    eq-cohomology-Ab-coproduct-three :
      (c c' : type-cohomology-Ab ((X + Y) + Z) A n) →
      map-precomp-cohomology-Ab (inl ∘ inl) A n c ＝
      map-precomp-cohomology-Ab (inl ∘ inl) A n c' →
      map-precomp-cohomology-Ab (inl ∘ inr) A n c ＝
      map-precomp-cohomology-Ab (inl ∘ inr) A n c' →
      map-precomp-cohomology-Ab inr A n c ＝
      map-precomp-cohomology-Ab inr A n c' →
      c ＝ c'
    eq-cohomology-Ab-coproduct-three c c' p q r =
      is-injective-equiv
        ( equiv-cohomology-Ab-coproduct (X + Y) Z A n)
        ( eq-pair
          ( is-injective-equiv
            ( equiv-cohomology-Ab-coproduct X Y A n)
            ( eq-pair
              ( ( inv
                  ( preserves-comp-map-precomp-cohomology-Ab inl inl A n c)) ∙
                ( p) ∙
                ( preserves-comp-map-precomp-cohomology-Ab inl inl A n c'))
              ( ( inv
                  ( preserves-comp-map-precomp-cohomology-Ab inl inr A n c)) ∙
                ( q) ∙
                ( preserves-comp-map-precomp-cohomology-Ab inl inr A n c'))))
          ( r))
```
