# Pointed maps realizing homomorphisms of abelian groups

```agda
module
  synthetic-homotopy-theory.pointed-maps-realizing-homomorphisms-abelian-groups
  where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups

open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.iterated-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.looping-pointed-maps
```

</details>

## Idea

Consider an `n`-[connected](foundation.connected-types.md)
[pointed type](structured-types.pointed-types.md) `X` and an
`(n+1)`-[truncated](foundation.truncated-types.md) pointed type `Y`, and suppose
that the types of `(n+1)`-fold loops of `X` and `Y` are
[equivalent](foundation-core.equivalences.md) to the underlying types of
[abelian groups](group-theory.abelian-groups.md) `A` and `B`, by equivalences

```text
  τ_X : Ωⁿ⁺¹ X ≃ A        τ_Y : Ωⁿ⁺¹ Y ≃ B
```

that map concatenation to addition. Then by the
[pointed mapping theorem](synthetic-homotopy-theory.looping-pointed-maps.md),
every [homomorphism](group-theory.homomorphisms-abelian-groups.md) `f : A → B`
is {{#concept "realized" Disambiguation="homomorphism of abelian groups by a pointed map" Agda=pointed-map-hom-Ab-iterated-Ω}}
by a [pointed map](structured-types.pointed-maps.md) `F : X →∗ Y` such
that the square

```text
              Ωⁿ⁺¹ F
     Ωⁿ⁺¹ X ---------> Ωⁿ⁺¹ Y
        |                 |
    τ_X |                 | τ_Y
        ∨                 ∨
        A --------------> B
                 f
```

commutes. If `Y` is also `n`-connected and `f` is an
[isomorphism](group-theory.isomorphisms-abelian-groups.md), then `F` is an
equivalence.

## Definitions

```agda
module _
  {l1 l2 l3 l4 : Level} (n : ℕ)
  (X : Pointed-Type l1) (A : Ab l2) (Y : Pointed-Type l3) (B : Ab l4)
  (H : is-connected (truncation-level-ℕ n) (type-Pointed-Type X))
  (K : is-trunc (truncation-level-ℕ (succ-ℕ n)) (type-Pointed-Type Y))
  (τX : type-Ω (iterated-loop-space' n X) ≃ type-Ab A)
  (μX :
    (p q : type-Ω (iterated-loop-space' n X)) →
    map-equiv τX (p ∙ q) ＝ add-Ab A (map-equiv τX p) (map-equiv τX q))
  (τY : type-Ω (iterated-loop-space' n Y) ≃ type-Ab B)
  (μY :
    (p q : type-Ω (iterated-loop-space' n Y)) →
    map-equiv τY (p ∙ q) ＝ add-Ab B (map-equiv τY p) (map-equiv τY q))
  (f : hom-Ab A B)
  where

  mul-hom-iterated-Ω-hom-Ab : mul-hom-iterated-Ω n X Y
  pr1 mul-hom-iterated-Ω-hom-Ab =
    map-inv-equiv τY ∘ map-hom-Ab A B f ∘ map-equiv τX
  pr2 mul-hom-iterated-Ω-hom-Ab p q =
    is-injective-equiv τY
      ( ( is-section-map-inv-equiv τY _) ∙
        ( ap (map-hom-Ab A B f) (μX p q)) ∙
        ( preserves-add-hom-Ab A B f) ∙
        ( inv
          ( ( μY _ _) ∙
            ( ap-binary
              ( add-Ab B)
              ( is-section-map-inv-equiv τY _)
              ( is-section-map-inv-equiv τY _)))))

  pointed-map-hom-Ab-iterated-Ω : X →∗ Y
  pointed-map-hom-Ab-iterated-Ω =
    map-inv-equiv
      ( equiv-mul-hom-iterated-Ω-pointed-map n X Y H K)
      ( mul-hom-iterated-Ω-hom-Ab)

  map-pointed-map-hom-Ab-iterated-Ω :
    type-Pointed-Type X → type-Pointed-Type Y
  map-pointed-map-hom-Ab-iterated-Ω =
    map-pointed-map pointed-map-hom-Ab-iterated-Ω
```

## Properties

### Computing the action on loops of the pointed map realizing a homomorphism

```agda
  htpy-map-Ω-pointed-map-hom-Ab-iterated-Ω :
    map-Ω (pointed-map-iterated-loop-space' n pointed-map-hom-Ab-iterated-Ω) ~
    map-inv-equiv τY ∘ map-hom-Ab A B f ∘ map-equiv τX
  htpy-map-Ω-pointed-map-hom-Ab-iterated-Ω =
    htpy-eq
      ( ap
        ( pr1)
        ( is-section-map-inv-equiv
          ( equiv-mul-hom-iterated-Ω-pointed-map n X Y H K)
          ( mul-hom-iterated-Ω-hom-Ab)))

  compute-map-Ω-pointed-map-hom-Ab-iterated-Ω :
    (p : type-Ω (iterated-loop-space' n X)) →
    map-equiv τY
      ( map-Ω
        ( pointed-map-iterated-loop-space' n pointed-map-hom-Ab-iterated-Ω)
        ( p)) ＝
    map-hom-Ab A B f (map-equiv τX p)
  compute-map-Ω-pointed-map-hom-Ab-iterated-Ω p =
    ( ap (map-equiv τY) (htpy-map-Ω-pointed-map-hom-Ab-iterated-Ω p)) ∙
    ( is-section-map-inv-equiv τY _)
```

### The pointed map realizing an isomorphism is an equivalence

```agda
  abstract
    is-equiv-map-pointed-map-hom-Ab-iterated-Ω :
      is-connected (truncation-level-ℕ n) (type-Pointed-Type Y) →
      is-equiv (map-hom-Ab A B f) →
      is-equiv map-pointed-map-hom-Ab-iterated-Ω
    is-equiv-map-pointed-map-hom-Ab-iterated-Ω H' L =
      is-equiv-is-equiv-map-Ω-pointed-map-iterated-loop-space' n X Y
        ( pointed-map-hom-Ab-iterated-Ω)
        ( H)
        ( H')
        ( is-equiv-htpy
          ( map-inv-equiv τY ∘ map-hom-Ab A B f ∘ map-equiv τX)
          ( htpy-map-Ω-pointed-map-hom-Ab-iterated-Ω)
          ( is-equiv-comp
            ( map-inv-equiv τY ∘ map-hom-Ab A B f)
            ( map-equiv τX)
            ( is-equiv-map-equiv τX)
            ( is-equiv-comp
              ( map-inv-equiv τY)
              ( map-hom-Ab A B f)
              ( L)
              ( is-equiv-map-inv-equiv τY))))
```
