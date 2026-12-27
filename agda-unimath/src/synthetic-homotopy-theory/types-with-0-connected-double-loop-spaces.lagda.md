# Types with 0-connected double loop spaces

```agda
module synthetic-homotopy-theory.types-with-0-connected-double-loop-spaces where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.connected-maps
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.functoriality-propositional-truncation
open import foundation.functoriality-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.mere-equality
open import foundation.propositions
open import foundation.sets
open import foundation.subuniverse-of-contractible-types
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels
```

</details>

## Idea

Consider a [0-connected type](foundation.0-connected-types.md) `X` with a point
`a` such that the
[double loop space](synthetic-homotopy-theory.double-loop-spaces.md)
`refl ＝ refl` of `X` at `a` is 0-connected, i.e., such that the second homotopy
group of `X` is trivial. Then the 2-[truncation](foundation.truncations.md) of
`X` is a [1-type](foundation-core.1-types.md).

Indeed, the loop space of `‖X‖₂` at `|a|` is `‖a ＝ a‖₁`, and the type of
identifications `|p| ＝ |p|` in `‖a ＝ a‖₁` is `‖p ＝ p‖₀`, which is
[contractible](foundation-core.contractible-types.md) because `p ＝ p` is
[equivalent](foundation-core.equivalences.md) to `refl ＝ refl`.

## Properties

```agda
module _
  {l : Level} {X : UU l} (a : X)
  where

  equiv-Ω-Id-refl : {y : X} (p : a ＝ y) → (p ＝ p) ≃ (refl {x = a} ＝ refl)
  equiv-Ω-Id-refl refl = id-equiv

module _
  {l : Level} {X : UU l} (a : X)
  (K : is-0-connected (refl {x = a} ＝ refl))
  where

  is-contr-Ω-unit-trunc-one-Ω :
    (p : a ＝ a) → is-contr (unit-trunc {k = one-𝕋} p ＝ unit-trunc p)
  is-contr-Ω-unit-trunc-one-Ω p =
    is-contr-equiv'
      ( type-trunc zero-𝕋 (p ＝ p))
      ( effectiveness-trunc zero-𝕋 p p)
      ( is-contr-equiv
        ( type-trunc zero-𝕋 (refl {x = a} ＝ refl))
        ( equiv-trunc zero-𝕋 (equiv-Ω-Id-refl a p))
        ( K))

  is-contr-Ω-trunc-one-Ω :
    (t : type-trunc one-𝕋 (a ＝ a)) → is-contr (t ＝ t)
  is-contr-Ω-trunc-one-Ω =
    function-dependent-universal-property-trunc
      ( λ t → truncated-type-Prop zero-𝕋 (is-contr-Prop (t ＝ t)))
      ( is-contr-Ω-unit-trunc-one-Ω)

  is-proof-irrelevant-Id-trunc-one-Ω :
    (t t' : type-trunc one-𝕋 (a ＝ a)) → t ＝ t' → is-contr (t ＝ t')
  is-proof-irrelevant-Id-trunc-one-Ω t .t refl = is-contr-Ω-trunc-one-Ω t

  is-set-trunc-one-Ω : is-set (type-trunc one-𝕋 (a ＝ a))
  is-set-trunc-one-Ω t t' =
    is-prop-is-proof-irrelevant (is-proof-irrelevant-Id-trunc-one-Ω t t')

  is-0-connected-trunc-two-is-0-connected :
    is-0-connected X → is-0-connected (type-trunc two-𝕋 X)
  is-0-connected-trunc-two-is-0-connected H =
    is-0-connected-mere-eq
      ( unit-trunc a)
      ( function-dependent-universal-property-trunc
        ( λ t → truncated-type-Prop one-𝕋 (mere-eq-Prop (unit-trunc a) t))
        ( λ x →
          map-trunc-Prop (ap unit-trunc) (mere-eq-is-0-connected H a x)))

  is-1-type-trunc-two-is-0-connected-Ω² :
    is-0-connected X → is-1-type (type-trunc two-𝕋 X)
  is-1-type-trunc-two-is-0-connected-Ω² H =
    is-trunc-succ-is-trunc-Id-is-0-connected zero-𝕋
      ( unit-trunc a)
      ( is-0-connected-trunc-two-is-0-connected H)
      ( is-trunc-equiv' zero-𝕋
        ( type-trunc one-𝕋 (a ＝ a))
        ( effectiveness-trunc one-𝕋 a a)
        ( is-set-trunc-one-Ω))
```

### If the 2-truncation of a type is a 1-type, then it is the 1-truncation

```agda
module _
  {l : Level} {X : UU l} (H : is-1-type (type-trunc two-𝕋 X))
  where

  map-trunc-one-trunc-two : type-trunc two-𝕋 X → type-trunc one-𝕋 X
  map-trunc-one-trunc-two =
    map-universal-property-trunc
      ( truncated-type-succ-Truncated-Type one-𝕋 (trunc one-𝕋 X))
      ( unit-trunc)

  map-inv-trunc-one-trunc-two : type-trunc one-𝕋 X → type-trunc two-𝕋 X
  map-inv-trunc-one-trunc-two =
    map-universal-property-trunc (type-trunc two-𝕋 X , H) unit-trunc

  is-section-map-inv-trunc-one-trunc-two :
    (t : type-trunc one-𝕋 X) →
    map-trunc-one-trunc-two (map-inv-trunc-one-trunc-two t) ＝ t
  is-section-map-inv-trunc-one-trunc-two =
    function-dependent-universal-property-trunc
      ( λ t →
        Id-Truncated-Type'
          ( trunc one-𝕋 X)
          ( map-trunc-one-trunc-two (map-inv-trunc-one-trunc-two t))
          ( t))
      ( λ x →
        ( ap
          ( map-trunc-one-trunc-two)
          ( triangle-universal-property-trunc
            ( type-trunc two-𝕋 X , H)
            ( unit-trunc)
            ( x))) ∙
        ( triangle-universal-property-trunc
          ( truncated-type-succ-Truncated-Type one-𝕋 (trunc one-𝕋 X))
          ( unit-trunc)
          ( x)))

  is-retraction-map-inv-trunc-one-trunc-two :
    (t : type-trunc two-𝕋 X) →
    map-inv-trunc-one-trunc-two (map-trunc-one-trunc-two t) ＝ t
  is-retraction-map-inv-trunc-one-trunc-two =
    function-dependent-universal-property-trunc
      ( λ t →
        Id-Truncated-Type'
          ( trunc two-𝕋 X)
          ( map-inv-trunc-one-trunc-two (map-trunc-one-trunc-two t))
          ( t))
      ( λ x →
        ( ap
          ( map-inv-trunc-one-trunc-two)
          ( triangle-universal-property-trunc
            ( truncated-type-succ-Truncated-Type one-𝕋 (trunc one-𝕋 X))
            ( unit-trunc)
            ( x))) ∙
        ( triangle-universal-property-trunc
          ( type-trunc two-𝕋 X , H)
          ( unit-trunc)
          ( x)))

  equiv-trunc-one-trunc-two-is-1-type-trunc-two :
    type-trunc two-𝕋 X ≃ type-trunc one-𝕋 X
  pr1 equiv-trunc-one-trunc-two-is-1-type-trunc-two = map-trunc-one-trunc-two
  pr2 equiv-trunc-one-trunc-two-is-1-type-trunc-two =
    is-equiv-is-invertible
      ( map-inv-trunc-one-trunc-two)
      ( is-section-map-inv-trunc-one-trunc-two)
      ( is-retraction-map-inv-trunc-one-trunc-two)

  is-2-connected-map-unit-trunc-one-is-1-type-trunc-two :
    is-connected-map two-𝕋 (unit-trunc {k = one-𝕋} {A = X})
  is-2-connected-map-unit-trunc-one-is-1-type-trunc-two =
    is-connected-map-left-map-triangle
      ( unit-trunc)
      ( map-trunc-one-trunc-two)
      ( unit-trunc)
      ( inv-htpy
        ( triangle-universal-property-trunc
          ( truncated-type-succ-Truncated-Type one-𝕋 (trunc one-𝕋 X))
          ( unit-trunc)))
      ( is-connected-map-unit-trunc two-𝕋)
      ( is-connected-map-equiv equiv-trunc-one-trunc-two-is-1-type-trunc-two)
```
