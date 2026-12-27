# Truncated suspensions of loop spaces

```agda
module synthetic-homotopy-theory.truncated-suspensions-loop-spaces where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import structured-types.pointed-equivalences
open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types
open import structured-types.precomposition-pointed-maps
open import structured-types.truncations-pointed-types

open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.looping-pointed-maps
open import synthetic-homotopy-theory.pointed-maps-connected-types
open import synthetic-homotopy-theory.suspension-loop-space-adjunction
open import synthetic-homotopy-theory.suspensions-of-pointed-types
open import synthetic-homotopy-theory.universal-property-suspensions-of-pointed-types
```

</details>

## Idea

Let `T` be a [pointed](structured-types.pointed-types.md)
[0-connected](foundation.0-connected-types.md) `(k+3)`-truncated type whose
[loop space](synthetic-homotopy-theory.loop-spaces.md) is 0-connected and
`(k+1)`-connected, and let `ξ : X ≃∗ Ω T` be a
[pointed equivalence](structured-types.pointed-equivalences.md). Then `T` is
the `(k+3)`-truncation of the
[suspension](synthetic-homotopy-theory.suspensions-of-pointed-types.md) of `X`:
the pointed map

```text
  ‖Σ X‖ₖ₊₃ →∗ T
```

that corresponds to `ξ` under the
[suspension-loop space adjunction](synthetic-homotopy-theory.suspension-loop-space-adjunction.md)
is an equivalence. Consequently `Ω ‖Σ X‖ₖ₊₃ ≃∗ X`.

Indeed, for every pointed `(k+3)`-truncated type `B`, precomposition by this
map is identified with the composite

```text
  (T →∗ B) → (Ω T →∗ Ω B) → (X →∗ Ω B) ≃ (‖Σ X‖ₖ₊₃ →∗ B)
```

of the action on loop spaces, which is an equivalence by the
[pointed mapping theorem](synthetic-homotopy-theory.looping-pointed-maps.md),
and precomposition by `ξ`.

## Definitions

```agda
module _
  {l1 l2 : Level} (k : 𝕋) (X : Pointed-Type l1) (T : Pointed-Type l2)
  (ξ : X ≃∗ Ω T)
  (K : is-trunc (succ-𝕋 (succ-𝕋 (succ-𝕋 k))) (type-Pointed-Type T))
  where

  pointed-map-suspension-delooping : suspension-Pointed-Type X →∗ T
  pointed-map-suspension-delooping =
    map-inv-is-equiv
      ( is-equiv-transpose-suspension-loop-adjunction X T)
      ( pointed-map-pointed-equiv ξ)

  pointed-map-trunc-suspension-delooping :
    trunc-Pointed-Type
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
      ( suspension-Pointed-Type X) →∗
    T
  pointed-map-trunc-suspension-delooping =
    map-inv-equiv
      ( equiv-precomp-unit-pointed-map-trunc-Pointed-Type
        ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
        ( suspension-Pointed-Type X)
        ( T)
        ( K))
      ( pointed-map-suspension-delooping)
```

## Properties

### Precomposition by the map from the truncated suspension

```agda
module _
  {l1 l2 : Level} (k : 𝕋) (X : Pointed-Type l1) (T : Pointed-Type l2)
  (ξ : X ≃∗ Ω T)
  (K : is-trunc (succ-𝕋 (succ-𝕋 (succ-𝕋 k))) (type-Pointed-Type T))
  {l3 : Level} (B : Pointed-Type l3)
  where

  eq-transpose-precomp-pointed-map-trunc-suspension-delooping :
    (f : T →∗ B) →
    transpose-suspension-loop-adjunction X B
      ( ( f ∘∗ pointed-map-trunc-suspension-delooping k X T ξ K) ∘∗
        ( unit-pointed-map-trunc-Pointed-Type
          ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
          ( suspension-Pointed-Type X))) ＝
    pointed-map-Ω f ∘∗ pointed-map-pointed-equiv ξ
  eq-transpose-precomp-pointed-map-trunc-suspension-delooping f =
    ( ap
      ( transpose-suspension-loop-adjunction X B)
      ( ( eq-pointed-htpy _ _
          ( associative-comp-pointed-map f
            ( pointed-map-trunc-suspension-delooping k X T ξ K)
            ( unit-pointed-map-trunc-Pointed-Type
              ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
              ( suspension-Pointed-Type X)))) ∙
        ( ap
          ( f ∘∗_)
          ( is-section-map-inv-equiv
            ( equiv-precomp-unit-pointed-map-trunc-Pointed-Type
              ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
              ( suspension-Pointed-Type X)
              ( T)
              ( K))
            ( pointed-map-suspension-delooping k X T ξ K))))) ∙
    ( naturality-codomain-transpose-suspension-loop-adjunction X f
      ( pointed-map-suspension-delooping k X T ξ K)) ∙
    ( ap
      ( pointed-map-Ω f ∘∗_)
      ( is-section-map-inv-is-equiv
        ( is-equiv-transpose-suspension-loop-adjunction X T)
        ( pointed-map-pointed-equiv ξ)))

module _
  {l1 l2 : Level} (k : 𝕋) (X : Pointed-Type l1) (T : Pointed-Type l2)
  (ξ : X ≃∗ Ω T)
  (H : is-0-connected (type-Pointed-Type T))
  (H' : is-0-connected (type-Ω T))
  (H'' : is-connected (succ-𝕋 k) (type-Ω T))
  (K : is-trunc (succ-𝕋 (succ-𝕋 (succ-𝕋 k))) (type-Pointed-Type T))
  {l3 : Level} (B : Pointed-Type l3)
  (L : is-trunc (succ-𝕋 (succ-𝕋 (succ-𝕋 k))) (type-Pointed-Type B))
  where

  abstract
    is-equiv-precomp-pointed-map-trunc-suspension-delooping :
      is-equiv
        ( precomp-pointed-map
          ( pointed-map-trunc-suspension-delooping k X T ξ K)
          ( B))
    is-equiv-precomp-pointed-map-trunc-suspension-delooping =
      is-equiv-right-factor
        ( ( transpose-suspension-loop-adjunction X B) ∘
          ( precomp-pointed-map
            ( unit-pointed-map-trunc-Pointed-Type
              ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
              ( suspension-Pointed-Type X))
            ( B)))
        ( precomp-pointed-map
          ( pointed-map-trunc-suspension-delooping k X T ξ K)
          ( B))
        ( is-equiv-comp _ _
          ( is-equiv-precomp-unit-pointed-map-trunc-Pointed-Type
            ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
            ( suspension-Pointed-Type X)
            ( B)
            ( L))
          ( is-equiv-transpose-suspension-loop-adjunction X B))
        ( is-equiv-htpy
          ( precomp-pointed-map (pointed-map-pointed-equiv ξ) (Ω B) ∘
            pointed-map-Ω)
          ( eq-transpose-precomp-pointed-map-trunc-suspension-delooping
            k X T ξ K B)
          ( is-equiv-comp _ _
            ( is-equiv-pointed-map-Ω-is-0-connected T B H H'
              ( is-set-pointed-map-is-connected-is-trunc k (Ω T) (Ω B) H''
                ( L _ _)))
            ( universal-property-pointed-equiv-is-pointed-equiv
              ( pointed-map-pointed-equiv ξ)
              ( is-pointed-equiv-pointed-equiv ξ)
              ( Ω B))))
```

### The map from the truncated suspension to the delooping is an equivalence

```agda
module _
  {l1 l2 : Level} (k : 𝕋) (X : Pointed-Type l1) (T : Pointed-Type l2)
  (ξ : X ≃∗ Ω T)
  (H : is-0-connected (type-Pointed-Type T))
  (H' : is-0-connected (type-Ω T))
  (H'' : is-connected (succ-𝕋 k) (type-Ω T))
  (K : is-trunc (succ-𝕋 (succ-𝕋 (succ-𝕋 k))) (type-Pointed-Type T))
  where

  abstract
    is-pointed-equiv-pointed-map-trunc-suspension-delooping :
      is-pointed-equiv (pointed-map-trunc-suspension-delooping k X T ξ K)
    is-pointed-equiv-pointed-map-trunc-suspension-delooping =
      is-pointed-equiv-is-equiv-precomp-pointed-map
        ( pointed-map-trunc-suspension-delooping k X T ξ K)
        ( is-equiv-precomp-pointed-map-trunc-suspension-delooping
          k X T ξ H H' H'' K
          ( trunc-Pointed-Type
            ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
            ( suspension-Pointed-Type X))
          ( is-trunc-type-trunc))
        ( is-equiv-precomp-pointed-map-trunc-suspension-delooping
          k X T ξ H H' H'' K T K)

  pointed-equiv-trunc-suspension-delooping :
    trunc-Pointed-Type
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
      ( suspension-Pointed-Type X) ≃∗
    T
  pr1 (pr1 pointed-equiv-trunc-suspension-delooping) =
    map-pointed-map (pointed-map-trunc-suspension-delooping k X T ξ K)
  pr2 (pr1 pointed-equiv-trunc-suspension-delooping) =
    is-pointed-equiv-pointed-map-trunc-suspension-delooping
  pr2 pointed-equiv-trunc-suspension-delooping =
    preserves-point-pointed-map
      ( pointed-map-trunc-suspension-delooping k X T ξ K)

  pointed-equiv-Ω-trunc-suspension-delooping :
    Ω
      ( trunc-Pointed-Type
        ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
        ( suspension-Pointed-Type X)) ≃∗
    X
  pointed-equiv-Ω-trunc-suspension-delooping =
    comp-pointed-equiv
      ( inv-pointed-equiv ξ)
      ( pointed-equiv-Ω-pointed-equiv pointed-equiv-trunc-suspension-delooping)
```
