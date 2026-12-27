# Types local at suspensions of maps

```agda
module synthetic-homotopy-theory.types-local-at-suspensions-of-maps where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-identifications
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.precomposition-functions
open import foundation.universe-levels

open import orthogonal-factorization-systems.types-local-at-maps

open import synthetic-homotopy-theory.functoriality-suspensions
open import synthetic-homotopy-theory.suspension-structures
open import synthetic-homotopy-theory.suspensions-of-types
open import synthetic-homotopy-theory.universal-property-suspensions
```

</details>

## Idea

Let `f : A → B` be a map. A type `Z` whose
[identity types](foundation-core.identity-types.md) are
[`f`-local](orthogonal-factorization-systems.types-local-at-maps.md) is local at
the [suspension](synthetic-homotopy-theory.functoriality-suspensions.md) of
`f`. Indeed, a map `suspension B → Z` is a
[suspension structure](synthetic-homotopy-theory.suspension-structures.md)
`(N , S , h)` with `h : B → N ＝ S`, and precomposition by the suspension of `f`
sends it to `(N , S , h ∘ f)`.

## Definitions

### Precomposition of suspension structures

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} (f : A → B) (Z : UU l3)
  where

  precomp-suspension-structure :
    suspension-structure B Z → suspension-structure A Z
  precomp-suspension-structure = tot (λ N → tot (λ S → precomp f (N ＝ S)))
```

## Properties

### Precomposition by the suspension of a map is precomposition of suspension structures

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} (f : A → B) (Z : UU l3)
  where

  htpy-suspension-structure-ev-suspension-precomp-map-suspension :
    (g : suspension B → Z) →
    htpy-suspension-structure
      ( ev-suspension
        ( suspension-structure-suspension A)
        ( Z)
        ( g ∘ map-suspension f))
      ( precomp-suspension-structure f Z
        ( ev-suspension (suspension-structure-suspension B) Z g))
  pr1 (htpy-suspension-structure-ev-suspension-precomp-map-suspension g) =
    ap g (compute-north-map-suspension f)
  pr1 (pr2 (htpy-suspension-structure-ev-suspension-precomp-map-suspension g)) =
    ap g (compute-south-map-suspension f)
  pr2 (pr2 (htpy-suspension-structure-ev-suspension-precomp-map-suspension g))
    a =
    ( ap
      ( _∙ ap g (compute-south-map-suspension f))
      ( ap-comp g (map-suspension f) (meridian-suspension a))) ∙
    ( map-coherence-square-identifications g
      ( compute-north-map-suspension f)
      ( ap (map-suspension f) (meridian-suspension a))
      ( meridian-suspension (f a))
      ( compute-south-map-suspension f)
      ( compute-meridian-map-suspension f a))

  coherence-square-ev-suspension-precomp-map-suspension :
    ev-suspension (suspension-structure-suspension A) Z ∘
    precomp (map-suspension f) Z ~
    precomp-suspension-structure f Z ∘
    ev-suspension (suspension-structure-suspension B) Z
  coherence-square-ev-suspension-precomp-map-suspension g =
    eq-htpy-suspension-structure
      ( htpy-suspension-structure-ev-suspension-precomp-map-suspension g)
```

### A type with `f`-local identity types is local at the suspension of `f`

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} (f : A → B) (Z : UU l3)
  where

  is-local-map-suspension-is-local-Id :
    ((x y : Z) → is-local f (x ＝ y)) → is-local (map-suspension f) Z
  is-local-map-suspension-is-local-Id H =
    is-equiv-right-factor
      ( ev-suspension (suspension-structure-suspension A) Z)
      ( precomp (map-suspension f) Z)
      ( up-suspension Z)
      ( is-equiv-htpy
        ( precomp-suspension-structure f Z ∘
          ev-suspension (suspension-structure-suspension B) Z)
        ( coherence-square-ev-suspension-precomp-map-suspension f Z)
        ( is-equiv-comp
          ( precomp-suspension-structure f Z)
          ( ev-suspension (suspension-structure-suspension B) Z)
          ( up-suspension Z)
          ( is-equiv-tot-is-fiberwise-equiv
            ( λ N → is-equiv-tot-is-fiberwise-equiv (H N)))))
```
