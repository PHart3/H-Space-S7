# Loop spaces of standard pullbacks

```agda
module synthetic-homotopy-theory.loop-spaces-standard-pullbacks where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.identity-types
open import foundation.standard-pullbacks
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types
open import structured-types.standard-pullbacks-pointed-maps

open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
```

</details>

## Idea

The [loop space](synthetic-homotopy-theory.loop-spaces.md) of the
[standard pullback](structured-types.standard-pullbacks-pointed-maps.md) of two
[pointed maps](structured-types.pointed-maps.md) `f : A →∗ X` and `g : B →∗ X`
is the [standard pullback](foundation.standard-pullbacks.md) of `Ω f` and
`Ω g`. The equivalence sends a loop `ω` to the loops `u := ap pr1 ω` in `A` and
`v := ap (pr1 ∘ pr2) ω` in `B`, and an identification `Ω f u ＝ Ω g v`.

## Definitions

### The coherence of a loop in a standard pullback as an identification of transported loops

```agda
module _
  {l : Level} {X : UU l}
  where

  equiv-eq-tr-type-Ω-coherence-Eq-standard-pullback :
    {x y z : X} (α : y ＝ x) (β : z ＝ x) (u : y ＝ y) (v : z ＝ z) →
    (u ∙ (α ∙ inv β) ＝ (α ∙ inv β) ∙ v) ≃ (tr-type-Ω α u ＝ tr-type-Ω β v)
  equiv-eq-tr-type-Ω-coherence-Eq-standard-pullback refl refl u v =
    equiv-concat (inv right-unit) v
```

### The map from loops in a standard pullback to the standard pullback of loop spaces

```agda
module _
  {l1 l2 l3 : Level}
  {A : Pointed-Type l1} {B : Pointed-Type l2} {X : Pointed-Type l3}
  (f : A →∗ X) (g : B →∗ X)
  where

  map-Ω-standard-pullback-pointed-map :
    type-Ω (standard-pullback-pointed-map f g) →
    standard-pullback (map-Ω f) (map-Ω g)
  map-Ω-standard-pullback-pointed-map =
    ( tot
      ( λ u →
        tot
          ( λ v →
            map-equiv
              ( equiv-eq-tr-type-Ω-coherence-Eq-standard-pullback
                ( preserves-point-pointed-map f)
                ( preserves-point-pointed-map g)
                ( ap (map-pointed-map f) u)
                ( ap (map-pointed-map g) v))))) ∘
    ( Eq-eq-standard-pullback
      ( map-pointed-map f)
      ( map-pointed-map g)
      ( point-standard-pullback-pointed-map f g)
      ( point-standard-pullback-pointed-map f g))
```

## Properties

### The map from loops in a standard pullback to the standard pullback of loop spaces is an equivalence

```agda
module _
  {l1 l2 l3 : Level}
  {A : Pointed-Type l1} {B : Pointed-Type l2} {X : Pointed-Type l3}
  (f : A →∗ X) (g : B →∗ X)
  where

  is-equiv-map-Ω-standard-pullback-pointed-map :
    is-equiv (map-Ω-standard-pullback-pointed-map f g)
  is-equiv-map-Ω-standard-pullback-pointed-map =
    is-equiv-comp _ _
      ( is-equiv-Eq-eq-standard-pullback
        ( map-pointed-map f)
        ( map-pointed-map g)
        ( point-standard-pullback-pointed-map f g)
        ( point-standard-pullback-pointed-map f g))
      ( is-equiv-tot-is-fiberwise-equiv
        ( λ u →
          is-equiv-tot-is-fiberwise-equiv
            ( λ v →
              is-equiv-map-equiv
                ( equiv-eq-tr-type-Ω-coherence-Eq-standard-pullback
                  ( preserves-point-pointed-map f)
                  ( preserves-point-pointed-map g)
                  ( ap (map-pointed-map f) u)
                  ( ap (map-pointed-map g) v)))))

  compute-vertical-map-Ω-standard-pullback-pointed-map :
    (ω : type-Ω (standard-pullback-pointed-map f g)) →
    vertical-map-standard-pullback (map-Ω-standard-pullback-pointed-map f g ω) ＝
    ap vertical-map-standard-pullback ω
  compute-vertical-map-Ω-standard-pullback-pointed-map =
    compute-vertical-map-Eq-eq-standard-pullback
      ( map-pointed-map f)
      ( map-pointed-map g)
      ( point-standard-pullback-pointed-map f g)
      ( point-standard-pullback-pointed-map f g)

  compute-horizontal-map-Ω-standard-pullback-pointed-map :
    (ω : type-Ω (standard-pullback-pointed-map f g)) →
    horizontal-map-standard-pullback
      ( map-Ω-standard-pullback-pointed-map f g ω) ＝
    ap horizontal-map-standard-pullback ω
  compute-horizontal-map-Ω-standard-pullback-pointed-map =
    compute-horizontal-map-Eq-eq-standard-pullback
      ( map-pointed-map f)
      ( map-pointed-map g)
      ( point-standard-pullback-pointed-map f g)
      ( point-standard-pullback-pointed-map f g)
```
