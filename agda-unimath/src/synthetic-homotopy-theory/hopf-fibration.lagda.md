# The Hopf fibration

```agda
module synthetic-homotopy-theory.hopf-fibration where
```

<details><summary>Imports</summary>

```agda
open import foundation.1-types
open import foundation.contractible-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.propositions
open import foundation.subuniverse-of-truncated-types
open import foundation.truncated-maps
open import foundation.truncation-levels
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.universe-levels

open import structured-types.pointed-equivalences

open import synthetic-homotopy-theory.cayley-dickson-imaginaroid-0-sphere
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.hopf-construction
open import synthetic-homotopy-theory.joins-of-spheres
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.suspensions-of-types
```

</details>

## Idea

The {{#concept "Hopf fibration" WD="Hopf fibration" WDID=Q1627597 Agda=hopf-fibration}}
is the type family over the [2-sphere](synthetic-homotopy-theory.spheres.md)
obtained by applying the
[Hopf construction](synthetic-homotopy-theory.hopf-construction.md) to the
[multiplication of the circle](synthetic-homotopy-theory.multiplication-circle.md).
Its fibers are circles and its total space is the join `S¹ * S¹`, which is the
3-sphere. The projection of the total space gives the
{{#concept "Hopf map" Agda=hopf-map}} `S³ → S²`.

## Definitions

### Multiplication by a point of the 1-sphere is an equivalence

The [multiplication of the 1-sphere](synthetic-homotopy-theory.cayley-dickson-imaginaroid-0-sphere.md)
is the multiplication of the circle, transported along the equivalence
`𝕊¹ ≃ S¹`.

```agda
is-equiv-mul-sphere-1 : (x : sphere 1) → is-equiv (mul-sphere-1 x)
is-equiv-mul-sphere-1 x =
  is-equiv-comp
    ( map-equiv equiv-sphere-1-circle)
    ( mul-𝕊¹ (map-inv-equiv equiv-sphere-1-circle x) ∘
      map-inv-equiv equiv-sphere-1-circle)
    ( is-equiv-comp
      ( mul-𝕊¹ (map-inv-equiv equiv-sphere-1-circle x))
      ( map-inv-equiv equiv-sphere-1-circle)
      ( is-equiv-map-inv-equiv equiv-sphere-1-circle)
      ( is-equiv-mul-𝕊¹ (map-inv-equiv equiv-sphere-1-circle x)))
    ( is-equiv-map-equiv equiv-sphere-1-circle)

is-equiv-mul-sphere-1' : (y : sphere 1) → is-equiv (λ x → mul-sphere-1 x y)
is-equiv-mul-sphere-1' y =
  is-equiv-comp
    ( map-equiv equiv-sphere-1-circle)
    ( ( λ t → mul-𝕊¹ t (map-inv-equiv equiv-sphere-1-circle y)) ∘
      ( map-inv-equiv equiv-sphere-1-circle))
    ( is-equiv-comp
      ( λ t → mul-𝕊¹ t (map-inv-equiv equiv-sphere-1-circle y))
      ( map-inv-equiv equiv-sphere-1-circle)
      ( is-equiv-map-inv-equiv equiv-sphere-1-circle)
      ( is-equiv-mul-𝕊¹' (map-inv-equiv equiv-sphere-1-circle y)))
    ( is-equiv-map-equiv equiv-sphere-1-circle)
```

### The Hopf fibration

```agda
hopf-fibration : sphere 2 → UU lzero
hopf-fibration = family-hopf-construction mul-sphere-1 is-equiv-mul-sphere-1

compute-total-space-hopf-fibration : sphere 3 ≃ Σ (sphere 2) hopf-fibration
compute-total-space-hopf-fibration =
  ( compute-total-space-hopf-construction
    ( mul-sphere-1)
    ( is-equiv-mul-sphere-1)
    ( is-equiv-mul-sphere-1')) ∘e
  ( equiv-pointed-equiv pointed-equiv-sphere-3-join-sphere-1)
```

### The Hopf map

```agda
hopf-map : sphere 3 → sphere 2
hopf-map = pr1 ∘ map-equiv compute-total-space-hopf-fibration
```

## Properties

### The fibers of the Hopf fibration over the poles are circles

```agda
compute-north-hopf-fibration : hopf-fibration (north-sphere 2) ≃ 𝕊¹
compute-north-hopf-fibration =
  ( inv-equiv equiv-sphere-1-circle) ∘e
  ( compute-north-family-hopf-construction mul-sphere-1 is-equiv-mul-sphere-1)

compute-south-hopf-fibration : hopf-fibration (south-sphere 2) ≃ 𝕊¹
compute-south-hopf-fibration =
  ( inv-equiv equiv-sphere-1-circle) ∘e
  ( compute-south-family-hopf-construction mul-sphere-1 is-equiv-mul-sphere-1)
```

### The fibers of the Hopf fibration are 1-types

```agda
abstract
  is-1-type-hopf-fibration : (y : sphere 2) → is-1-type (hopf-fibration y)
  is-1-type-hopf-fibration =
    dependent-cogap-suspension
      ( λ y → is-1-type (hopf-fibration y))
      ( ( is-1-type-equiv 𝕊¹ compute-north-hopf-fibration is-1-type-𝕊¹) ,
        ( is-1-type-equiv 𝕊¹ compute-south-hopf-fibration is-1-type-𝕊¹) ,
        ( λ x → eq-is-prop (is-property-is-trunc one-𝕋 _)))
```

### The fibers of the Hopf map are the fibers of the Hopf fibration

```agda
compute-fiber-hopf-map : (y : sphere 2) → fiber hopf-map y ≃ hopf-fibration y
compute-fiber-hopf-map y =
  ( equiv-fiber-pr1 hopf-fibration y) ∘e
  ( right-unit-law-Σ-is-contr
    ( λ t →
      is-contr-map-is-equiv
        ( is-equiv-map-equiv compute-total-space-hopf-fibration)
        ( pr1 t))) ∘e
  ( compute-fiber-comp pr1 (map-equiv compute-total-space-hopf-fibration) y)

is-1-truncated-map-hopf-map : is-trunc-map one-𝕋 hopf-map
is-1-truncated-map-hopf-map y =
  is-1-type-equiv
    ( hopf-fibration y)
    ( compute-fiber-hopf-map y)
    ( is-1-type-hopf-fibration y)
```
