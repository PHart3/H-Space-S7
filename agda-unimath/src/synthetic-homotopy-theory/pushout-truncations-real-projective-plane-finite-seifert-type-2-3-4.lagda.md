# The pushout of the truncations of the real projective plane and the finite Seifert type `M(2 , 3 , 4)`

```agda
module synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda

open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-maps
open import foundation.connected-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.families-of-equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.functoriality-fibers-of-maps
open import foundation.functoriality-truncation
open import foundation.identity-types
open import foundation.span-diagrams
open import foundation.truncated-maps-on-connected-types
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import synthetic-homotopy-theory.2-truncation-finite-seifert-type-2-2-4
open import synthetic-homotopy-theory.2-truncation-real-projective-plane
open import synthetic-homotopy-theory.circle-bundle-real-projective-plane
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.descent-pushouts
open import synthetic-homotopy-theory.equifibered-span-diagrams
open import synthetic-homotopy-theory.equivalences-equifibered-span-diagrams
open import synthetic-homotopy-theory.families-of-fibers-over-pushouts
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.types-with-0-connected-double-loop-spaces
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider the
[circle bundle](synthetic-homotopy-theory.circle-bundle-real-projective-plane.md)
`q : M(2 , 2 , 4) → ℝP²` and the
[three-sheeted cover](synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4.md)
`p : M(2 , 2 , 4) → M(2 , 3 , 4)`. Since the
[2-truncation of `M(2 , 2 , 4)` is a 1-type](synthetic-homotopy-theory.2-truncation-finite-seifert-type-2-2-4.md),
these maps induce a span of [truncations](foundation.truncations.md), of which
we take the [pushout](synthetic-homotopy-theory.pushouts.md)

```text
                      ‖p‖₁
    ‖M(2 , 2 , 4)‖₁ -------> ‖M(2 , 3 , 4)‖₁
           |                        |
      ‖q‖₂ |                        |
           ∨                      ⌜ ∨
        ‖ℝP²‖₂ -------------------> P.
                       ι
```

The units of the truncations form a morphism from the span of `q` and `p` to
this span. Both of its squares are pullbacks, because `q` is a 1-truncated map
and `p` is a 0-truncated map
([see](foundation.truncated-maps-on-connected-types.md)). Therefore the
[fibers](foundation-core.fibers-of-maps.md) of the three units
[glue](synthetic-homotopy-theory.families-of-fibers-over-pushouts.md) to a type
family `A` over `P`, whose total space is the
[pushout of `q` and `p`](synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4.md).
The restriction of `A` along `ι` is the family of fibers of the unit of the
[2-truncation of the real projective plane](synthetic-homotopy-theory.2-truncation-real-projective-plane.md).
In particular, the fiber of `A` at the base point of `P` is the
[3-sphere](synthetic-homotopy-theory.spheres.md).

## Definitions

### The span of truncations

```agda
map-trunc-circle-bundle-real-projective-plane :
  type-trunc one-𝕋 finite-Seifert-type-2-2-4 → trunc-2-real-projective-plane
map-trunc-circle-bundle-real-projective-plane =
  map-trunc two-𝕋 map-circle-bundle-real-projective-plane ∘
  map-inv-trunc-one-trunc-two is-1-type-trunc-two-finite-Seifert-type-2-2-4

map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  type-trunc one-𝕋 finite-Seifert-type-2-2-4 →
  type-trunc one-𝕋 finite-Seifert-type-2-3-4
map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  map-trunc one-𝕋 map-three-sheeted-cover-finite-Seifert-type-2-3-4

coherence-square-unit-trunc-map-circle-bundle-real-projective-plane :
  coherence-square-maps
    ( map-circle-bundle-real-projective-plane)
    ( unit-trunc)
    ( unit-trunc)
    ( map-trunc-circle-bundle-real-projective-plane)
coherence-square-unit-trunc-map-circle-bundle-real-projective-plane x =
  ( ap
    ( map-trunc two-𝕋 map-circle-bundle-real-projective-plane)
    ( triangle-universal-property-trunc
      ( type-trunc two-𝕋 finite-Seifert-type-2-2-4 ,
        is-1-type-trunc-two-finite-Seifert-type-2-2-4)
      ( unit-trunc)
      ( x))) ∙
  ( naturality-unit-trunc two-𝕋 map-circle-bundle-real-projective-plane x)

coherence-square-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  coherence-square-maps
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( unit-trunc)
    ( unit-trunc)
    ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)
coherence-square-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  naturality-unit-trunc one-𝕋 map-three-sheeted-cover-finite-Seifert-type-2-3-4
```

### The pushout of the truncations

```agda
pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 : UU lzero
pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  pushout
    ( map-trunc-circle-bundle-real-projective-plane)
    ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)

inl-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  trunc-2-real-projective-plane →
  pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
inl-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  inl-pushout
    ( map-trunc-circle-bundle-real-projective-plane)
    ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)

point-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
point-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  inl-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( point-trunc-2-real-projective-plane)
```

### The squares of units of truncations are pullbacks

```agda
abstract
  is-fiberwise-equiv-map-fiber-unit-trunc-map-circle-bundle-real-projective-plane :
    is-fiberwise-equiv
      ( map-fiber-vertical-map-cone
        ( map-trunc-circle-bundle-real-projective-plane)
        ( unit-trunc)
        ( unit-trunc ,
          map-circle-bundle-real-projective-plane ,
          coherence-square-unit-trunc-map-circle-bundle-real-projective-plane))
  is-fiberwise-equiv-map-fiber-unit-trunc-map-circle-bundle-real-projective-plane =
    is-fiberwise-equiv-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone
      ( one-𝕋)
      ( map-trunc-circle-bundle-real-projective-plane)
      ( unit-trunc)
      ( unit-trunc ,
        map-circle-bundle-real-projective-plane ,
        coherence-square-unit-trunc-map-circle-bundle-real-projective-plane)
      ( is-trunc-succ-is-trunc one-𝕋 is-trunc-type-trunc)
      ( is-trunc-type-trunc)
      ( is-1-truncated-map-map-circle-bundle-real-projective-plane)
      ( is-2-connected-map-unit-trunc-one-is-1-type-trunc-two
        ( is-1-type-trunc-two-finite-Seifert-type-2-2-4))
      ( is-connected-map-unit-trunc two-𝕋)

  is-fiberwise-equiv-map-fiber-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    is-fiberwise-equiv
      ( map-fiber-vertical-map-cone
        ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( unit-trunc)
        ( unit-trunc ,
          map-three-sheeted-cover-finite-Seifert-type-2-3-4 ,
          coherence-square-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4))
  is-fiberwise-equiv-map-fiber-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    is-fiberwise-equiv-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone
      ( zero-𝕋)
      ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( unit-trunc)
      ( unit-trunc ,
        map-three-sheeted-cover-finite-Seifert-type-2-3-4 ,
        coherence-square-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-trunc-type-trunc)
      ( is-trunc-type-trunc)
      ( is-0-map-map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-connected-map-unit-trunc one-𝕋)
      ( is-connected-map-unit-trunc one-𝕋)
```

### The family of fibers over the pushout of the truncations

```agda
equifibered-span-diagram-fiber-unit-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  equifibered-span-diagram
    ( make-span-diagram
      ( map-trunc-circle-bundle-real-projective-plane)
      ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( lzero)
    ( lzero)
    ( lzero)
equifibered-span-diagram-fiber-unit-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  equifibered-span-diagram-fiber-hom-span
    ( map-trunc-circle-bundle-real-projective-plane)
    ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-circle-bundle-real-projective-plane)
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( unit-trunc)
    ( unit-trunc)
    ( unit-trunc)
    ( coherence-square-unit-trunc-map-circle-bundle-real-projective-plane)
    ( coherence-square-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( is-fiberwise-equiv-map-fiber-unit-trunc-map-circle-bundle-real-projective-plane)
    ( is-fiberwise-equiv-map-fiber-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4)

family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 → UU lzero
family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  family-cocone-equifibered-span-diagram
    ( up-pushout
      ( map-trunc-circle-bundle-real-projective-plane)
      ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( equifibered-span-diagram-fiber-unit-trunc-real-projective-plane-finite-Seifert-type-2-3-4)

equiv-equifibered-span-diagram-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  equiv-equifibered-span-diagram
    ( equifibered-span-diagram-fiber-unit-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equifibered-span-diagram-family-cocone-span-diagram
      ( cocone-pushout
        ( map-trunc-circle-bundle-real-projective-plane)
        ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
equiv-equifibered-span-diagram-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  equiv-family-cocone-equifibered-span-diagram
    ( up-pushout
      ( map-trunc-circle-bundle-real-projective-plane)
      ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( equifibered-span-diagram-fiber-unit-trunc-real-projective-plane-finite-Seifert-type-2-3-4)

total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  UU lzero
total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  Σ ( pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
```

### The restriction of the family of fibers to the 2-truncation of the real projective plane

```agda
equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  (x : trunc-2-real-projective-plane) →
  family-fiber-unit-trunc-2-real-projective-plane x ≃
  family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( inl-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 x)
equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  left-equiv-equiv-equifibered-span-diagram
    ( equifibered-span-diagram-fiber-unit-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equifibered-span-diagram-family-cocone-span-diagram
      ( cocone-pushout
        ( map-trunc-circle-bundle-real-projective-plane)
        ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
    ( equiv-equifibered-span-diagram-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)

map-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  (x : trunc-2-real-projective-plane) →
  family-fiber-unit-trunc-2-real-projective-plane x →
  family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( inl-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 x)
map-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
  x =
  map-equiv
    ( equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
      ( x))
```

### The map from the total space over the 2-truncation of the real projective plane

```agda
map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  total-space-family-fiber-unit-trunc-2-real-projective-plane →
  total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  map-Σ
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( inl-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( map-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
```

### The fiber at the base point is the 3-sphere

```agda
equiv-sphere-3-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  sphere 3 ≃
  family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( point-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
equiv-sphere-3-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  ( equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( point-trunc-2-real-projective-plane)) ∘e
  ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)

point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  ( point-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ,
    map-equiv
      ( equiv-sphere-3-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( north-sphere 3))
```

## Properties

### The total space of the family of fibers is the pushout of the real projective plane and `M(2 , 3 , 4)`

```agda
cocone-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  cocone
    ( map-circle-bundle-real-projective-plane)
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
cocone-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  cocone-total-space-family-fiber-hom-span
    ( map-trunc-circle-bundle-real-projective-plane)
    ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-circle-bundle-real-projective-plane)
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( unit-trunc)
    ( unit-trunc)
    ( unit-trunc)
    ( coherence-square-unit-trunc-map-circle-bundle-real-projective-plane)
    ( coherence-square-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( is-fiberwise-equiv-map-fiber-unit-trunc-map-circle-bundle-real-projective-plane)
    ( is-fiberwise-equiv-map-fiber-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-pushout
      ( map-trunc-circle-bundle-real-projective-plane)
      ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( up-pushout
      ( map-trunc-circle-bundle-real-projective-plane)
      ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equiv-equifibered-span-diagram-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)

abstract
  universal-property-pushout-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
    universal-property-pushout
      ( map-circle-bundle-real-projective-plane)
      ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
  universal-property-pushout-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
    universal-property-pushout-total-space-family-fiber-hom-span
      ( map-trunc-circle-bundle-real-projective-plane)
      ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( map-circle-bundle-real-projective-plane)
      ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( unit-trunc)
      ( unit-trunc)
      ( unit-trunc)
      ( coherence-square-unit-trunc-map-circle-bundle-real-projective-plane)
      ( coherence-square-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-fiberwise-equiv-map-fiber-unit-trunc-map-circle-bundle-real-projective-plane)
      ( is-fiberwise-equiv-map-fiber-unit-trunc-map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-pushout
        ( map-trunc-circle-bundle-real-projective-plane)
        ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( up-pushout
        ( map-trunc-circle-bundle-real-projective-plane)
        ( map-trunc-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( equiv-equifibered-span-diagram-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)

equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  pushout-real-projective-plane-finite-Seifert-type-2-3-4 ≃
  total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  ( cogap
      ( map-circle-bundle-real-projective-plane)
      ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4) ,
    is-pushout-universal-property-pushout
      ( map-circle-bundle-real-projective-plane)
      ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( universal-property-pushout-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4))
```
