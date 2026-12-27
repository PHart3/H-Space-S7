# The double cover of the real projective plane

```agda
module synthetic-homotopy-theory.double-cover-real-projective-plane where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.0-maps
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equivalence-extensionality
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.truncated-maps
open import foundation.truncation-levels
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.cofibers-of-maps
open import synthetic-homotopy-theory.connected-double-covers-circle
open import synthetic-homotopy-theory.fiber-cofiber-construction
open import synthetic-homotopy-theory.functoriality-joins-of-types
open import synthetic-homotopy-theory.joins-and-suspensions
open import synthetic-homotopy-theory.joins-of-types
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.real-projective-plane
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.universal-property-pushouts

open import univalent-combinatorics.2-element-types
open import univalent-combinatorics.finite-types
open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

The
{{#concept "double cover" Disambiguation="of the real projective plane" Agda=double-cover-real-projective-plane}}
of the
[real projective plane](synthetic-homotopy-theory.real-projective-plane.md) is
a family of [sets](foundation-core.sets.md) over `ℝP²` whose total space is the
[2-sphere](synthetic-homotopy-theory.spheres.md). It is constructed as follows.

Let `κ : 𝕊¹ → 2-Element-Type` be the map that sends the base point to `Fin 2`
and the loop to the identification of `Fin 2` with itself given by the
successor map. The family `t ↦ (Fin 2 ＝ κ t)` is a
[connected double cover of the circle](synthetic-homotopy-theory.connected-double-covers-circle.md),
so its total space, which is the [fiber](foundation-core.fibers-of-maps.md) `F`
of `κ` at `Fin 2`, is a circle whose inclusion in `𝕊¹` is the degree two map.
Hence `ℝP²` is the [cofiber](synthetic-homotopy-theory.cofibers-of-maps.md) of
the inclusion `F → 𝕊¹`. The
[fiber-cofiber construction](synthetic-homotopy-theory.fiber-cofiber-construction.md)
gives a family over this cofiber with total space

```text
  F * (Fin 2 ＝ Fin 2) ≃ 𝕊¹ * Fin 2 ≃ S².
```

Its fibers are sets, because the type of 2-element types is a 1-type.

## Definitions

### The connected double cover of the circle

```agda
loop-Fin-2-Element-Type :
  Fin-Type-With-Cardinality-ℕ 2 ＝ Fin-Type-With-Cardinality-ℕ 2
loop-Fin-2-Element-Type =
  eq-equiv-2-Element-Type
    ( Fin-Type-With-Cardinality-ℕ 2)
    ( Fin-Type-With-Cardinality-ℕ 2)
    ( equiv-succ-Fin 2)

classifying-map-double-cover-𝕊¹ : 𝕊¹ → 2-Element-Type lzero
classifying-map-double-cover-𝕊¹ =
  map-apply-universal-property-𝕊¹
    ( Fin-Type-With-Cardinality-ℕ 2)
    ( loop-Fin-2-Element-Type)

double-cover-𝕊¹ : 𝕊¹ → UU (lsuc lzero)
double-cover-𝕊¹ t =
  Fin-Type-With-Cardinality-ℕ 2 ＝ classifying-map-double-cover-𝕊¹ t

inclusion-total-space-double-cover-𝕊¹ : Σ 𝕊¹ double-cover-𝕊¹ → 𝕊¹
inclusion-total-space-double-cover-𝕊¹ =
  inclusion-fiber' classifying-map-double-cover-𝕊¹
```

## Properties

### Identifications of `Fin 2` with a 2-element type `X` are elements of `X`

```agda
equiv-ev-zero-eq-Fin-2-Element-Type :
  (X : 2-Element-Type lzero) →
  (Fin-Type-With-Cardinality-ℕ 2 ＝ X) ≃ type-2-Element-Type X
equiv-ev-zero-eq-Fin-2-Element-Type X =
  equiv-ev-zero-equiv-Fin-2 X ∘e
  extensionality-2-Element-Type (Fin-Type-With-Cardinality-ℕ 2) X

ev-zero-eq-Fin-2-Element-Type :
  (X : 2-Element-Type lzero) →
  Fin-Type-With-Cardinality-ℕ 2 ＝ X → type-2-Element-Type X
ev-zero-eq-Fin-2-Element-Type X =
  map-equiv (equiv-ev-zero-eq-Fin-2-Element-Type X)

compute-ev-zero-eq-concat-Fin-2-Element-Type :
  {X Y : 2-Element-Type lzero}
  (p : Fin-Type-With-Cardinality-ℕ 2 ＝ X) (q : X ＝ Y) →
  ev-zero-eq-Fin-2-Element-Type Y (p ∙ q) ＝
  map-equiv (equiv-eq-2-Element-Type X Y q) (ev-zero-eq-Fin-2-Element-Type X p)
compute-ev-zero-eq-concat-Fin-2-Element-Type {X} p refl =
  ap (ev-zero-eq-Fin-2-Element-Type X) (right-unit {p = p})

compute-ev-zero-eq-concat-loop-Fin-2-Element-Type :
  (p : Fin-Type-With-Cardinality-ℕ 2 ＝ Fin-Type-With-Cardinality-ℕ 2) →
  ev-zero-eq-Fin-2-Element-Type
    ( Fin-Type-With-Cardinality-ℕ 2)
    ( p ∙ loop-Fin-2-Element-Type) ＝
  succ-Fin 2 (ev-zero-eq-Fin-2-Element-Type (Fin-Type-With-Cardinality-ℕ 2) p)
compute-ev-zero-eq-concat-loop-Fin-2-Element-Type p =
  ( compute-ev-zero-eq-concat-Fin-2-Element-Type p loop-Fin-2-Element-Type) ∙
  ( htpy-eq-equiv
    ( is-section-map-inv-is-equiv
      ( is-equiv-equiv-eq-2-Element-Type
        ( Fin-Type-With-Cardinality-ℕ 2)
        ( Fin-Type-With-Cardinality-ℕ 2))
      ( equiv-succ-Fin 2))
    ( ev-zero-eq-Fin-2-Element-Type (Fin-Type-With-Cardinality-ℕ 2) p))
```

### The family `double-cover-𝕊¹` is a connected double cover of the circle

```agda
module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (f : A → B) (b : B)
  where

  compute-tr-Id-right-ap :
    {x y : A} (q : x ＝ y) (p : b ＝ f x) →
    tr (λ t → b ＝ f t) q p ＝ p ∙ ap f q
  compute-tr-Id-right-ap refl p = inv right-unit

equiv-base-double-cover-𝕊¹ : double-cover-𝕊¹ base-𝕊¹ ≃ Fin 2
equiv-base-double-cover-𝕊¹ =
  ( equiv-ev-zero-eq-Fin-2-Element-Type (Fin-Type-With-Cardinality-ℕ 2)) ∘e
  ( equiv-concat'
    ( Fin-Type-With-Cardinality-ℕ 2)
    ( base-universal-property-𝕊¹
      ( Fin-Type-With-Cardinality-ℕ 2)
      ( loop-Fin-2-Element-Type)))

coherence-square-equiv-base-double-cover-𝕊¹ :
  coherence-square-maps
    ( tr double-cover-𝕊¹ loop-𝕊¹)
    ( map-equiv equiv-base-double-cover-𝕊¹)
    ( map-equiv equiv-base-double-cover-𝕊¹)
    ( succ-Fin 2)
coherence-square-equiv-base-double-cover-𝕊¹ p =
  inv
    ( ( ap
        ( map-equiv equiv-base-double-cover-𝕊¹)
        ( compute-tr-Id-right-ap
          ( classifying-map-double-cover-𝕊¹)
          ( Fin-Type-With-Cardinality-ℕ 2)
          ( loop-𝕊¹)
          ( p))) ∙
      ( ap
        ( ev-zero-eq-Fin-2-Element-Type (Fin-Type-With-Cardinality-ℕ 2))
        ( ( assoc p
            ( ap classifying-map-double-cover-𝕊¹ loop-𝕊¹)
            ( base-universal-property-𝕊¹
              ( Fin-Type-With-Cardinality-ℕ 2)
              ( loop-Fin-2-Element-Type))) ∙
          ( ap
            ( p ∙_)
            ( loop-universal-property-𝕊¹
              ( Fin-Type-With-Cardinality-ℕ 2)
              ( loop-Fin-2-Element-Type))) ∙
          ( inv
            ( assoc p
              ( base-universal-property-𝕊¹
                ( Fin-Type-With-Cardinality-ℕ 2)
                ( loop-Fin-2-Element-Type))
              ( loop-Fin-2-Element-Type))))) ∙
      ( compute-ev-zero-eq-concat-loop-Fin-2-Element-Type
        ( p ∙
          base-universal-property-𝕊¹
            ( Fin-Type-With-Cardinality-ℕ 2)
            ( loop-Fin-2-Element-Type))))

compute-total-space-double-cover-𝕊¹ : 𝕊¹ ≃ Σ 𝕊¹ double-cover-𝕊¹
compute-total-space-double-cover-𝕊¹ =
  compute-total-space-connected-double-cover-𝕊¹
    ( double-cover-𝕊¹)
    ( inv-equiv equiv-base-double-cover-𝕊¹)
    ( vertical-inv-equiv-coherence-square-maps
      ( tr double-cover-𝕊¹ loop-𝕊¹)
      ( equiv-base-double-cover-𝕊¹)
      ( equiv-base-double-cover-𝕊¹)
      ( succ-Fin 2)
      ( coherence-square-equiv-base-double-cover-𝕊¹))

htpy-inclusion-compute-total-space-double-cover-𝕊¹ :
  inclusion-total-space-double-cover-𝕊¹ ∘
  map-equiv compute-total-space-double-cover-𝕊¹ ~
  power-int-𝕊¹ (int-ℕ 2)
htpy-inclusion-compute-total-space-double-cover-𝕊¹ =
  htpy-pr1-map-compute-total-space-connected-double-cover-𝕊¹
    ( double-cover-𝕊¹)
    ( inv-equiv equiv-base-double-cover-𝕊¹)
    ( vertical-inv-equiv-coherence-square-maps
      ( tr double-cover-𝕊¹ loop-𝕊¹)
      ( equiv-base-double-cover-𝕊¹)
      ( equiv-base-double-cover-𝕊¹)
      ( succ-Fin 2)
      ( coherence-square-equiv-base-double-cover-𝕊¹))
```

### The real projective plane is the cofiber of the inclusion of the total space of the double cover of the circle

```agda
cocone-cofiber-inclusion-double-cover-𝕊¹ :
  cocone
    ( power-int-𝕊¹ (int-ℕ 2))
    ( terminal-map 𝕊¹)
    ( cofiber inclusion-total-space-double-cover-𝕊¹)
cocone-cofiber-inclusion-double-cover-𝕊¹ =
  comp-cocone-hom-span
    ( inclusion-total-space-double-cover-𝕊¹)
    ( terminal-map (Σ 𝕊¹ double-cover-𝕊¹))
    ( power-int-𝕊¹ (int-ℕ 2))
    ( terminal-map 𝕊¹)
    ( id)
    ( id)
    ( map-equiv compute-total-space-double-cover-𝕊¹)
    ( cocone-cofiber inclusion-total-space-double-cover-𝕊¹)
    ( inv-htpy htpy-inclusion-compute-total-space-double-cover-𝕊¹)
    ( refl-htpy)

abstract
  up-cocone-cofiber-inclusion-double-cover-𝕊¹ :
    universal-property-pushout
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( cocone-cofiber-inclusion-double-cover-𝕊¹)
  up-cocone-cofiber-inclusion-double-cover-𝕊¹ =
    universal-property-pushout-extended-by-equivalences
      ( inclusion-total-space-double-cover-𝕊¹)
      ( terminal-map (Σ 𝕊¹ double-cover-𝕊¹))
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( id)
      ( id)
      ( map-equiv compute-total-space-double-cover-𝕊¹)
      ( cocone-cofiber inclusion-total-space-double-cover-𝕊¹)
      ( universal-property-cofiber inclusion-total-space-double-cover-𝕊¹)
      ( inv-htpy htpy-inclusion-compute-total-space-double-cover-𝕊¹)
      ( refl-htpy)
      ( is-equiv-id)
      ( is-equiv-id)
      ( is-equiv-map-equiv compute-total-space-double-cover-𝕊¹)

map-compute-cofiber-inclusion-double-cover-𝕊¹ :
  real-projective-plane → cofiber inclusion-total-space-double-cover-𝕊¹
map-compute-cofiber-inclusion-double-cover-𝕊¹ =
  cogap-cofiber
    ( power-int-𝕊¹ (int-ℕ 2))
    ( cocone-cofiber-inclusion-double-cover-𝕊¹)

abstract
  is-equiv-map-compute-cofiber-inclusion-double-cover-𝕊¹ :
    is-equiv
      ( map-compute-cofiber-inclusion-double-cover-𝕊¹)
  is-equiv-map-compute-cofiber-inclusion-double-cover-𝕊¹ =
    is-equiv-up-pushout-up-pushout
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( cocone-cofiber (power-int-𝕊¹ (int-ℕ 2)))
      ( cocone-cofiber-inclusion-double-cover-𝕊¹)
      ( map-compute-cofiber-inclusion-double-cover-𝕊¹)
      ( htpy-compute-cogap
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( cocone-cofiber-inclusion-double-cover-𝕊¹))
      ( universal-property-cofiber (power-int-𝕊¹ (int-ℕ 2)))
      ( up-cocone-cofiber-inclusion-double-cover-𝕊¹)

compute-cofiber-inclusion-double-cover-𝕊¹ :
  real-projective-plane ≃ cofiber inclusion-total-space-double-cover-𝕊¹
compute-cofiber-inclusion-double-cover-𝕊¹ =
  ( map-compute-cofiber-inclusion-double-cover-𝕊¹ ,
    is-equiv-map-compute-cofiber-inclusion-double-cover-𝕊¹)
```

### The double cover of the real projective plane

```agda
double-cover-real-projective-plane : real-projective-plane → UU (lsuc lzero)
double-cover-real-projective-plane =
  ( family-fiber-cofiber-construction
    ( classifying-map-double-cover-𝕊¹)
    ( Fin-Type-With-Cardinality-ℕ 2)) ∘
  ( map-compute-cofiber-inclusion-double-cover-𝕊¹)

is-set-double-cover-real-projective-plane :
  (x : real-projective-plane) → is-set (double-cover-real-projective-plane x)
is-set-double-cover-real-projective-plane x =
  is-trunc-family-fiber-cofiber-construction
    ( classifying-map-double-cover-𝕊¹)
    ( Fin-Type-With-Cardinality-ℕ 2)
    ( zero-𝕋)
    ( is-1-type-Type-With-Cardinality-ℕ 2)
    ( map-compute-cofiber-inclusion-double-cover-𝕊¹ x)
```

### The total space of the double cover of the real projective plane is the 2-sphere

```agda
compute-total-space-double-cover-real-projective-plane :
  sphere 2 ≃ Σ real-projective-plane double-cover-real-projective-plane
compute-total-space-double-cover-real-projective-plane =
  ( inv-equiv
    ( equiv-Σ-equiv-base
      ( family-fiber-cofiber-construction
        ( classifying-map-double-cover-𝕊¹)
        ( Fin-Type-With-Cardinality-ℕ 2))
      ( compute-cofiber-inclusion-double-cover-𝕊¹))) ∘e
  ( compute-total-space-fiber-cofiber-construction
    ( classifying-map-double-cover-𝕊¹)
    ( Fin-Type-With-Cardinality-ℕ 2)) ∘e
  ( equiv-join
    ( compute-total-space-double-cover-𝕊¹ ∘e inv-equiv equiv-sphere-1-circle)
    ( inv-equiv
      ( equiv-ev-zero-eq-Fin-2-Element-Type
        ( Fin-Type-With-Cardinality-ℕ 2)))) ∘e
  ( commutative-join) ∘e
  ( equiv-join-Fin-2-suspension (sphere 1))
```

### The double cover map from the 2-sphere to the real projective plane

```agda
map-double-cover-real-projective-plane : sphere 2 → real-projective-plane
map-double-cover-real-projective-plane =
  pr1 ∘ map-equiv compute-total-space-double-cover-real-projective-plane

is-0-map-map-double-cover-real-projective-plane :
  is-0-map map-double-cover-real-projective-plane
is-0-map-map-double-cover-real-projective-plane =
  is-trunc-map-comp zero-𝕋
    ( pr1)
    ( map-equiv compute-total-space-double-cover-real-projective-plane)
    ( is-trunc-map-pr1 zero-𝕋 is-set-double-cover-real-projective-plane)
    ( is-trunc-map-equiv zero-𝕋
      ( compute-total-space-double-cover-real-projective-plane))
```
