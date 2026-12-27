# The difference operation on the 3-sphere

```agda
module synthetic-homotopy-theory.difference-operation-3-sphere where
```

<details><summary>Imports</summary>

```agda

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.precomposition-functions
open import foundation.standard-pullbacks
open import foundation.unit-type

open import orthogonal-factorization-systems.restrictions-of-compatible-pairs-of-maps

open import synthetic-homotopy-theory.2-truncation-real-projective-plane
open import synthetic-homotopy-theory.compatible-pairs-of-maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.telescopes-degree-maps-3-sphere
```

</details>

## Idea

Let `E₂` and `E₃` be the total spaces of the families of fibers `A₂` and `A₃`
over the
[2-truncation of the real projective plane](synthetic-homotopy-theory.2-truncation-real-projective-plane.md)
and over the
[pushout of the truncations](synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4.md)
of the real projective plane and `M(2,3,4)`. Since
[restriction](synthetic-homotopy-theory.compatible-pairs-of-maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4.md)
of compatible pairs of maps to the
[3-sphere](synthetic-homotopy-theory.spheres.md) is an
[equivalence](foundation-core.equivalences.md), the identity map on `S³` extends
uniquely to a compatible pair of maps

```text
  d : Σ E₂ A₂ → S³        t : Σ E₃ A₃ → T₃.
```

Restricting `d` to the fiber `A₂ a₂ ≃ S³` over the base point gives the
{{#concept "difference operation" Disambiguation="on the 3-sphere" Agda=difference-sphere-3}}
`D : S³ → S³ → S³`. It satisfies the laws `D e y ＝ y` and `D x x ＝ e`, where
`e` is the north pole.

## Definitions

### The compatible pair extending the identity map

```agda
compatible-pair-difference-sphere-3 :
  compatible-pair-maps
    ( map-Σ-unary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( inclusion-telescope-degree-map-sphere-3 3)
compatible-pair-difference-sphere-3 =
  map-inv-is-equiv
    ( is-equiv-restriction-compatible-pair-maps-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
    ( id)

map-Σ-difference-sphere-3 :
  Σ ( total-space-family-fiber-unit-trunc-2-real-projective-plane)
    ( family-fiber-unit-trunc-2-real-projective-plane ∘ pr1) →
  sphere 3
map-Σ-difference-sphere-3 =
  horizontal-map-standard-pullback compatible-pair-difference-sphere-3

map-Σ-telescope-difference-sphere-3 :
  Σ ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1) →
  telescope-degree-map-sphere-3 3
map-Σ-telescope-difference-sphere-3 =
  vertical-map-standard-pullback compatible-pair-difference-sphere-3

eq-coherence-square-map-Σ-difference-sphere-3 :
  ( map-Σ-telescope-difference-sphere-3 ∘
    map-Σ-unary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4) ＝
  ( inclusion-telescope-degree-map-sphere-3 3 ∘ map-Σ-difference-sphere-3)
eq-coherence-square-map-Σ-difference-sphere-3 =
  coherence-square-standard-pullback compatible-pair-difference-sphere-3

coherence-square-map-Σ-difference-sphere-3 :
  ( map-Σ-telescope-difference-sphere-3 ∘
    map-Σ-unary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4) ~
  ( inclusion-telescope-degree-map-sphere-3 3 ∘ map-Σ-difference-sphere-3)
coherence-square-map-Σ-difference-sphere-3 =
  htpy-eq eq-coherence-square-map-Σ-difference-sphere-3

compute-restriction-map-Σ-difference-sphere-3 :
  ( map-Σ-difference-sphere-3 ∘
    map-point-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane) ~
  id
compute-restriction-map-Σ-difference-sphere-3 =
  htpy-eq
    ( is-section-map-inv-is-equiv
      ( is-equiv-restriction-compatible-pair-maps-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( id))
```

### The difference operation

```agda
difference-sphere-3 : sphere 3 → sphere 3 → sphere 3
difference-sphere-3 x y =
  map-Σ-difference-sphere-3
    ( ( point-trunc-2-real-projective-plane ,
        map-equiv
          ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
          ( x)) ,
      map-equiv
        ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
        ( y))
```

## Properties

### The left unit law

```agda
left-unit-law-difference-sphere-3 :
  (y : sphere 3) → difference-sphere-3 (north-sphere 3) y ＝ y
left-unit-law-difference-sphere-3 =
  compute-restriction-map-Σ-difference-sphere-3
```

### The diagonal law

The maps `d` and `t` restrict along the diagonals `E₂ → Σ E₂ A₂` and
`E₃ → Σ E₃ A₃` to a compatible pair of maps on `E₂` and `E₃`. Its restriction to
the base point is `D e e ＝ e`, so that it agrees with the constant pair.

```agda
diagonal-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane :
  total-space-family-fiber-unit-trunc-2-real-projective-plane →
  Σ ( total-space-family-fiber-unit-trunc-2-real-projective-plane)
    ( family-fiber-unit-trunc-2-real-projective-plane ∘ pr1)
diagonal-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane
  x =
  ( x , pr2 x)

diagonal-unary-family-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 →
  Σ ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
diagonal-unary-family-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
  x =
  ( x , pr2 x)

diagonal-compatible-pair-difference-sphere-3 :
  compatible-pair-maps
    ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( inclusion-telescope-degree-map-sphere-3 3)
diagonal-compatible-pair-difference-sphere-3 =
  ( ( map-Σ-telescope-difference-sphere-3 ∘
      diagonal-unary-family-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4) ,
    ( map-Σ-difference-sphere-3 ∘
      diagonal-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane) ,
    ( ap
      ( precomp
        ( diagonal-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( telescope-degree-map-sphere-3 3))
      ( eq-coherence-square-map-Σ-difference-sphere-3)))

constant-compatible-pair-difference-sphere-3 :
  compatible-pair-maps
    ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( inclusion-telescope-degree-map-sphere-3 3)
constant-compatible-pair-difference-sphere-3 =
  ( ( λ _ → inclusion-telescope-degree-map-sphere-3 3 (north-sphere 3)) ,
    ( λ _ → north-sphere 3) ,
    ( refl))

abstract
  diagonal-law-difference-sphere-3 :
    (x : sphere 3) → difference-sphere-3 x x ＝ north-sphere 3
  diagonal-law-difference-sphere-3 x =
    htpy-horizontal-map-htpy-restriction-compatible-pair-maps
      ( point point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( inclusion-telescope-degree-map-sphere-3 3)
      ( is-equiv-restriction-compatible-pair-maps-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( diagonal-compatible-pair-difference-sphere-3)
      ( constant-compatible-pair-difference-sphere-3)
      ( λ _ → left-unit-law-difference-sphere-3 (north-sphere 3))
      ( point-trunc-2-real-projective-plane ,
        map-equiv
          ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
          ( x))
```
