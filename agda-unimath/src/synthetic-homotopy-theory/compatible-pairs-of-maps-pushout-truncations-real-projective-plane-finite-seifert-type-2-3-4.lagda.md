# Compatible pairs of maps on the pushout of the truncations of the real projective plane and `M(2,3,4)`

```agda
module synthetic-homotopy-theory.compatible-pairs-of-maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.multiplication-natural-numbers

open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-dependent-pair-types
open import foundation.unit-type
open import foundation.universe-levels

open import orthogonal-factorization-systems.restrictions-of-compatible-pairs-of-maps
open import orthogonal-factorization-systems.types-local-at-maps

open import synthetic-homotopy-theory.2-truncation-real-projective-plane
open import synthetic-homotopy-theory.fracture-square-telescopes-degree-maps-3-sphere
open import synthetic-homotopy-theory.maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4-into-power-local-types
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.sections-families-power-local-types-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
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
of the real projective plane and `M(2,3,4)`, with base points `b₂` and `b₃` and
the map `j : E₂ → E₃`. Consider type families `G` over `E₂` and `G'` over `E₃`
with a family of [equivalences](foundation-core.equivalences.md)
`G x ≃ G' (j x)`, and an equivalence `e : N ≃ G b₂`. Then we have maps

```text
       i               j'
  N ------> Σ E₂ G ------> Σ E₃ G',
```

where `i n = (b₂ , e n)`, and
[restriction](orthogonal-factorization-systems.restrictions-of-compatible-pairs-of-maps.md)
along `i` is an equivalence from compatible pairs of maps `t : Σ E₃ G' → T₃` and
`s : Σ E₂ G → S³` to maps `N → S³`. Here `T₃` is the
[telescope](synthetic-homotopy-theory.telescopes-degree-maps-3-sphere.md) of the
degree `3` map on the [3-sphere](synthetic-homotopy-theory.spheres.md), and
pairs are compatible with respect to the inclusion `η₃ : S³ → T₃`.

We apply this to the families `A₂ⁿ` and `A₃ⁿ` for `n = 1, 2`, where `N` is
`(S³)ⁿ`. For `n = 0` we use the maps `unit → E₂ → E₃` directly.

## Definitions

### The maps `N → Σ E₂ G → Σ E₃ G'`

```agda
module _
  {l1 l2 l3 : Level}
  ( G :
    total-space-family-fiber-unit-trunc-2-real-projective-plane → UU l1)
  ( G' :
    total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 →
    UU l2)
  ( ρ :
    ( x : total-space-family-fiber-unit-trunc-2-real-projective-plane) →
    G x ≃
    G' ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
        ( x)))
  {N : UU l3}
  (e : N ≃ G point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
  where

  map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane :
    N → Σ total-space-family-fiber-unit-trunc-2-real-projective-plane G
  map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane
    n =
    ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane ,
      map-equiv e n)

  map-Σ-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
    Σ total-space-family-fiber-unit-trunc-2-real-projective-plane G →
    Σ total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
      G'
  map-Σ-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
    map-Σ G'
      ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( λ x → map-equiv (ρ x))
```

## Properties

### `2`-power-local types are local at the map `N → Σ E₂ G`

```agda
  abstract
    is-local-map-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane :
      {l : Level} (Z : UU l) → is-power-local 2 Z →
      is-local
        ( map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( Z)
    is-local-map-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
      Z H =
      is-local-right-factor
        { f =
          map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane}
        { g = tot (λ x → map-equiv (ρ x))}
        ( is-local-map-equiv-fiber-Σ-is-equiv-ev-point
          ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
          ( G' ∘
            map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          ( ( ρ point-total-space-family-fiber-unit-trunc-2-real-projective-plane) ∘e
            ( e))
          ( Z)
          ( is-equiv-ev-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
            ( λ y → G' y → Z)
            ( is-power-local-function-type 2
              ( G' point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
              ( H))))
        ( is-local-is-equiv
          ( tot (λ x → map-equiv (ρ x)))
          ( is-equiv-tot-is-fiberwise-equiv (λ x → is-equiv-map-equiv (ρ x)))
          ( Z))
```

### `3`-power-local types are local at the composite `N → Σ E₂ G → Σ E₃ G'`

```agda
    is-local-map-point-family-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
      {l : Level} (Z : UU l) → is-power-local 3 Z →
      is-local
        ( map-Σ-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
          map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( Z)
    is-local-map-point-family-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
      Z H =
      is-local-map-equiv-fiber-Σ-is-equiv-ev-point
        ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( G')
        ( ( ρ point-total-space-family-fiber-unit-trunc-2-real-projective-plane) ∘e
          ( e))
        ( Z)
        ( is-equiv-ev-point-family-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
          ( λ y → G' y → Z)
          ( is-power-local-function-type 3
            ( G' point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
            ( H)))
```

### Restriction of compatible pairs of maps along `N → Σ E₂ G` is an equivalence

```agda
    is-equiv-restriction-compatible-pair-maps-family-total-space-family-fiber-unit-trunc-2-real-projective-plane :
      is-equiv
        ( restriction-compatible-pair-maps
          ( map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
          ( map-Σ-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
          ( inclusion-telescope-degree-map-sphere-3 3))
    is-equiv-restriction-compatible-pair-maps-family-total-space-family-fiber-unit-trunc-2-real-projective-plane =
      is-equiv-restriction-compatible-pair-maps-inclusion-telescope-degree-map-sphere-3
        ( map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( map-Σ-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( is-local-map-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
          ( telescope-degree-map-sphere-3 2)
          ( is-power-local-telescope-degree-map-sphere-3 2))
        ( is-local-map-point-family-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
          ( telescope-degree-map-sphere-3 (3 *ℕ 2))
          ( is-power-local-right-factor-telescope-degree-map-sphere-3 3 2))
        ( is-local-map-point-family-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
          ( telescope-degree-map-sphere-3 3)
          ( is-power-local-telescope-degree-map-sphere-3 3))
```

### Restriction of compatible pairs of maps on `E₂` and `E₃` along the base point is an equivalence

```agda
abstract
  is-equiv-restriction-compatible-pair-maps-total-space-family-fiber-unit-trunc-2-real-projective-plane :
    is-equiv
      ( restriction-compatible-pair-maps
        ( point point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( inclusion-telescope-degree-map-sphere-3 3))
  is-equiv-restriction-compatible-pair-maps-total-space-family-fiber-unit-trunc-2-real-projective-plane =
    is-equiv-restriction-compatible-pair-maps-inclusion-telescope-degree-map-sphere-3
      ( point point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( is-local-point-is-equiv-ev-point
        ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( telescope-degree-map-sphere-3 2)
        ( is-equiv-ev-point-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
          ( telescope-degree-map-sphere-3 2)
          ( is-power-local-telescope-degree-map-sphere-3 2)))
      ( is-local-point-is-equiv-ev-point
        ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
        ( telescope-degree-map-sphere-3 (3 *ℕ 2))
        ( is-equiv-ev-point-is-power-local-total-space-family-fiber-unit-trunc-2-real-projective-plane
          ( telescope-degree-map-sphere-3 (3 *ℕ 2))
          ( is-power-local-right-factor-telescope-degree-map-sphere-3 3 2)))
      ( is-local-point-is-equiv-ev-point
        ( point-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
        ( telescope-degree-map-sphere-3 3)
        ( is-equiv-ev-point-is-power-local-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
          ( telescope-degree-map-sphere-3 3)
          ( is-power-local-telescope-degree-map-sphere-3 3)))
```

### Restriction of compatible pairs of maps on the families `A₂` and `A₃` is an equivalence

```agda
map-point-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane :
  sphere 3 →
  Σ ( total-space-family-fiber-unit-trunc-2-real-projective-plane)
    ( family-fiber-unit-trunc-2-real-projective-plane ∘ pr1)
map-point-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane =
  map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane
    ( family-fiber-unit-trunc-2-real-projective-plane ∘ pr1)
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
    ( equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
    ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)

map-Σ-unary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  Σ ( total-space-family-fiber-unit-trunc-2-real-projective-plane)
    ( family-fiber-unit-trunc-2-real-projective-plane ∘ pr1) →
  Σ ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
map-Σ-unary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  map-Σ-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( family-fiber-unit-trunc-2-real-projective-plane ∘ pr1)
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
    ( equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
    ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)

is-equiv-restriction-compatible-pair-maps-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane :
  is-equiv
    ( restriction-compatible-pair-maps
      ( map-point-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( map-Σ-unary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( inclusion-telescope-degree-map-sphere-3 3))
is-equiv-restriction-compatible-pair-maps-unary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane =
  is-equiv-restriction-compatible-pair-maps-family-total-space-family-fiber-unit-trunc-2-real-projective-plane
    ( family-fiber-unit-trunc-2-real-projective-plane ∘ pr1)
    ( family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
    ( equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 ∘
      pr1)
    ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
```

### Restriction of compatible pairs of maps on the families `A₂ × A₂` and `A₃ × A₃` is an equivalence

```agda
binary-family-fiber-unit-trunc-2-real-projective-plane :
  total-space-family-fiber-unit-trunc-2-real-projective-plane → UU lzero
binary-family-fiber-unit-trunc-2-real-projective-plane x =
  family-fiber-unit-trunc-2-real-projective-plane (pr1 x) ×
  family-fiber-unit-trunc-2-real-projective-plane (pr1 x)

binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 →
  UU lzero
binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
  x =
  family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( pr1 x) ×
  family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( pr1 x)

equiv-inl-binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  (x : total-space-family-fiber-unit-trunc-2-real-projective-plane) →
  binary-family-fiber-unit-trunc-2-real-projective-plane x ≃
  binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( map-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
      ( x))
equiv-inl-binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
  x =
  equiv-product
    ( equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
      ( pr1 x))
    ( equiv-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
      ( pr1 x))

equiv-sphere-3-binary-family-fiber-unit-trunc-2-real-projective-plane :
  sphere 3 × sphere 3 ≃
  binary-family-fiber-unit-trunc-2-real-projective-plane
    ( point-total-space-family-fiber-unit-trunc-2-real-projective-plane)
equiv-sphere-3-binary-family-fiber-unit-trunc-2-real-projective-plane =
  equiv-product
    ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
    ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)

map-point-binary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane :
  sphere 3 × sphere 3 →
  Σ ( total-space-family-fiber-unit-trunc-2-real-projective-plane)
    ( binary-family-fiber-unit-trunc-2-real-projective-plane)
map-point-binary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane =
  map-point-family-total-space-family-fiber-unit-trunc-2-real-projective-plane
    ( binary-family-fiber-unit-trunc-2-real-projective-plane)
    ( binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equiv-inl-binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equiv-sphere-3-binary-family-fiber-unit-trunc-2-real-projective-plane)

map-Σ-binary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
  Σ ( total-space-family-fiber-unit-trunc-2-real-projective-plane)
    ( binary-family-fiber-unit-trunc-2-real-projective-plane) →
  Σ ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
map-Σ-binary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 =
  map-Σ-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    ( binary-family-fiber-unit-trunc-2-real-projective-plane)
    ( binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equiv-inl-binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equiv-sphere-3-binary-family-fiber-unit-trunc-2-real-projective-plane)

is-equiv-restriction-compatible-pair-maps-binary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane :
  is-equiv
    ( restriction-compatible-pair-maps
      ( map-point-binary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( map-Σ-binary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( inclusion-telescope-degree-map-sphere-3 3))
is-equiv-restriction-compatible-pair-maps-binary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane =
  is-equiv-restriction-compatible-pair-maps-family-total-space-family-fiber-unit-trunc-2-real-projective-plane
    ( binary-family-fiber-unit-trunc-2-real-projective-plane)
    ( binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equiv-inl-binary-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( equiv-sphere-3-binary-family-fiber-unit-trunc-2-real-projective-plane)
```
