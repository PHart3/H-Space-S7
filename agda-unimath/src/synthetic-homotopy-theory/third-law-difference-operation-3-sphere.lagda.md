# The third law of the difference operation on the 3-sphere

```agda
module synthetic-homotopy-theory.third-law-difference-operation-3-sphere where
```

<details><summary>Imports</summary>

```agda

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.identity-types
open import foundation.precomposition-functions
open import foundation.universe-levels

open import orthogonal-factorization-systems.restrictions-of-compatible-pairs-of-maps
open import orthogonal-factorization-systems.types-local-at-maps

open import synthetic-homotopy-theory.2-truncation-real-projective-plane
open import synthetic-homotopy-theory.compatible-pairs-of-maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.difference-operation-3-sphere
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.telescopes-degree-maps-3-sphere
```

</details>

## Idea

The
[difference operation](synthetic-homotopy-theory.difference-operation-3-sphere.md)
`D` on the [3-sphere](synthetic-homotopy-theory.spheres.md) satisfies the law

```text
  D (D x y) (D x z) ＝ D y z.
```

To prove it, we first extend `D` along the inclusion `η₃ : S³ → T₃` into the
[telescope](synthetic-homotopy-theory.telescopes-degree-maps-3-sphere.md) of
the degree `3` map to an operation `D₃` on `T₃`. Then both sides of the law
extend to
[compatible pairs of maps](synthetic-homotopy-theory.compatible-pairs-of-maps-pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4.md)
on the families `A₂ × A₂` and `A₃ × A₃`, built from the compatible pair
`(t , d)` that defines `D`. Their restrictions to `S³ × S³` agree by the left
unit law of `D`, so that the pairs agree.

## Definitions

### The extension of the difference operation to the telescope of the degree `3` map

```agda
is-local-inclusion-telescope-degree-map-sphere-3-3-function-type :
  is-local
    ( inclusion-telescope-degree-map-sphere-3 3)
    ( telescope-degree-map-sphere-3 3 → telescope-degree-map-sphere-3 3)
is-local-inclusion-telescope-degree-map-sphere-3-3-function-type =
  is-local-inclusion-telescope-degree-map-sphere-3-is-power-local 3
    ( telescope-degree-map-sphere-3 3 → telescope-degree-map-sphere-3 3)
    ( is-power-local-function-type 3
      ( telescope-degree-map-sphere-3 3)
      ( is-power-local-telescope-degree-map-sphere-3 3))

is-local-inclusion-telescope-degree-map-sphere-3-3 :
  is-local
    ( inclusion-telescope-degree-map-sphere-3 3)
    ( telescope-degree-map-sphere-3 3)
is-local-inclusion-telescope-degree-map-sphere-3-3 =
  is-local-inclusion-telescope-degree-map-sphere-3-is-power-local 3
    ( telescope-degree-map-sphere-3 3)
    ( is-power-local-telescope-degree-map-sphere-3 3)

right-extension-difference-sphere-3 :
  sphere 3 → telescope-degree-map-sphere-3 3 → telescope-degree-map-sphere-3 3
right-extension-difference-sphere-3 x =
  map-inv-is-equiv
    ( is-local-inclusion-telescope-degree-map-sphere-3-3)
    ( inclusion-telescope-degree-map-sphere-3 3 ∘ difference-sphere-3 x)

difference-telescope-degree-map-sphere-3 :
  telescope-degree-map-sphere-3 3 → telescope-degree-map-sphere-3 3 →
  telescope-degree-map-sphere-3 3
difference-telescope-degree-map-sphere-3 =
  map-inv-is-equiv
    ( is-local-inclusion-telescope-degree-map-sphere-3-3-function-type)
    ( right-extension-difference-sphere-3)

abstract
  compute-difference-telescope-degree-map-sphere-3 :
    (x y : sphere 3) →
    difference-telescope-degree-map-sphere-3
      ( inclusion-telescope-degree-map-sphere-3 3 x)
      ( inclusion-telescope-degree-map-sphere-3 3 y) ＝
    inclusion-telescope-degree-map-sphere-3 3 (difference-sphere-3 x y)
  compute-difference-telescope-degree-map-sphere-3 x y =
    ( htpy-eq
      ( htpy-eq
        ( is-section-map-inv-is-equiv
          ( is-local-inclusion-telescope-degree-map-sphere-3-3-function-type)
          ( right-extension-difference-sphere-3))
        ( x))
      ( inclusion-telescope-degree-map-sphere-3 3 y)) ∙
    ( htpy-eq
      ( is-section-map-inv-is-equiv
        ( is-local-inclusion-telescope-degree-map-sphere-3-3)
        ( inclusion-telescope-degree-map-sphere-3 3 ∘ difference-sphere-3 x))
      ( y))
```

### The projections from binary families to unary families

For a type family `A` over `P` we have three maps

```text
  Σ (Σ P A) (λ (p , x) → A p × A p) → Σ (Σ P A) (λ (p , x) → A p),
```

sending `((p , x) , (y , z))` to `((p , x) , y)`, `((p , x) , z)` and
`((p , y) , z)`.

```agda
module _
  {l1 l2 : Level} {P : UU l1} {A : P → UU l2}
  where

  map-first-second-binary-family-Σ :
    Σ (Σ P A) (λ x → A (pr1 x) × A (pr1 x)) → Σ (Σ P A) (A ∘ pr1)
  map-first-second-binary-family-Σ w = (pr1 w , pr1 (pr2 w))

  map-first-third-binary-family-Σ :
    Σ (Σ P A) (λ x → A (pr1 x) × A (pr1 x)) → Σ (Σ P A) (A ∘ pr1)
  map-first-third-binary-family-Σ w = (pr1 w , pr2 (pr2 w))

  map-second-third-binary-family-Σ :
    Σ (Σ P A) (λ x → A (pr1 x) × A (pr1 x)) → Σ (Σ P A) (A ∘ pr1)
  map-second-third-binary-family-Σ w =
    ( (pr1 (pr1 w) , pr1 (pr2 w)) , pr2 (pr2 w))
```

### The compatible pair of the left-hand side

```agda
left-compatible-pair-third-law-difference-sphere-3 :
  compatible-pair-maps
    ( map-Σ-binary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( inclusion-telescope-degree-map-sphere-3 3)
left-compatible-pair-third-law-difference-sphere-3 =
  ( ( λ w →
      difference-telescope-degree-map-sphere-3
        ( map-Σ-telescope-difference-sphere-3
          ( map-first-second-binary-family-Σ w))
        ( map-Σ-telescope-difference-sphere-3
          ( map-first-third-binary-family-Σ w))) ,
    ( λ w →
      difference-sphere-3
        ( map-Σ-difference-sphere-3 (map-first-second-binary-family-Σ w))
        ( map-Σ-difference-sphere-3 (map-first-third-binary-family-Σ w))) ,
    ( eq-htpy
      ( λ w →
        ( ap-binary
          ( difference-telescope-degree-map-sphere-3)
          ( coherence-square-map-Σ-difference-sphere-3
            ( map-first-second-binary-family-Σ w))
          ( coherence-square-map-Σ-difference-sphere-3
            ( map-first-third-binary-family-Σ w))) ∙
        ( compute-difference-telescope-degree-map-sphere-3
          ( map-Σ-difference-sphere-3 (map-first-second-binary-family-Σ w))
          ( map-Σ-difference-sphere-3 (map-first-third-binary-family-Σ w))))))
```

### The compatible pair of the right-hand side

```agda
right-compatible-pair-third-law-difference-sphere-3 :
  compatible-pair-maps
    ( map-Σ-binary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
    ( inclusion-telescope-degree-map-sphere-3 3)
right-compatible-pair-third-law-difference-sphere-3 =
  ( ( map-Σ-telescope-difference-sphere-3 ∘ map-second-third-binary-family-Σ) ,
    ( map-Σ-difference-sphere-3 ∘ map-second-third-binary-family-Σ) ,
    ( ap
      ( precomp
        ( map-second-third-binary-family-Σ)
        ( telescope-degree-map-sphere-3 3))
      ( eq-coherence-square-map-Σ-difference-sphere-3)))
```

## Properties

### The third law

```agda
abstract
  third-law-difference-sphere-3 :
    (x y z : sphere 3) →
    difference-sphere-3 (difference-sphere-3 x y) (difference-sphere-3 x z) ＝
    difference-sphere-3 y z
  third-law-difference-sphere-3 x y z =
    htpy-horizontal-map-htpy-restriction-compatible-pair-maps
      ( map-point-binary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( map-Σ-binary-family-total-space-inl-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( inclusion-telescope-degree-map-sphere-3 3)
      ( is-equiv-restriction-compatible-pair-maps-binary-family-total-space-family-fiber-unit-trunc-2-real-projective-plane)
      ( left-compatible-pair-third-law-difference-sphere-3)
      ( right-compatible-pair-third-law-difference-sphere-3)
      ( λ w →
        ap-binary
          ( difference-sphere-3)
          ( left-unit-law-difference-sphere-3 (pr1 w))
          ( left-unit-law-difference-sphere-3 (pr2 w)))
      ( ( point-trunc-2-real-projective-plane ,
          map-equiv
            ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
            ( x)) ,
        ( map-equiv
            ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
            ( y) ,
          map-equiv
            ( equiv-sphere-3-family-fiber-unit-trunc-2-real-projective-plane)
            ( z)))
```
