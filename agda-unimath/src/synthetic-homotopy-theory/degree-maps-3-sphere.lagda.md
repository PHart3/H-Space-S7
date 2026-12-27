# Degree maps of the 3-sphere

```agda
module synthetic-homotopy-theory.degree-maps-3-sphere where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.universe-levels

open import orthogonal-factorization-systems.types-local-at-maps

open import structured-types.pointed-cartesian-product-types
open import structured-types.pointed-equivalences
open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cayley-dickson-imaginaroid-0-sphere
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.functoriality-suspensions
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-unital-pointed-multiplications
open import synthetic-homotopy-theory.multiplication-3-sphere
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.suspension-loop-space-adjunction
open import synthetic-homotopy-theory.suspensions-of-pointed-types
open import synthetic-homotopy-theory.types-local-at-suspensions-of-maps
```

</details>

## Idea

For every [natural number](elementary-number-theory.natural-numbers.md) `m`,
the
{{#concept "degree map" Disambiguation="of the 3-sphere" Agda=degree-pointed-map-sphere-3}}
`deg m` of the [3-sphere](synthetic-homotopy-theory.spheres.md) is the double
suspension of the
[power map](synthetic-homotopy-theory.power-maps-circle.md) `z ↦ zᵐ` of the
circle.

Under the double transposition `(S³ →∗ Y) ≃ (S¹ →∗ Ω²Y)` of the
[suspension-loop space adjunction](synthetic-homotopy-theory.suspension-loop-space-adjunction.md),
precomposition by `deg m` corresponds to precomposition by the power map of the
circle. A pointed map from the circle into a loop space sends the `m`-th power
of a point to the `m`-th [power](synthetic-homotopy-theory.powers-of-loops.md)
of its value, so precomposition by `deg m` corresponds to the pointwise `m`-th
power of loops. It follows that

- `deg u ∘∗ deg v ＝ deg (u * v)` and `deg 1` is the identity map,
- `deg m` is the `m`-th power map `x ↦ xᵐ` of any
  [unital pointed multiplication](synthetic-homotopy-theory.loop-spaces-unital-pointed-multiplications.md)
  on the 3-sphere, and
- the action of `deg m` on loops is the `m`-th power map `q ↦ qᵐ`, because the
  3-sphere has a unital pointed multiplication.

Moreover, every
[`m`-local type](synthetic-homotopy-theory.power-local-types.md) is
[local](orthogonal-factorization-systems.types-local-at-maps.md) at `deg m`,
because its identity types are `m`-local and a type with `f`-local identity
types is
[local at the suspension](synthetic-homotopy-theory.types-local-at-suspensions-of-maps.md)
of `f`.

## Definitions

### The power maps of the 1-sphere

```agda
pointed-map-power-nat-sphere-1 :
  ℕ → sphere-Pointed-Type 1 →∗ sphere-Pointed-Type 1
pointed-map-power-nat-sphere-1 m =
  ( pointed-map-pointed-equiv pointed-equiv-sphere-1-circle) ∘∗
  ( ( pointed-map-power-int-𝕊¹ (int-ℕ m)) ∘∗
    ( pointed-map-inv-pointed-equiv pointed-equiv-sphere-1-circle))
```

### The degree maps of the 3-sphere

```agda
degree-pointed-map-sphere-3 :
  ℕ → sphere-Pointed-Type 3 →∗ sphere-Pointed-Type 3
degree-pointed-map-sphere-3 m =
  pointed-map-suspension
    ( pointed-map-suspension (pointed-map-power-nat-sphere-1 m))

degree-map-sphere-3 : ℕ → sphere 3 → sphere 3
degree-map-sphere-3 m = map-pointed-map (degree-pointed-map-sphere-3 m)
```

## Properties

### Pointed maps from the circle into a loop space commute with power maps

```agda
module _
  {l : Level} (V : Pointed-Type l) (g : 𝕊¹-Pointed-Type →∗ Ω V) (m : ℕ)
  where

  compute-map-Ω-comp-power-int-𝕊¹ :
    map-Ω (g ∘∗ pointed-map-power-int-𝕊¹ (int-ℕ m)) loop-𝕊¹ ＝
    map-Ω (pointed-map-power-nat-Ω m V ∘∗ g) loop-𝕊¹
  compute-map-Ω-comp-power-int-𝕊¹ =
    ( preserves-comp-map-Ω g (pointed-map-power-int-𝕊¹ (int-ℕ m)) loop-𝕊¹) ∙
    ( ap
      ( map-Ω g)
      ( ( compute-map-Ω-power-int-𝕊¹ (int-ℕ m)) ∙
        ( compute-power-int-ℕ-Ω m 𝕊¹-Pointed-Type loop-𝕊¹))) ∙
    ( map-power-nat-Ω m g loop-𝕊¹) ∙
    ( inv
      ( ( preserves-comp-map-Ω (pointed-map-power-nat-Ω m V) g loop-𝕊¹) ∙
        ( compute-map-Ω-power-nat-Ω V m (map-Ω g loop-𝕊¹))))

  htpy-power-nat-pointed-map-𝕊¹-Ω :
    map-pointed-map g ∘ power-int-𝕊¹ (int-ℕ m) ~
    power-nat-Ω m V ∘ map-pointed-map g
  htpy-power-nat-pointed-map-𝕊¹-Ω =
    htpy-eq-map-Ω-loop-𝕊¹
      ( g ∘∗ pointed-map-power-int-𝕊¹ (int-ℕ m))
      ( pointed-map-power-nat-Ω m V ∘∗ g)
      ( compute-map-Ω-comp-power-int-𝕊¹)
```

### Pointed maps from the 1-sphere into a loop space commute with power maps

```agda
module _
  {l : Level} (V : Pointed-Type l) (g : sphere-Pointed-Type 1 →∗ Ω V) (m : ℕ)
  where

  htpy-power-nat-pointed-map-sphere-1-Ω :
    map-pointed-map g ∘ map-pointed-map (pointed-map-power-nat-sphere-1 m) ~
    power-nat-Ω m V ∘ map-pointed-map g
  htpy-power-nat-pointed-map-sphere-1-Ω x =
    ( htpy-power-nat-pointed-map-𝕊¹-Ω V
      ( g ∘∗ pointed-map-pointed-equiv pointed-equiv-sphere-1-circle)
      ( m)
      ( map-inv-pointed-equiv pointed-equiv-sphere-1-circle x)) ∙
    ( ap
      ( power-nat-Ω m V ∘ map-pointed-map g)
      ( is-section-map-inv-pointed-equiv pointed-equiv-sphere-1-circle x))
```

### The double transpose of a composite with a degree map

```agda
module _
  {l : Level} (Y : Pointed-Type l) (f : sphere-Pointed-Type 3 →∗ Y) (m : ℕ)
  where

  htpy-double-transpose-comp-degree-pointed-map-sphere-3 :
    map-pointed-map
      ( double-transpose-suspension-loop-adjunction
        ( sphere-Pointed-Type 1)
        ( Y)
        ( f ∘∗ degree-pointed-map-sphere-3 m)) ~
    ( power-nat-Ω m (Ω Y)) ∘
    ( map-pointed-map
      ( double-transpose-suspension-loop-adjunction
        ( sphere-Pointed-Type 1)
        ( Y)
        ( f)))
  htpy-double-transpose-comp-degree-pointed-map-sphere-3 x =
    ( htpy-eq
      ( ap
        ( map-pointed-map)
        ( naturality-domain-double-transpose-suspension-loop-adjunction Y
          ( pointed-map-power-nat-sphere-1 m)
          ( f)))
      ( x)) ∙
    ( htpy-power-nat-pointed-map-sphere-1-Ω
      ( Ω Y)
      ( double-transpose-suspension-loop-adjunction
        ( sphere-Pointed-Type 1)
        ( Y)
        ( f))
      ( m)
      ( x))
```

### The double transpose of a degree map

```agda
unit-double-transpose-sphere-3 :
  sphere-Pointed-Type 1 →∗ Ω (Ω (sphere-Pointed-Type 3))
unit-double-transpose-sphere-3 =
  double-transpose-suspension-loop-adjunction
    ( sphere-Pointed-Type 1)
    ( sphere-Pointed-Type 3)
    ( id-pointed-map)

htpy-double-transpose-degree-pointed-map-sphere-3 :
  (m : ℕ) →
  map-pointed-map
    ( double-transpose-suspension-loop-adjunction
      ( sphere-Pointed-Type 1)
      ( sphere-Pointed-Type 3)
      ( degree-pointed-map-sphere-3 m)) ~
  ( power-nat-Ω m (Ω (sphere-Pointed-Type 3))) ∘
  ( map-pointed-map unit-double-transpose-sphere-3)
htpy-double-transpose-degree-pointed-map-sphere-3 m x =
  ( htpy-eq
    ( ap
      ( map-pointed-map ∘
        double-transpose-suspension-loop-adjunction
          ( sphere-Pointed-Type 1)
          ( sphere-Pointed-Type 3))
      ( inv
        ( eq-pointed-htpy
          ( id-pointed-map ∘∗ degree-pointed-map-sphere-3 m)
          ( degree-pointed-map-sphere-3 m)
          ( left-unit-law-comp-pointed-map (degree-pointed-map-sphere-3 m)))))
    ( x)) ∙
  ( htpy-double-transpose-comp-degree-pointed-map-sphere-3
    ( sphere-Pointed-Type 3)
    ( id-pointed-map)
    ( m)
    ( x))
```

### Pointed endomaps of the 3-sphere with homotopic double transposes are equal

```agda
eq-htpy-double-transpose-sphere-3 :
  (f g : sphere-Pointed-Type 3 →∗ sphere-Pointed-Type 3) →
  map-pointed-map
    ( double-transpose-suspension-loop-adjunction
      ( sphere-Pointed-Type 1)
      ( sphere-Pointed-Type 3)
      ( f)) ~
  map-pointed-map
    ( double-transpose-suspension-loop-adjunction
      ( sphere-Pointed-Type 1)
      ( sphere-Pointed-Type 3)
      ( g)) →
  f ＝ g
eq-htpy-double-transpose-sphere-3 f g H =
  is-injective-is-equiv
    ( is-equiv-double-transpose-suspension-loop-adjunction
      ( sphere-Pointed-Type 1)
      ( sphere-Pointed-Type 3))
    ( eq-htpy-pointed-map-Ω
      ( double-transpose-suspension-loop-adjunction
        ( sphere-Pointed-Type 1)
        ( sphere-Pointed-Type 3)
        ( f))
      ( double-transpose-suspension-loop-adjunction
        ( sphere-Pointed-Type 1)
        ( sphere-Pointed-Type 3)
        ( g))
      ( H))
```

### The degree maps are multiplicative

```agda
abstract
  eq-comp-degree-pointed-map-sphere-3 :
    (u v : ℕ) →
    degree-pointed-map-sphere-3 u ∘∗ degree-pointed-map-sphere-3 v ＝
    degree-pointed-map-sphere-3 (u *ℕ v)
  eq-comp-degree-pointed-map-sphere-3 u v =
    eq-htpy-double-transpose-sphere-3
      ( degree-pointed-map-sphere-3 u ∘∗ degree-pointed-map-sphere-3 v)
      ( degree-pointed-map-sphere-3 (u *ℕ v))
      ( λ x →
        ( htpy-double-transpose-comp-degree-pointed-map-sphere-3
          ( sphere-Pointed-Type 3)
          ( degree-pointed-map-sphere-3 u)
          ( v)
          ( x)) ∙
        ( ap
          ( power-nat-Ω v (Ω (sphere-Pointed-Type 3)))
          ( htpy-double-transpose-degree-pointed-map-sphere-3 u x)) ∙
        ( inv
          ( power-nat-mul-Ω' u v
            ( Ω (sphere-Pointed-Type 3))
            ( map-pointed-map unit-double-transpose-sphere-3 x))) ∙
        ( inv (htpy-double-transpose-degree-pointed-map-sphere-3 (u *ℕ v) x)))

  eq-id-degree-pointed-map-sphere-3 :
    degree-pointed-map-sphere-3 1 ＝ id-pointed-map
  eq-id-degree-pointed-map-sphere-3 =
    eq-htpy-double-transpose-sphere-3
      ( degree-pointed-map-sphere-3 1)
      ( id-pointed-map)
      ( htpy-double-transpose-degree-pointed-map-sphere-3 1)

htpy-id-degree-map-sphere-3 : degree-map-sphere-3 1 ~ id
htpy-id-degree-map-sphere-3 =
  htpy-eq (ap map-pointed-map eq-id-degree-pointed-map-sphere-3)
```

### The degree maps are the power maps of any unital pointed multiplication on the 3-sphere

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) {Y : Pointed-Type l2}
  (μ : (Y ×∗ Y) →∗ Y) (U : unit-laws-pointed-mul-Pointed-Type Y μ)
  (f : suspension-Pointed-Type (suspension-Pointed-Type X) →∗ Y) (m : ℕ)
  where

  htpy-double-transpose-comp-power-pointed-mul-Pointed-Type :
    map-pointed-map
      ( double-transpose-suspension-loop-adjunction X Y
        ( power-pointed-mul-Pointed-Type μ m ∘∗ f)) ~
    ( power-nat-Ω m (Ω Y)) ∘
    ( map-pointed-map (double-transpose-suspension-loop-adjunction X Y f))
  htpy-double-transpose-comp-power-pointed-mul-Pointed-Type x =
    ( htpy-eq
      ( ap
        ( map-pointed-map)
        ( naturality-codomain-double-transpose-suspension-loop-adjunction X
          ( power-pointed-mul-Pointed-Type μ m)
          ( f)))
      ( x)) ∙
    ( ap
      ( λ h →
        map-Ω h
          ( map-pointed-map
            ( double-transpose-suspension-loop-adjunction X Y f)
            ( x)))
      ( eq-htpy-pointed-map-Ω
        ( pointed-map-Ω (power-pointed-mul-Pointed-Type μ m))
        ( pointed-map-power-nat-Ω m Y)
        ( compute-map-Ω-power-unital-pointed-mul μ U m))) ∙
    ( compute-map-Ω-power-nat-Ω Y m
      ( map-pointed-map
        ( double-transpose-suspension-loop-adjunction X Y f)
        ( x)))

module _
  (μ :
    (sphere-Pointed-Type 3 ×∗ sphere-Pointed-Type 3) →∗ sphere-Pointed-Type 3)
  (U : unit-laws-pointed-mul-Pointed-Type (sphere-Pointed-Type 3) μ)
  (m : ℕ)
  where

  abstract
    eq-power-pointed-mul-degree-pointed-map-sphere-3 :
      degree-pointed-map-sphere-3 m ＝ power-pointed-mul-Pointed-Type μ m
    eq-power-pointed-mul-degree-pointed-map-sphere-3 =
      eq-htpy-double-transpose-sphere-3
        ( degree-pointed-map-sphere-3 m)
        ( power-pointed-mul-Pointed-Type μ m)
        ( λ x →
          ( htpy-double-transpose-degree-pointed-map-sphere-3 m x) ∙
          ( inv
            ( htpy-double-transpose-comp-power-pointed-mul-Pointed-Type
              ( sphere-Pointed-Type 1)
              ( μ)
              ( U)
              ( id-pointed-map)
              ( m)
              ( x))))
```

### The action on loops of a degree map is a power map

This follows from the previous identification for the
[multiplication of the 3-sphere](synthetic-homotopy-theory.multiplication-3-sphere.md).

```agda
abstract
  compute-map-Ω-degree-pointed-map-sphere-3 :
    (m : ℕ) →
    map-Ω (degree-pointed-map-sphere-3 m) ~
    power-nat-Ω m (sphere-Pointed-Type 3)
  compute-map-Ω-degree-pointed-map-sphere-3 m q =
    ( ap
      ( λ h → map-Ω h q)
      ( eq-power-pointed-mul-degree-pointed-map-sphere-3
        ( pointed-map-mul-H-Space sphere-3-H-Space)
        ( unit-laws-pointed-map-mul-H-Space sphere-3-H-Space)
        ( m))) ∙
    ( compute-map-Ω-power-unital-pointed-mul
      ( pointed-map-mul-H-Space sphere-3-H-Space)
      ( unit-laws-pointed-map-mul-H-Space sphere-3-H-Space)
      ( m)
      ( q))
```

### Power-local types are local at the degree maps

```agda
module _
  (m : ℕ) {l : Level} (Z : UU l) (H : is-power-local m Z)
  where

  is-local-power-nat-sphere-1-is-power-local :
    is-local (map-pointed-map (pointed-map-power-nat-sphere-1 m)) Z
  is-local-power-nat-sphere-1-is-power-local =
    is-local-comp
      ( is-local-is-equiv
        ( map-pointed-equiv pointed-equiv-sphere-1-circle)
        ( is-equiv-map-pointed-equiv pointed-equiv-sphere-1-circle)
        ( Z))
      ( is-local-comp
        ( is-local-power-𝕊¹-is-power-local m Z H)
        ( is-local-is-equiv
          ( map-inv-pointed-equiv pointed-equiv-sphere-1-circle)
          ( is-equiv-map-inv-is-equiv
            ( is-equiv-map-pointed-equiv pointed-equiv-sphere-1-circle))
          ( Z)))

  is-local-degree-map-sphere-3-is-power-local :
    is-local (degree-map-sphere-3 m) Z
  is-local-degree-map-sphere-3-is-power-local =
    is-local-map-suspension-is-local-Id
      ( map-suspension (map-pointed-map (pointed-map-power-nat-sphere-1 m)))
      ( Z)
      ( λ x y →
        is-local-map-suspension-is-local-Id
          ( map-pointed-map (pointed-map-power-nat-sphere-1 m))
          ( x ＝ y)
          ( is-local-Id
            ( map-pointed-map (pointed-map-power-nat-sphere-1 m))
            ( is-local-Id
              ( map-pointed-map (pointed-map-power-nat-sphere-1 m))
              ( is-local-power-nat-sphere-1-is-power-local)
              ( x)
              ( y))))
```
