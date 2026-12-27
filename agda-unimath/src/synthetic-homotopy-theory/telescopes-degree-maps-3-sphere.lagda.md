# Telescopes of degree maps of the 3-sphere

```agda
module synthetic-homotopy-theory.telescopes-degree-maps-3-sphere where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.function-types
open import foundation.homotopies
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import orthogonal-factorization-systems.types-local-at-maps

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.degree-maps-3-sphere
open import synthetic-homotopy-theory.functoriality-sequential-colimits
open import synthetic-homotopy-theory.power-local-sequential-colimits
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.pullbacks-degree-maps-3-sphere
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.types-local-at-transition-maps-sequential-diagrams
```

</details>

## Idea

For a natural number `m`, the
{{#concept "telescope" Disambiguation="of a degree map of the 3-sphere" Agda=telescope-degree-map-sphere-3}}
`Tₘ` of the [degree map](synthetic-homotopy-theory.degree-maps-3-sphere.md)
`deg m` of the [3-sphere](synthetic-homotopy-theory.spheres.md) is the
[sequential colimit](synthetic-homotopy-theory.sequential-colimits.md) of the
[sequential diagram](synthetic-homotopy-theory.pullbacks-degree-maps-3-sphere.md)

```text
       deg m       deg m       deg m
  S³ --------> S³ --------> S³ --------> ⋯ .
```

We write `ηₘ : S³ → Tₘ` for its first inclusion. The telescope `Tₘ` is
[`m`-local](synthetic-homotopy-theory.power-local-types.md), and every `m`-local
type is [local](orthogonal-factorization-systems.types-local-at-maps.md) at
`ηₘ`. In other words, for every `m`-local type `Z` the precomposition map

```text
  - ∘ ηₘ : (Tₘ → Z) → (S³ → Z)
```

is an [equivalence](foundation-core.equivalences.md).

The degree maps `deg (mⁿ)` form a
[morphism](synthetic-homotopy-theory.morphisms-sequential-diagrams.md) from the
sequential diagram of `deg m'` to the sequential diagram of `deg (m · m')`,
which starts with `deg 1`. Since `deg 1` is the identity map, the induced map
`j : Tₘ' → Tₘₘ'` comes equipped with a
[homotopy](foundation-core.homotopies.md) `j ∘ ηₘ' ~ ηₘₘ'`.

## Definitions

### The telescope of a degree map of the 3-sphere

```agda
telescope-degree-map-sphere-3 : ℕ → UU lzero
telescope-degree-map-sphere-3 m =
  standard-sequential-colimit (sequential-diagram-degree-map-sphere-3 m)

inclusion-telescope-degree-map-sphere-3 :
  (m : ℕ) → sphere 3 → telescope-degree-map-sphere-3 m
inclusion-telescope-degree-map-sphere-3 m =
  first-map-cocone-sequential-diagram
    ( cocone-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 m))
```

### The maps between telescopes of degree maps of the 3-sphere

```agda
module _
  (m m' : ℕ)
  where

  map-telescope-degree-map-sphere-3 :
    telescope-degree-map-sphere-3 m' →
    telescope-degree-map-sphere-3 (m *ℕ m')
  map-telescope-degree-map-sphere-3 =
    map-hom-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 (m *ℕ m'))
      ( hom-exp-degree-map-sphere-3 m m')

  htpy-inclusion-map-telescope-degree-map-sphere-3 :
    map-telescope-degree-map-sphere-3 ∘
    inclusion-telescope-degree-map-sphere-3 m' ~
    inclusion-telescope-degree-map-sphere-3 (m *ℕ m')
  htpy-inclusion-map-telescope-degree-map-sphere-3 =
    ( htpy-htpy-cocone-map-hom-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 (m *ℕ m'))
      ( hom-exp-degree-map-sphere-3 m m')
      ( 0)) ∙h
    ( inclusion-telescope-degree-map-sphere-3 (m *ℕ m') ·l
      htpy-id-degree-map-sphere-3)
```

## Properties

### The telescope of `deg m` is `m`-local

```agda
is-power-local-telescope-degree-map-sphere-3 :
  (m : ℕ) → is-power-local m (telescope-degree-map-sphere-3 m)
is-power-local-telescope-degree-map-sphere-3 m =
  is-power-local-sequential-colimit-pointed-endomap
    ( sphere-Pointed-Type 3)
    ( degree-pointed-map-sphere-3 m)
    ( m)
    ( compute-map-Ω-degree-pointed-map-sphere-3 m)
    ( up-standard-sequential-colimit)
    ( is-0-connected-sphere-3)
```

### The telescope of `deg (m · m')` is `m`-local and `m'`-local

```agda
module _
  (m m' : ℕ)
  where

  is-power-local-right-factor-telescope-degree-map-sphere-3 :
    is-power-local m' (telescope-degree-map-sphere-3 (m *ℕ m'))
  is-power-local-right-factor-telescope-degree-map-sphere-3 =
    is-power-local-right-factor-mul m m'
      ( telescope-degree-map-sphere-3 (m *ℕ m'))
      ( is-power-local-telescope-degree-map-sphere-3 (m *ℕ m'))
```

### `m`-local types are local at the inclusion of the 3-sphere into the telescope of `deg m`

```agda
is-local-inclusion-telescope-degree-map-sphere-3-is-power-local :
  (m : ℕ) {l : Level} (Z : UU l) → is-power-local m Z →
  is-local (inclusion-telescope-degree-map-sphere-3 m) Z
is-local-inclusion-telescope-degree-map-sphere-3-is-power-local m Z H =
  is-local-first-map-cocone-sequential-colimit
    ( cocone-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 m))
    ( up-standard-sequential-colimit)
    ( Z)
    ( λ _ → is-local-degree-map-sphere-3-is-power-local m Z H)
```
