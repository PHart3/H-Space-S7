# Sequential colimits of null-homotopic maps

```agda
module synthetic-homotopy-theory.sequential-colimits-of-null-homotopic-maps where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.equivalences-contractible-types
open import foundation.homotopies
open import foundation.null-homotopic-maps
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
open import synthetic-homotopy-theory.zigzags-sequential-diagrams
```

</details>

## Idea

Consider a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md) `(A , a)`
in which every map `aₙ` is
[null-homotopic](foundation.null-homotopic-maps.md). Then the
[sequential colimit](synthetic-homotopy-theory.universal-property-sequential-colimits.md)
of `A` is [contractible](foundation-core.contractible-types.md). Indeed, the
null-homotopies give a
[zigzag](synthetic-homotopy-theory.zigzags-sequential-diagrams.md)

```text
  A₀ ------> A₁ ------> A₂ ------> ⋯
    \       ∧  \       ∧
     \     /    \     /
      ∨   /      ∨   /
       1 ------> 1 ------> ⋯
```

between `A` and the constant sequential diagram at the
[unit type](foundation.unit-type.md), whose sequential colimit is contractible.

## Properties

### The zigzag between a sequential diagram of null-homotopic maps and the constant sequential diagram at the unit type

```agda
module _
  {l : Level} (A : sequential-diagram l)
  (H : (n : ℕ) → is-null-homotopic-map (map-sequential-diagram A n))
  where

  zigzag-constant-unit-is-null-homotopic-map-sequential-diagram :
    zigzag-sequential-diagram A (constant-sequential-diagram unit)
  pr1 zigzag-constant-unit-is-null-homotopic-map-sequential-diagram n =
    terminal-map (family-sequential-diagram A n)
  pr1 (pr2 zigzag-constant-unit-is-null-homotopic-map-sequential-diagram) n _ =
    center-is-null-homotopic-map (H n)
  pr1 (pr2 (pr2 zigzag-constant-unit-is-null-homotopic-map-sequential-diagram))
    n =
    contraction-is-null-homotopic-map (H n)
  pr2 (pr2 (pr2 zigzag-constant-unit-is-null-homotopic-map-sequential-diagram))
    n =
    refl-htpy
```

### Sequential colimits of null-homotopic maps are contractible

```agda
module _
  {l1 l2 : Level} {A : sequential-diagram l1}
  {X : UU l2} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  (H : (n : ℕ) → is-null-homotopic-map (map-sequential-diagram A n))
  where

  abstract
    is-contr-sequential-colimit-is-null-homotopic-map-sequential-diagram :
      is-contr X
    is-contr-sequential-colimit-is-null-homotopic-map-sequential-diagram =
      is-contr-equiv
        ( standard-sequential-colimit (constant-sequential-diagram unit))
        ( equiv-colimit-zigzag-sequential-diagram A
          ( constant-sequential-diagram unit)
          ( up-c)
          ( up-standard-sequential-colimit)
          ( zigzag-constant-unit-is-null-homotopic-map-sequential-diagram A H))
        ( is-contr-sequential-colimit-is-contr-sequential-diagram
          ( up-standard-sequential-colimit)
          ( λ _ → is-contr-unit))
```
