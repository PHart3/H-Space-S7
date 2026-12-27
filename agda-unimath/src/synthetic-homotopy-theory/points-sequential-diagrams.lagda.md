# Points of sequential diagrams

```agda
module synthetic-homotopy-theory.points-sequential-diagrams where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.sequential-diagrams
```

</details>

## Idea

A {{#concept "point" Disambiguation="of a sequential diagram" Agda=point-sequential-diagram}}
of a [sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)
`(A , a)` consists of a sequence of elements `p n : Aₙ` equipped with
[identifications](foundation-core.identity-types.md)
`α n : aₙ (p n) ＝ p (n + 1)`. Equivalently, it is a morphism from the terminal
sequential diagram to `A`.

A point `p` of `A` determines the
[dependent sequential diagram](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
`Bₙ y := (p n ＝ y)` over `A`, whose maps send an identification `q : p n ＝ y` to
the concatenation of the inverse of `α n` with `ap aₙ q`.

## Definitions

### Points of sequential diagrams

```agda
module _
  {l : Level} (A : sequential-diagram l)
  where

  point-sequential-diagram : UU l
  point-sequential-diagram =
    Σ ( (n : ℕ) → family-sequential-diagram A n)
      ( λ p → (n : ℕ) → map-sequential-diagram A n (p n) ＝ p (succ-ℕ n))

module _
  {l : Level} (A : sequential-diagram l) (p : point-sequential-diagram A)
  where

  element-point-sequential-diagram : (n : ℕ) → family-sequential-diagram A n
  element-point-sequential-diagram = pr1 p

  coherence-point-sequential-diagram :
    (n : ℕ) →
    map-sequential-diagram A n (element-point-sequential-diagram n) ＝
    element-point-sequential-diagram (succ-ℕ n)
  coherence-point-sequential-diagram = pr2 p
```

### The dependent sequential diagram of identifications with a point

```agda
module _
  {l1 : Level} (A : sequential-diagram l1) (p∗ : point-sequential-diagram A)
  (let p = element-point-sequential-diagram A p∗)
  (let α = coherence-point-sequential-diagram A p∗)
  where

  dependent-sequential-diagram-Id-point-sequential-diagram :
    dependent-sequential-diagram A l1
  pr1 dependent-sequential-diagram-Id-point-sequential-diagram n y = p n ＝ y
  pr2 dependent-sequential-diagram-Id-point-sequential-diagram n y q =
    inv (α n) ∙ ap (map-sequential-diagram A n) q
```
