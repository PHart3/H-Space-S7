# Fiberwise colimits of dependent sequential diagrams

```agda
module synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.descent-data-sequential-colimits
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.shifts-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a
[dependent sequential diagram](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
`(B , b)` over a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)
`(A , a)`. For every `y : Aₙ` there is a sequential diagram

```text
                bₙ                      bₙ₊₁
  Bₙ y --------------> Bₙ₊₁ (aₙ y) --------------> Bₙ₊₂ (aₙ₊₁ (aₙ y)) ----> ⋯
```

which we call the
{{#concept "fiber sequential diagram" Disambiguation="of a dependent sequential diagram" Agda=fiber-sequential-diagram-dependent-sequential-diagram}}
of `B` at `y`. Following {{#cite SvDR20}}, we define its `k`-th type `C k n y`
by recursion on `k`, by

```text
  C 0 n y       := Bₙ y
  C (k + 1) n y := C k (n + 1) (aₙ y),
```

so that the fiber sequential diagram at `aₙ y` is the
[shift](synthetic-homotopy-theory.shifts-sequential-diagrams.md) of the fiber
sequential diagram at `y` by definition. Since shifting a sequential diagram
does not change its
[sequential colimit](synthetic-homotopy-theory.sequential-colimits.md), the
colimits `B∞ n y` of the fiber sequential diagrams form
[descent data](synthetic-homotopy-theory.descent-data-sequential-colimits.md)
for the sequential colimit of `A`. We call it the
{{#concept "fiberwise colimit" Disambiguation="of a dependent sequential diagram" Agda=descent-data-fiberwise-colimit-dependent-sequential-diagram}}
of `B`.

## Definitions

### The fiber sequential diagrams of a dependent sequential diagram

```agda
module _
  {l1 l2 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  where

  family-fiber-sequential-diagram-dependent-sequential-diagram :
    (k n : ℕ) → family-sequential-diagram A n → UU l2
  family-fiber-sequential-diagram-dependent-sequential-diagram zero-ℕ =
    family-dependent-sequential-diagram B
  family-fiber-sequential-diagram-dependent-sequential-diagram (succ-ℕ k) n y =
    family-fiber-sequential-diagram-dependent-sequential-diagram k
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)

  map-fiber-sequential-diagram-dependent-sequential-diagram :
    (k n : ℕ) (y : family-sequential-diagram A n) →
    family-fiber-sequential-diagram-dependent-sequential-diagram k n y →
    family-fiber-sequential-diagram-dependent-sequential-diagram (succ-ℕ k) n y
  map-fiber-sequential-diagram-dependent-sequential-diagram zero-ℕ =
    map-dependent-sequential-diagram B
  map-fiber-sequential-diagram-dependent-sequential-diagram (succ-ℕ k) n y =
    map-fiber-sequential-diagram-dependent-sequential-diagram k
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)

  fiber-sequential-diagram-dependent-sequential-diagram :
    (n : ℕ) → family-sequential-diagram A n → sequential-diagram l2
  pr1 (fiber-sequential-diagram-dependent-sequential-diagram n y) k =
    family-fiber-sequential-diagram-dependent-sequential-diagram k n y
  pr2 (fiber-sequential-diagram-dependent-sequential-diagram n y) k =
    map-fiber-sequential-diagram-dependent-sequential-diagram k n y
```

### The fiberwise colimit of a dependent sequential diagram

```agda
module _
  {l1 l2 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  where

  family-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) → family-sequential-diagram A n → UU l2
  family-fiberwise-colimit-dependent-sequential-diagram n y =
    standard-sequential-colimit
      ( fiber-sequential-diagram-dependent-sequential-diagram B n y)

  cocone-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    cocone-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram B n y)
      ( family-fiberwise-colimit-dependent-sequential-diagram n y)
  cocone-fiberwise-colimit-dependent-sequential-diagram n y =
    cocone-standard-sequential-colimit
      ( fiber-sequential-diagram-dependent-sequential-diagram B n y)

  shift-cocone-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    cocone-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram B
        ( succ-ℕ n)
        ( map-sequential-diagram A n y))
      ( family-fiberwise-colimit-dependent-sequential-diagram n y)
  shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y =
    shift-once-cocone-sequential-diagram
      ( cocone-fiberwise-colimit-dependent-sequential-diagram n y)

  up-shift-cocone-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    universal-property-sequential-colimit
      ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y)
  up-shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y =
    up-shift-cocone-sequential-diagram 1 up-standard-sequential-colimit

  map-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    family-fiberwise-colimit-dependent-sequential-diagram n y →
    family-fiberwise-colimit-dependent-sequential-diagram
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)
  map-fiberwise-colimit-dependent-sequential-diagram n y =
    map-universal-property-sequential-colimit
      ( up-shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y)
      ( cocone-fiberwise-colimit-dependent-sequential-diagram
        ( succ-ℕ n)
        ( map-sequential-diagram A n y))

  htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram
        ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y)
        ( map-fiberwise-colimit-dependent-sequential-diagram n y))
      ( cocone-fiberwise-colimit-dependent-sequential-diagram
        ( succ-ℕ n)
        ( map-sequential-diagram A n y))
  htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram n y =
    htpy-cocone-universal-property-sequential-colimit
      ( up-shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y)
      ( cocone-fiberwise-colimit-dependent-sequential-diagram
        ( succ-ℕ n)
        ( map-sequential-diagram A n y))

  abstract
    is-equiv-map-fiberwise-colimit-dependent-sequential-diagram :
      (n : ℕ) (y : family-sequential-diagram A n) →
      is-equiv (map-fiberwise-colimit-dependent-sequential-diagram n y)
    is-equiv-map-fiberwise-colimit-dependent-sequential-diagram n y =
      is-equiv-universal-property-sequential-colimit-universal-property-sequential-colimit
        ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y)
        ( cocone-fiberwise-colimit-dependent-sequential-diagram
          ( succ-ℕ n)
          ( map-sequential-diagram A n y))
        ( map-fiberwise-colimit-dependent-sequential-diagram n y)
        ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram n y)
        ( up-shift-cocone-fiberwise-colimit-dependent-sequential-diagram n y)
        ( up-standard-sequential-colimit)

  equiv-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    family-fiberwise-colimit-dependent-sequential-diagram n y ≃
    family-fiberwise-colimit-dependent-sequential-diagram
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)
  equiv-fiberwise-colimit-dependent-sequential-diagram n y =
    ( map-fiberwise-colimit-dependent-sequential-diagram n y ,
      is-equiv-map-fiberwise-colimit-dependent-sequential-diagram n y)

  descent-data-fiberwise-colimit-dependent-sequential-diagram :
    descent-data-sequential-colimit A l2
  pr1 descent-data-fiberwise-colimit-dependent-sequential-diagram =
    family-fiberwise-colimit-dependent-sequential-diagram
  pr2 descent-data-fiberwise-colimit-dependent-sequential-diagram =
    equiv-fiberwise-colimit-dependent-sequential-diagram
```

## References

{{#bibliography}}
