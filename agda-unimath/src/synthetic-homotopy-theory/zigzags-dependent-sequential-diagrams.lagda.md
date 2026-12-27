# Zigzags between dependent sequential diagrams

```agda
module synthetic-homotopy-theory.zigzags-dependent-sequential-diagrams where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.cartesian-product-types
open import foundation.commuting-triangles-of-maps
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.equivalences-contractible-types
open import foundation.null-homotopic-maps
open import foundation.universe-levels

open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.sequential-colimits-of-null-homotopic-maps
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.zigzags-sequential-diagrams
```

</details>

## Idea

Consider two
[dependent sequential diagrams](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
`(B , b)` and `(C , c)` over a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)
`(A , a)`. A
{{#concept "zigzag" Disambiguation="between dependent sequential diagrams" Agda=zigzag-dependent-sequential-diagram}}
between `B` and `C` consists of families of maps

```text
  fₙ y : Bₙ y → Cₙ y        gₙ y : Cₙ y → Bₙ₊₁ (aₙ y)
```

and [homotopies](foundation-core.homotopies.md) `bₙ y ~ gₙ y ∘ fₙ y` and
`cₙ y ~ fₙ₊₁ (aₙ y) ∘ gₙ y`. A zigzag between `B` and `C` restricts to a
[zigzag](synthetic-homotopy-theory.zigzags-sequential-diagrams.md) between the
[fiber sequential diagrams](synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams.md)

```text
  Bₙ y ----> Bₙ₊₁ (aₙ y) ----> Bₙ₊₂ (aₙ₊₁ (aₙ y)) ----> ⋯
```

of `B` and `C` at every `y : Aₙ`, so these have
[equivalent](foundation-core.equivalences.md)
[sequential colimits](synthetic-homotopy-theory.universal-property-sequential-colimits.md).
In particular, if the maps of `C` are
[null-homotopic](foundation.null-homotopic-maps.md), then the sequential
colimits of the fiber sequential diagrams of `B` are
[contractible](foundation-core.contractible-types.md).

## Definitions

### Zigzags between dependent sequential diagrams

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  (C : dependent-sequential-diagram A l3)
  where

  zigzag-dependent-sequential-diagram : UU (l1 ⊔ l2 ⊔ l3)
  zigzag-dependent-sequential-diagram =
    Σ ( (n : ℕ) (y : family-sequential-diagram A n) →
        family-dependent-sequential-diagram B n y →
        family-dependent-sequential-diagram C n y)
      ( λ f →
        Σ ( (n : ℕ) (y : family-sequential-diagram A n) →
            family-dependent-sequential-diagram C n y →
            family-dependent-sequential-diagram B
              ( succ-ℕ n)
              ( map-sequential-diagram A n y))
          ( λ g →
            ( (n : ℕ) (y : family-sequential-diagram A n) →
              coherence-triangle-maps
                ( map-dependent-sequential-diagram B n y)
                ( g n y)
                ( f n y)) ×
            ( (n : ℕ) (y : family-sequential-diagram A n) →
              coherence-triangle-maps
                ( map-dependent-sequential-diagram C n y)
                ( f (succ-ℕ n) (map-sequential-diagram A n y))
                ( g n y))))

module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  {B : dependent-sequential-diagram A l2}
  {C : dependent-sequential-diagram A l3}
  (z : zigzag-dependent-sequential-diagram B C)
  where

  map-zigzag-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    family-dependent-sequential-diagram B n y →
    family-dependent-sequential-diagram C n y
  map-zigzag-dependent-sequential-diagram = pr1 z

  inv-map-zigzag-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    family-dependent-sequential-diagram C n y →
    family-dependent-sequential-diagram B
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)
  inv-map-zigzag-dependent-sequential-diagram = pr1 (pr2 z)

  upper-triangle-zigzag-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    coherence-triangle-maps
      ( map-dependent-sequential-diagram B n y)
      ( inv-map-zigzag-dependent-sequential-diagram n y)
      ( map-zigzag-dependent-sequential-diagram n y)
  upper-triangle-zigzag-dependent-sequential-diagram = pr1 (pr2 (pr2 z))

  lower-triangle-zigzag-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    coherence-triangle-maps
      ( map-dependent-sequential-diagram C n y)
      ( map-zigzag-dependent-sequential-diagram
        ( succ-ℕ n)
        ( map-sequential-diagram A n y))
      ( inv-map-zigzag-dependent-sequential-diagram n y)
  lower-triangle-zigzag-dependent-sequential-diagram = pr2 (pr2 (pr2 z))
```

## Properties

### A zigzag between dependent sequential diagrams restricts to zigzags between the fiber sequential diagrams

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  {B : dependent-sequential-diagram A l2}
  {C : dependent-sequential-diagram A l3}
  (z : zigzag-dependent-sequential-diagram B C)
  where

  map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram :
    (k n : ℕ) (y : family-sequential-diagram A n) →
    family-fiber-sequential-diagram-dependent-sequential-diagram B k n y →
    family-fiber-sequential-diagram-dependent-sequential-diagram C k n y
  map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    zero-ℕ =
    map-zigzag-dependent-sequential-diagram z
  map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    ( succ-ℕ k) n y =
    map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram k
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)

  inv-map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram :
    (k n : ℕ) (y : family-sequential-diagram A n) →
    family-fiber-sequential-diagram-dependent-sequential-diagram C k n y →
    family-fiber-sequential-diagram-dependent-sequential-diagram B
      ( succ-ℕ k)
      ( n)
      ( y)
  inv-map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    zero-ℕ =
    inv-map-zigzag-dependent-sequential-diagram z
  inv-map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    ( succ-ℕ k) n y =
    inv-map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
      ( k)
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)

  upper-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram :
    (k n : ℕ) (y : family-sequential-diagram A n) →
    coherence-triangle-maps
      ( map-fiber-sequential-diagram-dependent-sequential-diagram B k n y)
      ( inv-map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
        ( k)
        ( n)
        ( y))
      ( map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
        ( k)
        ( n)
        ( y))
  upper-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    zero-ℕ =
    upper-triangle-zigzag-dependent-sequential-diagram z
  upper-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    ( succ-ℕ k) n y =
    upper-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
      ( k)
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)

  lower-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram :
    (k n : ℕ) (y : family-sequential-diagram A n) →
    coherence-triangle-maps
      ( map-fiber-sequential-diagram-dependent-sequential-diagram C k n y)
      ( map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
        ( succ-ℕ k)
        ( n)
        ( y))
      ( inv-map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
        ( k)
        ( n)
        ( y))
  lower-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    zero-ℕ =
    lower-triangle-zigzag-dependent-sequential-diagram z
  lower-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
    ( succ-ℕ k) n y =
    lower-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
      ( k)
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)

  zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    zigzag-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram B n y)
      ( fiber-sequential-diagram-dependent-sequential-diagram C n y)
  pr1 (zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram n y)
    k =
    map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
      ( k)
      ( n)
      ( y)
  pr1
    ( pr2
      ( zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
        n y))
    k =
    inv-map-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
      ( k)
      ( n)
      ( y)
  pr1
    ( pr2
      ( pr2
        ( zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
          n y)))
    k =
    upper-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
      ( k)
      ( n)
      ( y)
  pr2
    ( pr2
      ( pr2
        ( zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
          n y)))
    k =
    lower-triangle-zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
      ( k)
      ( n)
      ( y)
```

### The maps of the fiber sequential diagrams of a dependent sequential diagram of null-homotopic maps are null-homotopic

```agda
module _
  {l1 l2 : Level} {A : sequential-diagram l1}
  (C : dependent-sequential-diagram A l2)
  (H :
    (n : ℕ) (y : family-sequential-diagram A n) →
    is-null-homotopic-map (map-dependent-sequential-diagram C n y))
  where

  is-null-homotopic-map-fiber-sequential-diagram-dependent-sequential-diagram :
    (k n : ℕ) (y : family-sequential-diagram A n) →
    is-null-homotopic-map
      ( map-fiber-sequential-diagram-dependent-sequential-diagram C k n y)
  is-null-homotopic-map-fiber-sequential-diagram-dependent-sequential-diagram
    zero-ℕ =
    H
  is-null-homotopic-map-fiber-sequential-diagram-dependent-sequential-diagram
    ( succ-ℕ k) n y =
    is-null-homotopic-map-fiber-sequential-diagram-dependent-sequential-diagram
      ( k)
      ( succ-ℕ n)
      ( map-sequential-diagram A n y)
```

### Fiber sequential diagrams with a zigzag to null-homotopic maps have contractible sequential colimits

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  {B : dependent-sequential-diagram A l2}
  {C : dependent-sequential-diagram A l3}
  (z : zigzag-dependent-sequential-diagram B C)
  (H :
    (n : ℕ) (y : family-sequential-diagram A n) →
    is-null-homotopic-map (map-dependent-sequential-diagram C n y))
  (n : ℕ) (y : family-sequential-diagram A n)
  where

  abstract
    is-contr-standard-sequential-colimit-fiber-sequential-diagram-zigzag-is-null-homotopic-map-dependent-sequential-diagram :
      is-contr
        ( standard-sequential-colimit
          ( fiber-sequential-diagram-dependent-sequential-diagram B n y))
    is-contr-standard-sequential-colimit-fiber-sequential-diagram-zigzag-is-null-homotopic-map-dependent-sequential-diagram =
      is-contr-equiv
        ( standard-sequential-colimit
          ( fiber-sequential-diagram-dependent-sequential-diagram C n y))
        ( equiv-colimit-zigzag-sequential-diagram
          ( fiber-sequential-diagram-dependent-sequential-diagram B n y)
          ( fiber-sequential-diagram-dependent-sequential-diagram C n y)
          ( up-standard-sequential-colimit)
          ( up-standard-sequential-colimit)
          ( zigzag-fiber-sequential-diagram-zigzag-dependent-sequential-diagram
            ( z)
            ( n)
            ( y)))
        ( is-contr-sequential-colimit-is-null-homotopic-map-sequential-diagram
          ( up-standard-sequential-colimit)
          ( λ k →
            is-null-homotopic-map-fiber-sequential-diagram-dependent-sequential-diagram
              ( C)
              ( H)
              ( k)
              ( n)
              ( y)))
```
