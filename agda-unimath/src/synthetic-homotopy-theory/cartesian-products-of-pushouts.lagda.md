# Cartesian products of pushouts with a type

```agda
module synthetic-homotopy-theory.cartesian-products-of-pushouts where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a [pushout](synthetic-homotopy-theory.universal-property-pushouts.md)
square

```text
        g
    S -----> B
    |        |
  f |        | j
    ∨      ⌜ ∨
    A -----> X
        i
```

and a type `Y`. Then the square

```text
              g × id
      S × Y ---------> B × Y
        |                |
 f × id |                | j × id
        ∨              ⌜ ∨
      A × Y ---------> X × Y
              i × id
```

is again a pushout square. Indeed, a
[cocone](synthetic-homotopy-theory.cocones-under-spans.md) with vertex `Z` under
the second span is the same as a cocone with vertex `Y → Z` under the first
span.

## Definitions

### The cocone on the cartesian product of a cocone with a type

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X) (Y : UU l5)
  where

  cocone-product-right :
    cocone (map-product f (id {A = Y})) (map-product g (id {A = Y})) (X × Y)
  pr1 cocone-product-right =
    map-product (horizontal-map-cocone f g c) id
  pr1 (pr2 cocone-product-right) =
    map-product (vertical-map-cocone f g c) id
  pr2 (pr2 cocone-product-right) (s , y) =
    ap (λ x → (x , y)) (coherence-square-cocone f g c s)
```

## Properties

### Cocones under the product span are cocones in a function type

```agda
module _
  {l1 l2 l3 l5 l6 : Level} {S : UU l1} {A : UU l2} {B : UU l3}
  (f : S → A) (g : S → B) (Y : UU l5) (Z : UU l6)
  where

  cocone-product-right-cocone-function-type :
    cocone f g (Y → Z) →
    cocone (map-product f (id {A = Y})) (map-product g (id {A = Y})) Z
  cocone-product-right-cocone-function-type (a , b , K) =
    ( ind-Σ a , ind-Σ b , ind-Σ (λ s → htpy-eq (K s)))

  abstract
    is-equiv-cocone-product-right-cocone-function-type :
      is-equiv cocone-product-right-cocone-function-type
    is-equiv-cocone-product-right-cocone-function-type =
      is-equiv-map-Σ _
        ( is-equiv-ind-Σ)
        ( λ a →
          is-equiv-map-Σ _
            ( is-equiv-ind-Σ)
            ( λ b →
              is-equiv-comp
                ( ind-Σ)
                ( map-Π (λ s → htpy-eq))
                ( is-equiv-map-Π-is-fiberwise-equiv
                  ( λ s → funext (a (f s)) (b (g s))))
                ( is-equiv-ind-Σ)))
```

### Cartesian products of pushouts with a type are pushouts

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X) (Y : UU l5)
  where

  compute-htpy-eq-ap-ev-pair :
    {l6 : Level} {Z : UU l6} (h : X × Y → Z) {x x' : X} (p : x ＝ x') (y : Y) →
    htpy-eq (ap (ev-pair h) p) y ＝ ap h (ap (λ x → (x , y)) p)
  compute-htpy-eq-ap-ev-pair h refl y = refl

  triangle-cocone-map-cocone-product-right :
    {l6 : Level} (Z : UU l6) →
    cocone-map
      ( map-product f id)
      ( map-product g id)
      ( cocone-product-right f g c Y) ~
    ( cocone-product-right-cocone-function-type f g Y Z) ∘
    ( cocone-map f g c) ∘
    ( ev-pair)
  triangle-cocone-map-cocone-product-right Z h =
    eq-pair-eq-fiber
      ( eq-pair-eq-fiber
        ( eq-htpy
          ( λ (s , y) →
            inv
              ( compute-htpy-eq-ap-ev-pair h
                ( coherence-square-cocone f g c s)
                ( y)))))

  abstract
    universal-property-pushout-cocone-product-right :
      universal-property-pushout f g c →
      universal-property-pushout
        ( map-product f id)
        ( map-product g id)
        ( cocone-product-right f g c Y)
    universal-property-pushout-cocone-product-right up-c Z =
      is-equiv-htpy
        ( ( cocone-product-right-cocone-function-type f g Y Z) ∘
          ( cocone-map f g c) ∘
          ( ev-pair))
        ( triangle-cocone-map-cocone-product-right Z)
        ( is-equiv-comp
          ( ( cocone-product-right-cocone-function-type f g Y Z) ∘
            ( cocone-map f g c))
          ( ev-pair)
          ( is-equiv-ev-pair)
          ( is-equiv-comp
            ( cocone-product-right-cocone-function-type f g Y Z)
            ( cocone-map f g c)
            ( up-c (Y → Z))
            ( is-equiv-cocone-product-right-cocone-function-type f g Y Z)))
```
