# Finite Seifert types

```agda
module synthetic-homotopy-theory.finite-seifert-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers

open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-coproduct-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.type-arithmetic-unit-type
open import foundation.unit-type
open import foundation.universe-levels

open import structured-types.pointed-types

open import synthetic-homotopy-theory.cartesian-products-of-pushouts
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.pushouts-of-coproducts-of-spans
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-pushouts
open import synthetic-homotopy-theory.wedges-of-pointed-types
```

</details>

## Idea

The {{#concept "pants graph" Agda=pants-graph}} is the
[wedge](synthetic-homotopy-theory.wedges-of-pointed-types.md) `𝕊¹ ∨ 𝕊¹` of two
[circles](synthetic-homotopy-theory.circle.md). It has two generating loops `a`
and `b` at its base point, and three **boundary maps** `∂₁ ∂₂ ∂₃ : 𝕊¹ → 𝕊¹ ∨ 𝕊¹`
which send the loop of the circle to `a`, `b` and `(a ∙ b)⁻¹`, respectively.

For integers `p`, `q` and `r`, the
{{#concept "finite Seifert type" Agda=finite-Seifert-type}} `M(p , q , r)` is
obtained from the product `(𝕊¹ ∨ 𝕊¹) × 𝕊¹` of the pants graph with the circle by
filling its three boundary tori with circles {{#cite Yang26}}. More precisely,
it is the [pushout](synthetic-homotopy-theory.pushouts.md) of the span

```text
                  f                      g
  (𝕊¹ ∨ 𝕊¹) × 𝕊¹ <----- T + T + T -----> 𝕊¹ + 𝕊¹ + 𝕊¹,
```

where `T := 𝕊¹ × 𝕊¹`, the map `f` is `∂ᵢ × id` on the `i`-th torus, and the map
`g` is the sum of the
[maps from the torus to the circle](synthetic-homotopy-theory.power-maps-circle.md)
`[sᵢ , nᵢ]` for the three pairs `[1 , p]`, `[1 , q]` and `[1 - r , r]` of
exponents.

Equivalently, `M(p , q , r)` is obtained by three **successive fillings**,
i.e., by three successive pushouts along the spans

```text
        ∂ᵢ × id                [sᵢ , nᵢ]
  Mᵢ₋₁ <--------- 𝕊¹ × 𝕊¹ -----------> 𝕊¹
```

where `M₀ := (𝕊¹ ∨ 𝕊¹) × 𝕊¹`.

Since the pants graph is a pushout of two circles under a point, its product
with the circle is a pushout of two tori under a circle. By the pasting
property of pushouts, the first two fillings therefore amount to the pushout of
the span

```text
       t ↦ tᵖ        t ↦ tᑫ
  𝕊¹ <-------- 𝕊¹ --------> 𝕊¹.
```

## Definitions

### The pants graph

```agda
pants-graph-Pointed-Type : Pointed-Type lzero
pants-graph-Pointed-Type = 𝕊¹-Pointed-Type ∨∗ 𝕊¹-Pointed-Type

pants-graph : UU lzero
pants-graph = type-Pointed-Type pants-graph-Pointed-Type

point-pants-graph : pants-graph
point-pants-graph = point-Pointed-Type pants-graph-Pointed-Type

first-loop-pants-graph : type-Ω pants-graph-Pointed-Type
first-loop-pants-graph =
  ap (map-inl-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type) loop-𝕊¹

second-loop-pants-graph : type-Ω pants-graph-Pointed-Type
second-loop-pants-graph =
  ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type) ∙
  ( ( ap
      ( map-inr-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)
      ( loop-𝕊¹)) ∙
    ( inv (glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)))

third-loop-pants-graph : type-Ω pants-graph-Pointed-Type
third-loop-pants-graph =
  inv (first-loop-pants-graph ∙ second-loop-pants-graph)
```

### The boundary maps of the pants graph

```agda
first-boundary-map-pants-graph : 𝕊¹ → pants-graph
first-boundary-map-pants-graph =
  map-inl-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type

second-boundary-map-pants-graph : 𝕊¹ → pants-graph
second-boundary-map-pants-graph =
  map-inr-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type

third-boundary-map-pants-graph : 𝕊¹ → pants-graph
third-boundary-map-pants-graph =
  map-apply-universal-property-𝕊¹ point-pants-graph third-loop-pants-graph

compute-base-third-boundary-map-pants-graph :
  third-boundary-map-pants-graph base-𝕊¹ ＝ point-pants-graph
compute-base-third-boundary-map-pants-graph =
  base-universal-property-𝕊¹ point-pants-graph third-loop-pants-graph

compute-loop-third-boundary-map-pants-graph :
  ap third-boundary-map-pants-graph loop-𝕊¹ ∙
  compute-base-third-boundary-map-pants-graph ＝
  compute-base-third-boundary-map-pants-graph ∙ third-loop-pants-graph
compute-loop-third-boundary-map-pants-graph =
  loop-universal-property-𝕊¹ point-pants-graph third-loop-pants-graph
```

### The free loops of the boundary maps of the pants graph

```agda
has-free-loop-first-boundary-map-pants-graph :
  has-free-loop-map-𝕊¹
    ( first-boundary-map-pants-graph)
    ( point-pants-graph , first-loop-pants-graph)
pr1 has-free-loop-first-boundary-map-pants-graph = refl
pr2 has-free-loop-first-boundary-map-pants-graph = right-unit

has-free-loop-second-boundary-map-pants-graph :
  has-free-loop-map-𝕊¹
    ( second-boundary-map-pants-graph)
    ( point-pants-graph , second-loop-pants-graph)
pr1 has-free-loop-second-boundary-map-pants-graph =
  inv (glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)
pr2 has-free-loop-second-boundary-map-pants-graph =
  inv
    ( is-retraction-inv-concat
      ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)
      ( ( ap second-boundary-map-pants-graph loop-𝕊¹) ∙
        ( inv (glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type))))

has-free-loop-third-boundary-map-pants-graph :
  has-free-loop-map-𝕊¹
    ( third-boundary-map-pants-graph)
    ( point-pants-graph , third-loop-pants-graph)
pr1 has-free-loop-third-boundary-map-pants-graph =
  compute-base-third-boundary-map-pants-graph
pr2 has-free-loop-third-boundary-map-pants-graph =
  compute-loop-third-boundary-map-pants-graph
```

### The successive fillings of the product of the pants graph with the circle

```agda
module _
  (p : ℤ)
  where

  first-filling-finite-Seifert-type : UU lzero
  first-filling-finite-Seifert-type =
    pushout
      ( unit-map-torus-𝕊¹ p)
      ( map-product first-boundary-map-pants-graph (id {A = 𝕊¹}))

  inl-first-filling-finite-Seifert-type :
    𝕊¹ → first-filling-finite-Seifert-type
  inl-first-filling-finite-Seifert-type =
    inl-pushout
      ( unit-map-torus-𝕊¹ p)
      ( map-product first-boundary-map-pants-graph (id {A = 𝕊¹}))

  inr-first-filling-finite-Seifert-type :
    pants-graph × 𝕊¹ → first-filling-finite-Seifert-type
  inr-first-filling-finite-Seifert-type =
    inr-pushout
      ( unit-map-torus-𝕊¹ p)
      ( map-product first-boundary-map-pants-graph (id {A = 𝕊¹}))

  glue-first-filling-finite-Seifert-type :
    (x : 𝕊¹ × 𝕊¹) →
    inl-first-filling-finite-Seifert-type (unit-map-torus-𝕊¹ p x) ＝
    inr-first-filling-finite-Seifert-type
      ( map-product first-boundary-map-pants-graph id x)
  glue-first-filling-finite-Seifert-type =
    glue-pushout
      ( unit-map-torus-𝕊¹ p)
      ( map-product first-boundary-map-pants-graph (id {A = 𝕊¹}))

module _
  (p q : ℤ)
  where

  left-map-span-second-filling-finite-Seifert-type :
    𝕊¹ × 𝕊¹ → first-filling-finite-Seifert-type p
  left-map-span-second-filling-finite-Seifert-type =
    ( inr-first-filling-finite-Seifert-type p) ∘
    ( map-product second-boundary-map-pants-graph id)

  second-filling-finite-Seifert-type : UU lzero
  second-filling-finite-Seifert-type =
    pushout
      ( left-map-span-second-filling-finite-Seifert-type)
      ( unit-map-torus-𝕊¹ q)

  inl-second-filling-finite-Seifert-type :
    first-filling-finite-Seifert-type p → second-filling-finite-Seifert-type
  inl-second-filling-finite-Seifert-type =
    inl-pushout
      ( left-map-span-second-filling-finite-Seifert-type)
      ( unit-map-torus-𝕊¹ q)

  inr-second-filling-finite-Seifert-type :
    𝕊¹ → second-filling-finite-Seifert-type
  inr-second-filling-finite-Seifert-type =
    inr-pushout
      ( left-map-span-second-filling-finite-Seifert-type)
      ( unit-map-torus-𝕊¹ q)

  glue-second-filling-finite-Seifert-type :
    (x : 𝕊¹ × 𝕊¹) →
    inl-second-filling-finite-Seifert-type
      ( left-map-span-second-filling-finite-Seifert-type x) ＝
    inr-second-filling-finite-Seifert-type (unit-map-torus-𝕊¹ q x)
  glue-second-filling-finite-Seifert-type =
    glue-pushout
      ( left-map-span-second-filling-finite-Seifert-type)
      ( unit-map-torus-𝕊¹ q)

  map-product-pants-graph-second-filling-finite-Seifert-type :
    pants-graph × 𝕊¹ → second-filling-finite-Seifert-type
  map-product-pants-graph-second-filling-finite-Seifert-type =
    ( inl-second-filling-finite-Seifert-type) ∘
    ( inr-first-filling-finite-Seifert-type p)
```

### The third filling

```agda
module _
  (p q r : ℤ)
  where

  left-map-span-third-filling-finite-Seifert-type :
    𝕊¹ × 𝕊¹ → second-filling-finite-Seifert-type p q
  left-map-span-third-filling-finite-Seifert-type =
    ( map-product-pants-graph-second-filling-finite-Seifert-type p q) ∘
    ( map-product third-boundary-map-pants-graph id)

  right-map-span-third-filling-finite-Seifert-type : 𝕊¹ × 𝕊¹ → 𝕊¹
  right-map-span-third-filling-finite-Seifert-type =
    map-torus-𝕊¹ (one-ℤ -ℤ r) r

  third-filling-finite-Seifert-type : UU lzero
  third-filling-finite-Seifert-type =
    pushout
      ( left-map-span-third-filling-finite-Seifert-type)
      ( right-map-span-third-filling-finite-Seifert-type)
```

### Finite Seifert types

```agda
module _
  (p q r : ℤ)
  where

  left-map-span-finite-Seifert-type :
    ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹) → pants-graph × 𝕊¹
  left-map-span-finite-Seifert-type =
    rec-coproduct
      ( rec-coproduct
        ( map-product first-boundary-map-pants-graph id)
        ( map-product second-boundary-map-pants-graph id))
      ( map-product third-boundary-map-pants-graph id)

  right-map-span-finite-Seifert-type :
    ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹) → (𝕊¹ + 𝕊¹) + 𝕊¹
  right-map-span-finite-Seifert-type =
    map-coproduct
      ( map-coproduct (unit-map-torus-𝕊¹ p) (unit-map-torus-𝕊¹ q))
      ( map-torus-𝕊¹ (one-ℤ -ℤ r) r)

  finite-Seifert-type : UU lzero
  finite-Seifert-type =
    pushout
      ( left-map-span-finite-Seifert-type)
      ( right-map-span-finite-Seifert-type)

  inl-finite-Seifert-type : pants-graph × 𝕊¹ → finite-Seifert-type
  inl-finite-Seifert-type =
    inl-pushout
      ( left-map-span-finite-Seifert-type)
      ( right-map-span-finite-Seifert-type)

  inr-finite-Seifert-type : (𝕊¹ + 𝕊¹) + 𝕊¹ → finite-Seifert-type
  inr-finite-Seifert-type =
    inr-pushout
      ( left-map-span-finite-Seifert-type)
      ( right-map-span-finite-Seifert-type)
```

### The finite Seifert types `M(2 , 2 , 4)` and `M(2 , 3 , 4)`

```agda
finite-Seifert-type-2-2-4 : UU lzero
finite-Seifert-type-2-2-4 = finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4)

finite-Seifert-type-2-3-4 : UU lzero
finite-Seifert-type-2-3-4 = finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)
```

## Properties

### The pants graph is 0-connected

```agda
abstract
  is-0-connected-pants-graph : is-0-connected pants-graph
  is-0-connected-pants-graph =
    is-0-connected-mere-eq
      ( point-pants-graph)
      ( dependent-cogap
        ( point base-𝕊¹)
        ( point base-𝕊¹)
        ( ( λ t →
            map-trunc-Prop
              ( ap first-boundary-map-pants-graph)
              ( mere-eq-is-0-connected is-0-connected-𝕊¹ base-𝕊¹ t)) ,
          ( λ t →
            map-trunc-Prop
              ( λ α →
                ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type) ∙
                ( ap second-boundary-map-pants-graph α))
              ( mere-eq-is-0-connected is-0-connected-𝕊¹ base-𝕊¹ t)) ,
          ( λ _ → eq-is-prop is-prop-type-trunc-Prop)))
```

### The product of the pants graph with the circle is a pushout of two tori

```agda
inclusion-circle-torus : unit × 𝕊¹ → 𝕊¹ × 𝕊¹
inclusion-circle-torus = map-product (point base-𝕊¹) id

cocone-product-pants-graph-𝕊¹ :
  cocone inclusion-circle-torus inclusion-circle-torus (pants-graph × 𝕊¹)
cocone-product-pants-graph-𝕊¹ =
  cocone-product-right
    ( point base-𝕊¹)
    ( point base-𝕊¹)
    ( cocone-pushout (point base-𝕊¹) (point base-𝕊¹))
    ( 𝕊¹)

up-product-pants-graph-𝕊¹ :
  universal-property-pushout
    ( inclusion-circle-torus)
    ( inclusion-circle-torus)
    ( cocone-product-pants-graph-𝕊¹)
up-product-pants-graph-𝕊¹ =
  universal-property-pushout-cocone-product-right
    ( point base-𝕊¹)
    ( point base-𝕊¹)
    ( cocone-pushout (point base-𝕊¹) (point base-𝕊¹))
    ( 𝕊¹)
    ( up-pushout (point base-𝕊¹) (point base-𝕊¹))
```

### The second filling is a pushout of two circles

```agda
module _
  (p q : ℤ)
  where

  cocone-unit-second-filling-finite-Seifert-type :
    cocone
      ( unit-map-torus-𝕊¹ p ∘ inclusion-circle-torus)
      ( unit-map-torus-𝕊¹ q ∘ inclusion-circle-torus)
      ( second-filling-finite-Seifert-type p q)
  cocone-unit-second-filling-finite-Seifert-type =
    cocone-comp-horizontal
      ( unit-map-torus-𝕊¹ p ∘ inclusion-circle-torus)
      ( inclusion-circle-torus)
      ( unit-map-torus-𝕊¹ q)
      ( cocone-comp-vertical
        ( inclusion-circle-torus)
        ( inclusion-circle-torus)
        ( unit-map-torus-𝕊¹ p)
        ( cocone-product-pants-graph-𝕊¹)
        ( cocone-pushout
          ( unit-map-torus-𝕊¹ p)
          ( map-product first-boundary-map-pants-graph id)))
      ( cocone-pushout
        ( left-map-span-second-filling-finite-Seifert-type p q)
        ( unit-map-torus-𝕊¹ q))

  up-unit-second-filling-finite-Seifert-type :
    universal-property-pushout
      ( unit-map-torus-𝕊¹ p ∘ inclusion-circle-torus)
      ( unit-map-torus-𝕊¹ q ∘ inclusion-circle-torus)
      ( cocone-unit-second-filling-finite-Seifert-type)
  up-unit-second-filling-finite-Seifert-type =
    universal-property-pushout-rectangle-universal-property-pushout-right
      ( unit-map-torus-𝕊¹ p ∘ inclusion-circle-torus)
      ( inclusion-circle-torus)
      ( unit-map-torus-𝕊¹ q)
      ( cocone-comp-vertical
        ( inclusion-circle-torus)
        ( inclusion-circle-torus)
        ( unit-map-torus-𝕊¹ p)
        ( cocone-product-pants-graph-𝕊¹)
        ( cocone-pushout
          ( unit-map-torus-𝕊¹ p)
          ( map-product first-boundary-map-pants-graph id)))
      ( cocone-pushout
        ( left-map-span-second-filling-finite-Seifert-type p q)
        ( unit-map-torus-𝕊¹ q))
      ( universal-property-pushout-rectangle-universal-property-pushout-top
        ( inclusion-circle-torus)
        ( inclusion-circle-torus)
        ( unit-map-torus-𝕊¹ p)
        ( cocone-product-pants-graph-𝕊¹)
        ( cocone-pushout
          ( unit-map-torus-𝕊¹ p)
          ( map-product first-boundary-map-pants-graph id))
        ( up-product-pants-graph-𝕊¹)
        ( up-pushout
          ( unit-map-torus-𝕊¹ p)
          ( map-product first-boundary-map-pants-graph id)))
      ( up-pushout
        ( left-map-span-second-filling-finite-Seifert-type p q)
        ( unit-map-torus-𝕊¹ q))

  left-map-span-circles-second-filling-finite-Seifert-type : 𝕊¹ → 𝕊¹
  left-map-span-circles-second-filling-finite-Seifert-type t =
    unit-map-torus-𝕊¹ p (base-𝕊¹ , t)

  right-map-span-circles-second-filling-finite-Seifert-type : 𝕊¹ → 𝕊¹
  right-map-span-circles-second-filling-finite-Seifert-type t =
    unit-map-torus-𝕊¹ q (base-𝕊¹ , t)

  cocone-second-filling-finite-Seifert-type :
    cocone
      ( left-map-span-circles-second-filling-finite-Seifert-type)
      ( right-map-span-circles-second-filling-finite-Seifert-type)
      ( second-filling-finite-Seifert-type p q)
  cocone-second-filling-finite-Seifert-type =
    comp-cocone-hom-span
      ( unit-map-torus-𝕊¹ p ∘ inclusion-circle-torus)
      ( unit-map-torus-𝕊¹ q ∘ inclusion-circle-torus)
      ( left-map-span-circles-second-filling-finite-Seifert-type)
      ( right-map-span-circles-second-filling-finite-Seifert-type)
      ( id)
      ( id)
      ( map-inv-left-unit-law-product)
      ( cocone-unit-second-filling-finite-Seifert-type)
      ( refl-htpy)
      ( refl-htpy)

  up-second-filling-finite-Seifert-type :
    universal-property-pushout
      ( left-map-span-circles-second-filling-finite-Seifert-type)
      ( right-map-span-circles-second-filling-finite-Seifert-type)
      ( cocone-second-filling-finite-Seifert-type)
  up-second-filling-finite-Seifert-type =
    universal-property-pushout-extended-by-equivalences
      ( unit-map-torus-𝕊¹ p ∘ inclusion-circle-torus)
      ( unit-map-torus-𝕊¹ q ∘ inclusion-circle-torus)
      ( left-map-span-circles-second-filling-finite-Seifert-type)
      ( right-map-span-circles-second-filling-finite-Seifert-type)
      ( id)
      ( id)
      ( map-inv-left-unit-law-product)
      ( cocone-unit-second-filling-finite-Seifert-type)
      ( up-unit-second-filling-finite-Seifert-type)
      ( refl-htpy)
      ( refl-htpy)
      ( is-equiv-id)
      ( is-equiv-id)
      ( is-equiv-map-inv-left-unit-law-product)
```

### The pants graph is a bouquet of two circles

The pants graph satisfies the
[universal property of the bouquet of circles](synthetic-homotopy-theory.universal-property-bouquets-of-circles.md)
indexed by `1 + 1`, with its base point and its first two loops.

```agda
bouquet-structure-pants-graph : bouquet-structure (unit + unit) pants-graph
bouquet-structure-pants-graph =
  wedge-bouquet-structure bouquet-structure-𝕊¹ bouquet-structure-𝕊¹

up-bouquet-structure-pants-graph :
  universal-property-bouquet-of-circles bouquet-structure-pants-graph
up-bouquet-structure-pants-graph =
  up-wedge-bouquet-structure
    ( bouquet-structure-𝕊¹)
    ( bouquet-structure-𝕊¹)
    ( up-bouquet-structure-𝕊¹)
    ( up-bouquet-structure-𝕊¹)
```

### The third filling is a pushout of the span of a finite Seifert type

The third filling is obtained by attaching three circles one at a time, so it
is a
[pushout of the coproduct of the three spans](synthetic-homotopy-theory.pushouts-of-coproducts-of-spans.md).

```agda
module _
  (p q r : ℤ)
  where

  cocone-first-filling-finite-Seifert-type :
    cocone
      ( map-product first-boundary-map-pants-graph (id {A = 𝕊¹}))
      ( unit-map-torus-𝕊¹ p)
      ( first-filling-finite-Seifert-type p)
  cocone-first-filling-finite-Seifert-type =
    swap-cocone
      ( unit-map-torus-𝕊¹ p)
      ( map-product first-boundary-map-pants-graph id)
      ( first-filling-finite-Seifert-type p)
      ( cocone-pushout
        ( unit-map-torus-𝕊¹ p)
        ( map-product first-boundary-map-pants-graph id))

  cocone-two-tori-second-filling-finite-Seifert-type :
    cocone
      ( rec-coproduct
        ( map-product first-boundary-map-pants-graph (id {A = 𝕊¹}))
        ( map-product second-boundary-map-pants-graph id))
      ( map-coproduct (unit-map-torus-𝕊¹ p) (unit-map-torus-𝕊¹ q))
      ( second-filling-finite-Seifert-type p q)
  cocone-two-tori-second-filling-finite-Seifert-type =
    cocone-coproduct-span
      ( rec-coproduct
        ( map-product first-boundary-map-pants-graph id)
        ( map-product second-boundary-map-pants-graph id))
      ( unit-map-torus-𝕊¹ p)
      ( unit-map-torus-𝕊¹ q)
      ( cocone-first-filling-finite-Seifert-type)
      ( cocone-pushout
        ( left-map-span-second-filling-finite-Seifert-type p q)
        ( unit-map-torus-𝕊¹ q))

  cocone-third-filling-finite-Seifert-type :
    cocone
      ( left-map-span-finite-Seifert-type p q r)
      ( right-map-span-finite-Seifert-type p q r)
      ( third-filling-finite-Seifert-type p q r)
  cocone-third-filling-finite-Seifert-type =
    cocone-coproduct-span
      ( left-map-span-finite-Seifert-type p q r)
      ( map-coproduct (unit-map-torus-𝕊¹ p) (unit-map-torus-𝕊¹ q))
      ( map-torus-𝕊¹ (one-ℤ -ℤ r) r)
      ( cocone-two-tori-second-filling-finite-Seifert-type)
      ( cocone-pushout
        ( left-map-span-third-filling-finite-Seifert-type p q r)
        ( right-map-span-third-filling-finite-Seifert-type p q r))

  abstract
    up-cocone-third-filling-finite-Seifert-type :
      universal-property-pushout
        ( left-map-span-finite-Seifert-type p q r)
        ( right-map-span-finite-Seifert-type p q r)
        ( cocone-third-filling-finite-Seifert-type)
    up-cocone-third-filling-finite-Seifert-type =
      up-cocone-coproduct-span
        ( left-map-span-finite-Seifert-type p q r)
        ( map-coproduct (unit-map-torus-𝕊¹ p) (unit-map-torus-𝕊¹ q))
        ( map-torus-𝕊¹ (one-ℤ -ℤ r) r)
        ( cocone-two-tori-second-filling-finite-Seifert-type)
        ( cocone-pushout
          ( left-map-span-third-filling-finite-Seifert-type p q r)
          ( right-map-span-third-filling-finite-Seifert-type p q r))
        ( up-cocone-coproduct-span
          ( rec-coproduct
            ( map-product first-boundary-map-pants-graph id)
            ( map-product second-boundary-map-pants-graph id))
          ( unit-map-torus-𝕊¹ p)
          ( unit-map-torus-𝕊¹ q)
          ( cocone-first-filling-finite-Seifert-type)
          ( cocone-pushout
            ( left-map-span-second-filling-finite-Seifert-type p q)
            ( unit-map-torus-𝕊¹ q))
          ( universal-property-pushout-swap-cocone-universal-property-pushout
            ( unit-map-torus-𝕊¹ p)
            ( map-product first-boundary-map-pants-graph id)
            ( first-filling-finite-Seifert-type p)
            ( cocone-pushout
              ( unit-map-torus-𝕊¹ p)
              ( map-product first-boundary-map-pants-graph id))
            ( up-pushout
              ( unit-map-torus-𝕊¹ p)
              ( map-product first-boundary-map-pants-graph id)))
          ( up-pushout
            ( left-map-span-second-filling-finite-Seifert-type p q)
            ( unit-map-torus-𝕊¹ q)))
        ( up-pushout
          ( left-map-span-third-filling-finite-Seifert-type p q r)
          ( right-map-span-third-filling-finite-Seifert-type p q r))

  map-compute-third-filling-finite-Seifert-type :
    finite-Seifert-type p q r → third-filling-finite-Seifert-type p q r
  map-compute-third-filling-finite-Seifert-type =
    cogap
      ( left-map-span-finite-Seifert-type p q r)
      ( right-map-span-finite-Seifert-type p q r)
      ( cocone-third-filling-finite-Seifert-type)

  abstract
    is-equiv-map-compute-third-filling-finite-Seifert-type :
      is-equiv map-compute-third-filling-finite-Seifert-type
    is-equiv-map-compute-third-filling-finite-Seifert-type =
      is-equiv-up-pushout-up-pushout
        ( left-map-span-finite-Seifert-type p q r)
        ( right-map-span-finite-Seifert-type p q r)
        ( cocone-pushout
          ( left-map-span-finite-Seifert-type p q r)
          ( right-map-span-finite-Seifert-type p q r))
        ( cocone-third-filling-finite-Seifert-type)
        ( map-compute-third-filling-finite-Seifert-type)
        ( htpy-compute-cogap
          ( left-map-span-finite-Seifert-type p q r)
          ( right-map-span-finite-Seifert-type p q r)
          ( cocone-third-filling-finite-Seifert-type))
        ( up-pushout
          ( left-map-span-finite-Seifert-type p q r)
          ( right-map-span-finite-Seifert-type p q r))
        ( up-cocone-third-filling-finite-Seifert-type)

  compute-third-filling-finite-Seifert-type :
    finite-Seifert-type p q r ≃ third-filling-finite-Seifert-type p q r
  compute-third-filling-finite-Seifert-type =
    ( map-compute-third-filling-finite-Seifert-type ,
      is-equiv-map-compute-third-filling-finite-Seifert-type)

  compute-inr-map-compute-third-filling-finite-Seifert-type :
    map-compute-third-filling-finite-Seifert-type ∘
    inr-finite-Seifert-type p q r ~
    vertical-map-cocone
      ( left-map-span-finite-Seifert-type p q r)
      ( right-map-span-finite-Seifert-type p q r)
      ( cocone-third-filling-finite-Seifert-type)
  compute-inr-map-compute-third-filling-finite-Seifert-type =
    compute-inr-cogap
      ( left-map-span-finite-Seifert-type p q r)
      ( right-map-span-finite-Seifert-type p q r)
      ( cocone-third-filling-finite-Seifert-type)
```

## References

{{#bibliography}}
