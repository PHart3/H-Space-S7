# The total space of the three-sheeted cover of `M(2,3,4)` as a pushout of three tori

```agda
module synthetic-homotopy-theory.three-fillings-total-space-three-sheeted-cover-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers

open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.coproduct-types
open import foundation.decidable-equality
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-coproduct-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.attaching-disks-along-maps-out-of-circle
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.fillings-three-sheeted-covers-circle
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.pushouts-of-coproducts-of-spans
open import synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.unit-fillings-products-with-circle
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

The total space of the
[three-sheeted cover](synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4.md)
of the [finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2,3,4)` is a [pushout](synthetic-homotopy-theory.pushouts.md) of five tori
and five circles under `W̃ × 𝕊¹`, where `W̃` is a bouquet of four circles
`ξ₁ , ξ₂ , ξ₃ , ξ₄`. The five tori are attached along the loops

|           | `A₀`      | `A₂`      | `B₀`      | `C₁`             | `C₀`       |
| --------- | --------- | --------- | --------- | ---------------- | ---------- |
| loop      | `ξ₁`      | `ξ₃`      | `ξ₄ ξ₂`   | `ξ₄⁻¹ ξ₃⁻¹ ξ₁⁻¹` | `ξ₂⁻¹`     |
| right map | `[1 , 1]` | `[1 , 2]` | `[1 , 1]` | `[-3 , 2]`       | `[-3 , 4]` |

of `W̃`. In this file we cancel the two tori `A₀` and `B₀`, following
{{#cite Yang26}}.

The loops `ξ₁`, `ξ₄ ξ₂`, `ξ₃`, `ξ₄` form a second basis of `W̃`, i.e., the
bouquet structure consisting of these loops again satisfies the
[universal property of the bouquet of circles](synthetic-homotopy-theory.universal-property-bouquets-of-circles.md).
Hence the type `U` obtained from `W̃` by
[attaching disks](synthetic-homotopy-theory.attaching-disks-along-maps-out-of-circle.md)
along the circles of `A₀` and `B₀` is a bouquet of two circles `a` and `b`, the
images of `ξ₃` and `ξ₄`. Let `χ : W̃ → 𝕊¹` be the map that sends `ξ₁` and `ξ₂`
to the loop of the circle and `ξ₃` and `ξ₄` to the constant loop. It restricts
to the identity on the circles of `A₀` and `B₀`, so the
[unit filling](synthetic-homotopy-theory.unit-fillings-products-with-circle.md)
of `W̃ × 𝕊¹` along the tori `A₀` and `B₀` is `U × 𝕊¹`, with the inclusion

```text
  ρ : W̃ × 𝕊¹ → U × 𝕊¹,    ρ (w , t) := (q w , χ w · t).
```

Since the five tori can be
[attached one at a time](synthetic-homotopy-theory.pushouts-of-coproducts-of-spans.md),
the total space of the cover is a pushout of the span

```text
            f                          g
  U × 𝕊¹ <----- (T + T) + T -----> (𝕊¹ + 𝕊¹) + 𝕊¹
```

of the three tori `C₁`, `A₂`, `C₀`, in this order, where `f` is the composite
of `ρ` with the original left map and `g` consists of the maps `[-3 , 2]`,
`[1 , 2]` and `[-3 , 4]`. The inclusion of the three circles into the total
space is the original one. Writing `h` for the loop of the second factor of
`U × 𝕊¹`, the three tori are attached along the following pairs of loops.

|              | `C₁`           | `A₂` | `C₀`    |
| ------------ | -------------- | ---- | ------- |
| first loop   | `b⁻¹ a⁻¹ h⁻¹`  | `a`  | `b h⁻¹` |
| second loop  | `h`            | `h`  | `h`     |

## Definitions

### The second basis of the bouquet of four circles

```agda
module _
  {l : Level} {Z : UU l} {z : Z}
  where

  loop-basis-change-bouquet-of-four-circles :
    ((unit + unit) + (unit + unit) → z ＝ z) →
    (unit + unit) + (unit + unit) → z ＝ z
  loop-basis-change-bouquet-of-four-circles L (inl (inl star)) =
    L (inl (inl star))
  loop-basis-change-bouquet-of-four-circles L (inl (inr star)) =
    L (inr (inr star)) ∙ L (inl (inr star))
  loop-basis-change-bouquet-of-four-circles L (inr b) = L (inr b)

  loop-inv-basis-change-bouquet-of-four-circles :
    ((unit + unit) + (unit + unit) → z ＝ z) →
    (unit + unit) + (unit + unit) → z ＝ z
  loop-inv-basis-change-bouquet-of-four-circles L (inl (inl star)) =
    L (inl (inl star))
  loop-inv-basis-change-bouquet-of-four-circles L (inl (inr star)) =
    inv (L (inr (inr star))) ∙ L (inl (inr star))
  loop-inv-basis-change-bouquet-of-four-circles L (inr b) = L (inr b)

  is-section-loop-inv-basis-change-bouquet-of-four-circles :
    (L : (unit + unit) + (unit + unit) → z ＝ z) →
    loop-basis-change-bouquet-of-four-circles
      ( loop-inv-basis-change-bouquet-of-four-circles L) ~
    L
  is-section-loop-inv-basis-change-bouquet-of-four-circles L (inl (inl star)) =
    refl
  is-section-loop-inv-basis-change-bouquet-of-four-circles L (inl (inr star)) =
    is-section-inv-concat (L (inr (inr star))) (L (inl (inr star)))
  is-section-loop-inv-basis-change-bouquet-of-four-circles L (inr b) = refl

  is-retraction-loop-inv-basis-change-bouquet-of-four-circles :
    (L : (unit + unit) + (unit + unit) → z ＝ z) →
    loop-inv-basis-change-bouquet-of-four-circles
      ( loop-basis-change-bouquet-of-four-circles L) ~
    L
  is-retraction-loop-inv-basis-change-bouquet-of-four-circles
    L (inl (inl star)) =
    refl
  is-retraction-loop-inv-basis-change-bouquet-of-four-circles
    L (inl (inr star)) =
    is-retraction-inv-concat (L (inr (inr star))) (L (inl (inr star)))
  is-retraction-loop-inv-basis-change-bouquet-of-four-circles L (inr b) = refl

module _
  {l : Level} (Z : UU l)
  where

  basis-change-bouquet-of-four-circles :
    bouquet-structure ((unit + unit) + (unit + unit)) Z →
    bouquet-structure ((unit + unit) + (unit + unit)) Z
  basis-change-bouquet-of-four-circles (z , L) =
    ( z , loop-basis-change-bouquet-of-four-circles L)

  is-equiv-basis-change-bouquet-of-four-circles :
    is-equiv basis-change-bouquet-of-four-circles
  is-equiv-basis-change-bouquet-of-four-circles =
    is-equiv-is-invertible
      ( λ (z , L) → (z , loop-inv-basis-change-bouquet-of-four-circles L))
      ( λ (z , L) →
        eq-pair-eq-fiber
          ( eq-htpy
            ( is-section-loop-inv-basis-change-bouquet-of-four-circles L)))
      ( λ (z , L) →
        eq-pair-eq-fiber
          ( eq-htpy
            ( is-retraction-loop-inv-basis-change-bouquet-of-four-circles L)))

module _
  {l1 : Level} {X : UU l1}
  (s : bouquet-structure ((unit + unit) + (unit + unit)) X)
  where

  htpy-loop-ev-basis-change-bouquet-of-four-circles :
    {l2 : Level} {Z : UU l2} (f : X → Z) →
    (λ x → ap f (loop-basis-change-bouquet-of-four-circles (pr2 s) x)) ~
    loop-basis-change-bouquet-of-four-circles (λ x → ap f (pr2 s x))
  htpy-loop-ev-basis-change-bouquet-of-four-circles f (inl (inl star)) = refl
  htpy-loop-ev-basis-change-bouquet-of-four-circles f (inl (inr star)) =
    ap-concat f (pr2 s (inr (inr star))) (pr2 s (inl (inr star)))
  htpy-loop-ev-basis-change-bouquet-of-four-circles f (inr b) = refl

  abstract
    up-basis-change-bouquet-of-four-circles :
      universal-property-bouquet-of-circles s →
      universal-property-bouquet-of-circles
        ( basis-change-bouquet-of-four-circles X s)
    up-basis-change-bouquet-of-four-circles up-s Z =
      is-equiv-htpy
        ( basis-change-bouquet-of-four-circles Z ∘ ev-bouquet-structure s Z)
        ( λ f →
          eq-pair-eq-fiber
            ( eq-htpy (htpy-loop-ev-basis-change-bouquet-of-four-circles f)))
        ( is-equiv-comp
          ( basis-change-bouquet-of-four-circles Z)
          ( ev-bouquet-structure s Z)
          ( up-s Z)
          ( is-equiv-basis-change-bouquet-of-four-circles Z))

generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph :
  bouquet-structure
    ( (unit + unit) + (unit + unit))
    ( total-space-three-sheeted-cover-pants-graph)
generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph =
  basis-change-bouquet-of-four-circles
    ( total-space-three-sheeted-cover-pants-graph)
    ( bouquet-structure-total-space-three-sheeted-cover-pants-graph)

up-generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph :
  universal-property-bouquet-of-circles
    ( generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
up-generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph =
  up-basis-change-bouquet-of-four-circles
    ( bouquet-structure-total-space-three-sheeted-cover-pants-graph)
    ( up-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
```

### The two cancelled circles

```agda
cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph :
  (unit + unit) × 𝕊¹ → total-space-three-sheeted-cover-pants-graph
cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
  ( inl star , u) =
  boundary-map-total-space-three-sheeted-cover-pants-graph (inl (inl (inl u)))
cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
  ( inr star , u) =
  boundary-map-total-space-three-sheeted-cover-pants-graph (inl (inr u))

has-free-loop-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph :
  (i : unit + unit) →
  has-free-loop-map-𝕊¹
    ( λ u →
      cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
        ( i , u))
    ( base-bouquet-structure
        ( generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph) ,
      loop-bouquet-structure
        ( generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
        ( inl i))
has-free-loop-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
  ( inl star) =
  has-free-loop-first-boundary-map-total-space-three-sheeted-cover-pants-graph
has-free-loop-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
  ( inr star) =
  has-free-loop-third-boundary-map-total-space-three-sheeted-cover-pants-graph
```

### The bouquet of two circles obtained by attaching two disks

```agda
reduced-total-space-three-sheeted-cover-pants-graph : UU lzero
reduced-total-space-three-sheeted-cover-pants-graph =
  pushout
    ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( pr1)

map-reduced-total-space-three-sheeted-cover-pants-graph :
  total-space-three-sheeted-cover-pants-graph →
  reduced-total-space-three-sheeted-cover-pants-graph
map-reduced-total-space-three-sheeted-cover-pants-graph =
  inl-pushout
    ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( pr1)

bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph :
  bouquet-structure
    ( unit + unit)
    ( reduced-total-space-three-sheeted-cover-pants-graph)
bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph =
  bouquet-structure-cocone-family-of-generators-bouquet-structure
    ( generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
    ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( has-free-loop-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( cocone-pushout
      ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( pr1))

up-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph :
  universal-property-bouquet-of-circles
    ( bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
up-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph =
  up-bouquet-structure-cocone-family-of-generators-bouquet-structure
    ( generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
    ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( has-free-loop-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( cocone-pushout
      ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( pr1))
    ( up-generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
    ( up-pushout
      ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( pr1))

is-1-type-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹ :
  is-1-type (reduced-total-space-three-sheeted-cover-pants-graph × 𝕊¹)
is-1-type-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹ =
  is-1-type-product-𝕊¹-universal-property-bouquet-of-circles
    ( bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
    ( up-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
    ( has-decidable-equality-coproduct
      ( has-decidable-equality-unit)
      ( has-decidable-equality-unit))
```

### The map from the bouquet of four circles to the circle

```agda
loop-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph :
  (unit + unit) + (unit + unit) → base-𝕊¹ ＝ base-𝕊¹
loop-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph
  ( inl i) =
  loop-𝕊¹
loop-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph
  ( inr b) =
  refl

winding-map-total-space-three-sheeted-cover-pants-graph :
  total-space-three-sheeted-cover-pants-graph → 𝕊¹
winding-map-total-space-three-sheeted-cover-pants-graph =
  map-inv-is-equiv
    ( up-bouquet-structure-total-space-three-sheeted-cover-pants-graph 𝕊¹)
    ( base-𝕊¹ ,
      loop-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph)

Eq-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph :
  Eq-bouquet-structure
    ( ev-bouquet-structure
      ( bouquet-structure-total-space-three-sheeted-cover-pants-graph)
      ( 𝕊¹)
      ( winding-map-total-space-three-sheeted-cover-pants-graph))
    ( base-𝕊¹ ,
      loop-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph)
Eq-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph =
  Eq-eq-bouquet-structure _ _
    ( is-section-map-inv-is-equiv
      ( up-bouquet-structure-total-space-three-sheeted-cover-pants-graph 𝕊¹)
      ( base-𝕊¹ ,
        loop-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph))
```

### The winding map restricts to the identity on the cancelled circles

```agda
module _
  (let s = bouquet-structure-total-space-three-sheeted-cover-pants-graph)
  (let ξ = loop-bouquet-structure s)
  (let χ = winding-map-total-space-three-sheeted-cover-pants-graph)
  (let
    p =
      pr1
        Eq-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph)
  (let
    σ =
      pr2
        Eq-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph)
  where

  coherence-square-third-boundary-loop-winding-map-total-space-three-sheeted-cover-pants-graph :
    ap χ (ξ (inr (inr star)) ∙ ξ (inl (inr star))) ∙ p ＝ p ∙ loop-𝕊¹
  coherence-square-third-boundary-loop-winding-map-total-space-three-sheeted-cover-pants-graph =
    ( ap (_∙ p) (ap-concat χ (ξ (inr (inr star))) (ξ (inl (inr star))))) ∙
    ( horizontal-concat-coherence-square-Id
      ( ap χ (ξ (inr (inr star))))
      ( ap χ (ξ (inl (inr star))))
      ( p)
      ( p)
      ( p)
      ( refl)
      ( loop-𝕊¹)
      ( σ (inr (inr star)))
      ( σ (inl (inr star))))

  htpy-winding-map-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph :
    χ ∘ cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph ~
    pr2
  htpy-winding-map-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
    ( inl star , u) =
    htpy-id-has-free-loop-map-𝕊¹
      ( χ ∘
        boundary-map-total-space-three-sheeted-cover-pants-graph ∘
        inl ∘ inl ∘ inl)
      ( has-free-loop-concat-map-𝕊¹
        ( χ ∘
          boundary-map-total-space-three-sheeted-cover-pants-graph ∘
          inl ∘ inl ∘ inl)
        ( has-free-loop-comp-map-𝕊¹ χ
          ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
            inl ∘ inl ∘ inl)
          ( has-free-loop-first-boundary-map-total-space-three-sheeted-cover-pants-graph))
        ( p)
        ( σ (inl (inl star))))
      ( u)
  htpy-winding-map-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
    ( inr star , u) =
    htpy-id-has-free-loop-map-𝕊¹
      ( χ ∘
        boundary-map-total-space-three-sheeted-cover-pants-graph ∘
        inl ∘ inr)
      ( has-free-loop-concat-map-𝕊¹
        ( χ ∘
          boundary-map-total-space-three-sheeted-cover-pants-graph ∘
          inl ∘ inr)
        ( has-free-loop-comp-map-𝕊¹ χ
          ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
            inl ∘ inr)
          ( has-free-loop-third-boundary-map-total-space-three-sheeted-cover-pants-graph))
        ( p)
        ( coherence-square-third-boundary-loop-winding-map-total-space-three-sheeted-cover-pants-graph))
      ( u)
```

### The span of five tori with the two cancelled tori split off

We reorder the five tori as `(A₀ + B₀) + ((C₁ + A₂) + C₀)`, where the first
summand is indexed by `1 + 1`.

```agda
spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  UU lzero
spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  (((unit + unit) × 𝕊¹) × 𝕊¹) + (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))

codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  UU lzero
codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  ((unit + unit) × 𝕊¹) + ((𝕊¹ + 𝕊¹) + 𝕊¹)

map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl ((inl star , u) , t)) =
  inl (inl (inl (u , t)))
map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl ((inr star , u) , t)) =
  inl (inr (u , t))
map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl (inl x))) =
  inr (inl x)
map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl (inr x))) =
  inl (inl (inr x))
map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr x)) =
  inr (inr x)

map-inv-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
map-inv-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inl (u , t)))) =
  inl ((inl star , u) , t)
map-inv-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inr x))) =
  inr (inl (inr x))
map-inv-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr (u , t))) =
  inl ((inr star , u) , t)
map-inv-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl x)) =
  inr (inl (inl x))
map-inv-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr x)) =
  inr (inr x)

is-equiv-map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  is-equiv
    map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
is-equiv-map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  is-equiv-is-invertible
    ( map-inv-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( λ where
      (inl (inl (inl (u , t)))) → refl
      (inl (inl (inr x))) → refl
      (inl (inr (u , t))) → refl
      (inr (inl x)) → refl
      (inr (inr x)) → refl)
    ( λ where
      (inl ((inl star , u) , t)) → refl
      (inl ((inr star , u) , t)) → refl
      (inr (inl (inl x))) → refl
      (inr (inl (inr x))) → refl
      (inr (inr x)) → refl)

map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl star , t)) =
  inl (inl (inl t))
map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr star , t)) =
  inl (inr t)
map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl (inl t))) =
  inr (inl t)
map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl (inr t))) =
  inl (inl (inr t))
map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr t)) =
  inr (inr t)

map-inv-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
map-inv-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inl t))) =
  inl (inl star , t)
map-inv-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inr t))) =
  inr (inl (inr t))
map-inv-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr t)) =
  inl (inr star , t)
map-inv-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl t)) =
  inr (inl (inl t))
map-inv-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr t)) =
  inr (inr t)

is-equiv-map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  is-equiv
    map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
is-equiv-map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  is-equiv-is-invertible
    ( map-inv-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( λ where
      (inl (inl (inl t))) → refl
      (inl (inl (inr t))) → refl
      (inl (inr t)) → refl
      (inr (inl t)) → refl
      (inr (inr t)) → refl)
    ( λ where
      (inl (inl star , t)) → refl
      (inl (inr star , t)) → refl
      (inr (inl (inl t))) → refl
      (inr (inl (inr t))) → refl
      (inr (inr t)) → refl)

left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  total-space-three-sheeted-cover-pants-graph × 𝕊¹
left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
  map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4

right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹) → (𝕊¹ + 𝕊¹) + 𝕊¹
right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  map-coproduct
    ( map-coproduct
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2))
      ( unit-map-torus-𝕊¹ (int-ℕ 2)))
    ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))

right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  map-coproduct
    ( right-map-span-unit-filling-product-𝕊¹)
    ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)

htpy-id-power-one-𝕊¹ : power-int-𝕊¹ (int-ℕ 1) ~ id
htpy-id-power-one-𝕊¹ =
  htpy-id-has-free-loop-map-𝕊¹
    ( power-int-𝕊¹ (int-ℕ 1))
    ( compute-base-power-int-𝕊¹ (int-ℕ 1) ,
      compute-loop-power-int-𝕊¹ (int-ℕ 1))

coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  coherence-square-maps
    ( right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl ((inl star , u) , t)) =
  ap (inl ∘ inl ∘ inl) (ap (mul-𝕊¹ u) (htpy-id-power-one-𝕊¹ t))
coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl ((inr star , u) , t)) =
  ap (inl ∘ inr) (ap (mul-𝕊¹ u) (htpy-id-power-one-𝕊¹ t))
coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl (inl x))) =
  refl
coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl (inr x))) =
  refl
coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr x)) =
  refl

cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  cocone
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  comp-cocone-hom-span
    ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( id)
    ( map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( refl-htpy)
    ( coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)

abstract
  up-cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    universal-property-pushout
      ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  up-cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    universal-property-pushout-extended-by-equivalences
      ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( id)
      ( map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( refl-htpy)
      ( coherence-square-right-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-equiv-id)
      ( is-equiv-map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-equiv-map-spanning-type-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

### The unit filling along the two cancelled tori

```agda
htpy-left-map-cancelled-tori-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
  inl ~
  map-product
    ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( id)
htpy-left-map-cancelled-tori-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( (inl star , u) , t) =
  refl
htpy-left-map-cancelled-tori-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( (inr star , u) , t) =
  refl

cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  cocone
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      inl)
    ( right-map-span-unit-filling-product-𝕊¹)
    ( reduced-total-space-three-sheeted-cover-pants-graph × 𝕊¹)
cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  cocone-unit-filling-product-𝕊¹
    ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( cocone-pushout
      ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( pr1))
    ( winding-map-total-space-three-sheeted-cover-pants-graph)
    ( htpy-winding-map-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      inl)
    ( htpy-left-map-cancelled-tori-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)

up-cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  universal-property-pushout
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      inl)
    ( right-map-span-unit-filling-product-𝕊¹)
    ( cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
up-cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  up-cocone-unit-filling-product-𝕊¹
    ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( cocone-pushout
      ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( pr1))
    ( winding-map-total-space-three-sheeted-cover-pants-graph)
    ( htpy-winding-map-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      inl)
    ( htpy-left-map-cancelled-tori-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( up-pushout
      ( cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( pr1))
```

### The span of three tori

```agda
inclusion-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹ :
  total-space-three-sheeted-cover-pants-graph × 𝕊¹ →
  reduced-total-space-three-sheeted-cover-pants-graph × 𝕊¹
inclusion-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹ =
  sheared-map-product-𝕊¹
    ( map-reduced-total-space-three-sheeted-cover-pants-graph)
    ( winding-map-total-space-three-sheeted-cover-pants-graph)

left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹) →
  reduced-total-space-three-sheeted-cover-pants-graph × 𝕊¹
left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  inclusion-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹ ∘
  left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
  inr

inclusion-three-circles-codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  (𝕊¹ + 𝕊¹) + 𝕊¹ →
  codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
inclusion-three-circles-codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  map-codomain-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
  inr

cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  cocone
    ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  right-summand-cocone-coproduct-span
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-unit-filling-product-𝕊¹)
    ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( up-cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

## Properties

### The total space of the three-sheeted cover is a pushout of three tori and three circles

```agda
abstract
  up-cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    universal-property-pushout
      ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  up-cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    up-right-summand-cocone-coproduct-span'
      ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-unit-filling-product-𝕊¹)
      ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( up-cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( up-cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

### The inclusion of the three circles is the original one

```agda
htpy-vertical-map-cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  vertical-map-cocone
    ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4) ~
  vertical-map-cocone
    ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4) ∘
  inclusion-three-circles-codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
htpy-vertical-map-cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  htpy-vertical-map-right-summand-cocone-coproduct-span
    ( left-map-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-unit-filling-product-𝕊¹)
    ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( up-cocone-cancelled-tori-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-split-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

### The images of the loops of the bouquet of four circles in the bouquet of two circles

The map `q : W̃ → U` sends `ξ₁` and `ξ₄ ∙ ξ₂` to the constant loop.

```agda
module _
  (let s = bouquet-structure-total-space-three-sheeted-cover-pants-graph)
  (let ξ = loop-bouquet-structure s)
  (let q = map-reduced-total-space-three-sheeted-cover-pants-graph)
  (let ∂ = cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph)
  where

  eq-refl-ap-map-reduced-total-space-three-sheeted-cover-pants-graph :
    (i : unit + unit) →
    ap q
      ( loop-bouquet-structure
        ( generator-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
        ( inl i)) ＝
    refl
  eq-refl-ap-map-reduced-total-space-three-sheeted-cover-pants-graph i =
    map-equiv
      ( equiv-eq-refl-is-null-homotopic-has-free-loop-map-𝕊¹
        ( λ u → q (∂ (i , u)))
        ( has-free-loop-comp-map-𝕊¹ q
          ( λ u → ∂ (i , u))
          ( has-free-loop-cancelled-boundary-map-total-space-three-sheeted-cover-pants-graph
            ( i))))
      ( inr-pushout ∂ pr1 i , λ u → glue-pushout ∂ pr1 (i , u))

  eq-inv-ap-map-reduced-total-space-three-sheeted-cover-pants-graph :
    ap q (ξ (inr (inr star))) ＝ inv (ap q (ξ (inl (inr star))))
  eq-inv-ap-map-reduced-total-space-three-sheeted-cover-pants-graph =
    eq-inv-right-inverse-Id
      ( ap q (ξ (inr (inr star))))
      ( ap q (ξ (inl (inr star))))
      ( ( inv (ap-concat q (ξ (inr (inr star))) (ξ (inl (inr star))))) ∙
        ( eq-refl-ap-map-reduced-total-space-three-sheeted-cover-pants-graph
          ( inr star)))
```

### The pairs of loops of the three tori

```agda
module _
  {l1 l2 : Level} {S : UU l1} {Z : UU l2} (f : S → Z)
  where

  coherence-square-ap-concat-three-inv-Id :
    {x₀ x₁ x₂ x₃ : S} (l₁ : x₁ ＝ x₀) (l₂ : x₂ ＝ x₁) (l₃ : x₃ ＝ x₂)
    {z₀ z₁ z₂ z₃ : Z}
    (e₀ : f x₀ ＝ z₀) (e₁ : f x₁ ＝ z₁) (e₂ : f x₂ ＝ z₂) (e₃ : f x₃ ＝ z₃)
    (m₁ : z₁ ＝ z₀) (m₂ : z₂ ＝ z₁) (m₃ : z₃ ＝ z₂) →
    ap f l₁ ∙ e₀ ＝ e₁ ∙ m₁ → ap f l₂ ∙ e₁ ＝ e₂ ∙ m₂ →
    ap f l₃ ∙ e₂ ＝ e₃ ∙ m₃ →
    ap f (inv l₁ ∙ (inv l₂ ∙ inv l₃)) ∙ e₃ ＝
    e₀ ∙ (inv m₁ ∙ (inv m₂ ∙ inv m₃))
  coherence-square-ap-concat-three-inv-Id
    refl refl refl ._ ._ ._ refl refl refl refl refl refl refl =
    refl

module _
  (let s = bouquet-structure-total-space-three-sheeted-cover-pants-graph)
  (let ξ = loop-bouquet-structure s)
  (let q = map-reduced-total-space-three-sheeted-cover-pants-graph)
  (let χ = winding-map-total-space-three-sheeted-cover-pants-graph)
  (let
    p =
      pr1
        Eq-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph)
  (let
    σ =
      pr2
        Eq-bouquet-structure-winding-map-total-space-three-sheeted-cover-pants-graph)
  (let t = bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
  (let a = loop-bouquet-structure t (inl star))
  (let b = loop-bouquet-structure t (inr star))
  where

  Eq-pair-of-loops-first-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    Eq-pair-of-loops-map-torus
      ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
        inl ∘ inl)
      ( base-bouquet-structure t , base-𝕊¹)
      ( eq-pair (inv b ∙ inv a) (inv loop-𝕊¹))
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-first-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    Eq-pair-of-loops-sheared-map-product-𝕊¹ q χ
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘ inr ∘ inl)
      ( has-free-loop-fourth-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( refl)
      ( ( coherence-square-ap-concat-three-inv-Id q
          ( ξ (inr (inr star)))
          ( ξ (inr (inl star)))
          ( ξ (inl (inl star)))
          ( refl)
          ( refl)
          ( refl)
          ( refl)
          ( b)
          ( a)
          ( refl)
          ( right-unit)
          ( right-unit)
          ( ( right-unit) ∙
            ( eq-refl-ap-map-reduced-total-space-three-sheeted-cover-pants-graph
              ( inl star)))) ∙
        ( ap (inv b ∙_) right-unit))
      ( p)
      ( coherence-square-ap-concat-three-inv-Id χ
        ( ξ (inr (inr star)))
        ( ξ (inr (inl star)))
        ( ξ (inl (inl star)))
        ( p)
        ( p)
        ( p)
        ( p)
        ( refl)
        ( refl)
        ( loop-𝕊¹)
        ( σ (inr (inr star)))
        ( σ (inr (inl star)))
        ( σ (inl (inl star))))

  Eq-pair-of-loops-second-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    Eq-pair-of-loops-map-torus
      ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
        inl ∘ inr)
      ( base-bouquet-structure t , base-𝕊¹)
      ( eq-pair a refl)
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-second-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    Eq-pair-of-loops-sheared-map-product-𝕊¹ q χ
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
        inl ∘ inl ∘ inr)
      ( has-free-loop-second-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( refl)
      ( right-unit)
      ( p)
      ( σ (inr (inl star)))

  Eq-pair-of-loops-third-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    Eq-pair-of-loops-map-torus
      ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
        inr)
      ( base-bouquet-structure t , base-𝕊¹)
      ( eq-pair b (inv loop-𝕊¹))
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-third-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    Eq-pair-of-loops-sheared-map-product-𝕊¹ q χ
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘ inr ∘ inr)
      ( has-free-loop-fifth-boundary-map-total-space-three-sheeted-cover-pants-graph)
      ( refl)
      ( ( right-unit) ∙
        ( ap-inv q (ξ (inl (inr star)))) ∙
        ( inv
          ( eq-inv-ap-map-reduced-total-space-three-sheeted-cover-pants-graph)))
      ( p)
      ( ( ap (_∙ p) (ap-inv χ (ξ (inl (inr star))))) ∙
        ( coherence-square-inv-loops-Id
          ( ap χ (ξ (inl (inr star))))
          ( p)
          ( loop-𝕊¹)
          ( σ (inl (inr star)))))
```

## References

{{#bibliography}}
