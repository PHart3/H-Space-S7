# The three-sheeted cover of the finite Seifert type `M(2,3,4)`

```agda
module synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-coproduct-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositions
open import foundation.sets
open import foundation.span-diagrams
open import foundation.transport-along-identifications
open import foundation.type-arithmetic-coproduct-types
open import foundation.unit-type
open import foundation.univalence
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.boundary-circles-three-sheeted-covers-bouquets-of-two-circles
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.dependent-universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.descent-data-pushouts
open import synthetic-homotopy-theory.descent-pushouts
open import synthetic-homotopy-theory.equivalences-descent-data-pushouts
open import synthetic-homotopy-theory.fillings-three-sheeted-covers-circle
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.flattening-lemma-pushouts
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.projection-flattening-lemma-pushouts
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.reindexing-families-of-sets-circle-along-torus-maps
open import synthetic-homotopy-theory.three-sheeted-covers-bouquets-of-two-circles
open import synthetic-homotopy-theory.three-sheeted-covers-circle
open import synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-pushouts

open import univalent-combinatorics.permutations-standard-3-element-type
open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

The [finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2,3,4)` has a three-sheeted cover whose total space is the finite Seifert
type `M(2,2,4)` {{#cite Yang26}}. In this file we construct the cover as a
family `Q` of three-element sets over `M(2,3,4)`, and we present its total space
as a [pushout](synthetic-homotopy-theory.pushouts.md) of five tori and five
circles under the product of a bouquet of four circles with the circle.

The family `Q` is defined by
[descent data](synthetic-homotopy-theory.descent-data-pushouts.md) over the
defining span of `M(2,3,4)`:

- On the product of the pants graph with the circle, it is the
  [three-sheeted cover](synthetic-homotopy-theory.three-sheeted-covers-bouquets-of-two-circles.md)
  `Q_W` of the pants graph whose sheets are permuted by `(0 1)` along the first
  loop and by `(0 2 1)` along the second loop.
- On the three filling circles, it is the restriction of `Q_W` along the three
  boundary maps. The monodromies are `(0 1)`, `(0 2 1)` and `(1 2)`.
- On the three tori, the two families are identified by
  [reindexing](synthetic-homotopy-theory.reindexing-families-of-sets-circle-along-torus-maps.md)
  along the maps `[1 , 2]`, `[1 , 3]` and `[-3 , 4]` from the torus to the
  circle. The identification is the canonical one at the base point of each
  torus.

## Definitions

### The three-sheeted cover of the pants graph

```agda
loop-bouquet-structure-UU-three-sheeted-cover-pants-graph :
  unit + unit → Fin 3 ＝ Fin 3
loop-bouquet-structure-UU-three-sheeted-cover-pants-graph (inl star) =
  eq-equiv equiv-transposition-zero-one-Fin-3
loop-bouquet-structure-UU-three-sheeted-cover-pants-graph (inr star) =
  eq-equiv equiv-cycle-zero-two-one-Fin-3

bouquet-structure-UU-three-sheeted-cover-pants-graph :
  bouquet-structure (unit + unit) (UU lzero)
pr1 bouquet-structure-UU-three-sheeted-cover-pants-graph = Fin 3
pr2 bouquet-structure-UU-three-sheeted-cover-pants-graph =
  loop-bouquet-structure-UU-three-sheeted-cover-pants-graph

three-sheeted-cover-pants-graph : pants-graph → UU lzero
three-sheeted-cover-pants-graph =
  map-inv-is-equiv
    ( up-bouquet-structure-pants-graph (UU lzero))
    ( bouquet-structure-UU-three-sheeted-cover-pants-graph)

eq-ev-bouquet-structure-three-sheeted-cover-pants-graph :
  ev-bouquet-structure
    ( bouquet-structure-pants-graph)
    ( UU lzero)
    ( three-sheeted-cover-pants-graph) ＝
  bouquet-structure-UU-three-sheeted-cover-pants-graph
eq-ev-bouquet-structure-three-sheeted-cover-pants-graph =
  is-section-map-inv-is-equiv
    ( up-bouquet-structure-pants-graph (UU lzero))
    ( bouquet-structure-UU-three-sheeted-cover-pants-graph)

equiv-chart-three-sheeted-cover-pants-graph :
  Fin 3 ≃ three-sheeted-cover-pants-graph point-pants-graph
equiv-chart-three-sheeted-cover-pants-graph =
  equiv-chart-eq-ev-bouquet-structure-UU
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( bouquet-structure-UU-three-sheeted-cover-pants-graph)
    ( eq-ev-bouquet-structure-three-sheeted-cover-pants-graph)

coherence-square-first-loop-three-sheeted-cover-pants-graph :
  coherence-square-maps
    ( transposition-zero-one-Fin-3)
    ( map-equiv equiv-chart-three-sheeted-cover-pants-graph)
    ( map-equiv equiv-chart-three-sheeted-cover-pants-graph)
    ( tr three-sheeted-cover-pants-graph first-loop-pants-graph)
coherence-square-first-loop-three-sheeted-cover-pants-graph i =
  ( coherence-square-chart-eq-ev-bouquet-structure-UU
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( bouquet-structure-UU-three-sheeted-cover-pants-graph)
    ( eq-ev-bouquet-structure-three-sheeted-cover-pants-graph)
    ( inl star)
    ( i)) ∙
  ( ap
    ( map-equiv equiv-chart-three-sheeted-cover-pants-graph)
    ( htpy-eq
      ( ap map-equiv (is-section-eq-equiv equiv-transposition-zero-one-Fin-3))
      ( i)))

coherence-square-second-loop-three-sheeted-cover-pants-graph :
  coherence-square-maps
    ( cycle-zero-two-one-Fin-3)
    ( map-equiv equiv-chart-three-sheeted-cover-pants-graph)
    ( map-equiv equiv-chart-three-sheeted-cover-pants-graph)
    ( tr three-sheeted-cover-pants-graph second-loop-pants-graph)
coherence-square-second-loop-three-sheeted-cover-pants-graph i =
  ( coherence-square-chart-eq-ev-bouquet-structure-UU
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( bouquet-structure-UU-three-sheeted-cover-pants-graph)
    ( eq-ev-bouquet-structure-three-sheeted-cover-pants-graph)
    ( inr star)
    ( i)) ∙
  ( ap
    ( map-equiv equiv-chart-three-sheeted-cover-pants-graph)
    ( htpy-eq
      ( ap map-equiv (is-section-eq-equiv equiv-cycle-zero-two-one-Fin-3))
      ( i)))

abstract
  is-set-three-sheeted-cover-pants-graph :
    (w : pants-graph) → is-set (three-sheeted-cover-pants-graph w)
  is-set-three-sheeted-cover-pants-graph =
    map-inv-is-equiv
      ( is-equiv-ev-dependent-bouquet-structure
        ( bouquet-structure-pants-graph)
        ( up-bouquet-structure-pants-graph)
        ( λ w → is-set (three-sheeted-cover-pants-graph w)))
      ( ( is-set-equiv'
          ( Fin 3)
          ( equiv-chart-three-sheeted-cover-pants-graph)
          ( is-set-Fin 3)) ,
        ( λ a → eq-is-prop (is-prop-is-set _)))
```

### The restrictions of the cover to the three filling circles

```agda
first-boundary-three-sheeted-cover-pants-graph : 𝕊¹ → UU lzero
first-boundary-three-sheeted-cover-pants-graph =
  three-sheeted-cover-pants-graph ∘ first-boundary-map-pants-graph

second-boundary-three-sheeted-cover-pants-graph : 𝕊¹ → UU lzero
second-boundary-three-sheeted-cover-pants-graph =
  three-sheeted-cover-pants-graph ∘ second-boundary-map-pants-graph

third-boundary-three-sheeted-cover-pants-graph : 𝕊¹ → UU lzero
third-boundary-three-sheeted-cover-pants-graph =
  three-sheeted-cover-pants-graph ∘ third-boundary-map-pants-graph

equiv-chart-first-boundary-three-sheeted-cover-pants-graph :
  Fin 3 ≃ first-boundary-three-sheeted-cover-pants-graph base-𝕊¹
equiv-chart-first-boundary-three-sheeted-cover-pants-graph =
  equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
    ( first-boundary-map-pants-graph)
    ( has-free-loop-first-boundary-map-pants-graph)

coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph :
  coherence-square-maps
    ( transposition-zero-one-Fin-3)
    ( map-equiv equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
    ( map-equiv equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
    ( tr first-boundary-three-sheeted-cover-pants-graph loop-𝕊¹)
coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph =
  coherence-square-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
    ( first-boundary-map-pants-graph)
    ( has-free-loop-first-boundary-map-pants-graph)

equiv-chart-second-boundary-three-sheeted-cover-pants-graph :
  Fin 3 ≃ second-boundary-three-sheeted-cover-pants-graph base-𝕊¹
equiv-chart-second-boundary-three-sheeted-cover-pants-graph =
  equiv-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
    ( second-boundary-map-pants-graph)
    ( has-free-loop-second-boundary-map-pants-graph)

coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph :
  coherence-square-maps
    ( cycle-zero-two-one-Fin-3)
    ( map-equiv equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
    ( map-equiv equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
    ( tr second-boundary-three-sheeted-cover-pants-graph loop-𝕊¹)
coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph =
  coherence-square-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
    ( second-boundary-map-pants-graph)
    ( has-free-loop-second-boundary-map-pants-graph)

equiv-chart-third-boundary-three-sheeted-cover-pants-graph :
  Fin 3 ≃ third-boundary-three-sheeted-cover-pants-graph base-𝕊¹
equiv-chart-third-boundary-three-sheeted-cover-pants-graph =
  equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
    ( third-boundary-map-pants-graph)
    ( has-free-loop-third-boundary-map-pants-graph)

coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph :
  coherence-square-maps
    ( transposition-zero-one-Fin-3)
    ( map-equiv equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
    ( map-equiv equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
    ( tr third-boundary-three-sheeted-cover-pants-graph loop-𝕊¹)
coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph =
  coherence-square-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
    ( third-boundary-map-pants-graph)
    ( has-free-loop-third-boundary-map-pants-graph)
```

### The monodromies of the three restrictions

```agda
is-involution-tr-loop-first-boundary-three-sheeted-cover-pants-graph :
  tr first-boundary-three-sheeted-cover-pants-graph loop-𝕊¹ ∘
  tr first-boundary-three-sheeted-cover-pants-graph loop-𝕊¹ ~
  id
is-involution-tr-loop-first-boundary-three-sheeted-cover-pants-graph =
  is-involution-tr-loop-chart-𝕊¹
    ( first-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
    ( transposition-zero-one-Fin-3)
    ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph)
    ( is-involution-transposition-zero-one-Fin-3)

is-cyclic-tr-loop-second-boundary-three-sheeted-cover-pants-graph :
  tr second-boundary-three-sheeted-cover-pants-graph loop-𝕊¹ ∘
  ( tr second-boundary-three-sheeted-cover-pants-graph loop-𝕊¹ ∘
    tr second-boundary-three-sheeted-cover-pants-graph loop-𝕊¹) ~
  id
is-cyclic-tr-loop-second-boundary-three-sheeted-cover-pants-graph =
  is-cyclic-tr-loop-chart-𝕊¹
    ( second-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
    ( cycle-zero-two-one-Fin-3)
    ( coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph)
    ( is-cyclic-cycle-zero-two-one-Fin-3)

is-involution-tr-loop-third-boundary-three-sheeted-cover-pants-graph :
  tr third-boundary-three-sheeted-cover-pants-graph loop-𝕊¹ ∘
  tr third-boundary-three-sheeted-cover-pants-graph loop-𝕊¹ ~
  id
is-involution-tr-loop-third-boundary-three-sheeted-cover-pants-graph =
  is-involution-tr-loop-chart-𝕊¹
    ( third-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
    ( transposition-zero-one-Fin-3)
    ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)
    ( is-involution-transposition-zero-one-Fin-3)
```

### The descent data of the three-sheeted cover

```agda
span-diagram-finite-Seifert-type-2-3-4 : span-diagram lzero lzero lzero
span-diagram-finite-Seifert-type-2-3-4 =
  make-span-diagram
    ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
    ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))

left-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  pants-graph × 𝕊¹ → UU lzero
left-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  three-sheeted-cover-pants-graph ∘ pr1

right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  (𝕊¹ + 𝕊¹) + 𝕊¹ → UU lzero
right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl u)) =
  first-boundary-three-sheeted-cover-pants-graph u
right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr u)) =
  second-boundary-three-sheeted-cover-pants-graph u
right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr u) =
  third-boundary-three-sheeted-cover-pants-graph u

equiv-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  (x : ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) →
  left-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
    ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4) x) ≃
  right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
    ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4) x)
equiv-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl x)) =
  equiv-reindexing-family-of-sets-𝕊¹-map-torus
    ( first-boundary-three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph ∘ first-boundary-map-pants-graph)
    ( unit-map-torus-𝕊¹ (int-ℕ 2))
    ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( refl-htpy)
    ( compute-tr-power-two-is-involution-tr-loop-𝕊¹
      ( first-boundary-three-sheeted-cover-pants-graph)
      ( is-involution-tr-loop-first-boundary-three-sheeted-cover-pants-graph))
    ( x)
equiv-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr x)) =
  equiv-reindexing-family-of-sets-𝕊¹-map-torus
    ( second-boundary-three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph ∘ second-boundary-map-pants-graph)
    ( unit-map-torus-𝕊¹ (int-ℕ 3))
    ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 3))
    ( refl-htpy)
    ( compute-tr-power-three-is-cyclic-tr-loop-𝕊¹
      ( second-boundary-three-sheeted-cover-pants-graph)
      ( is-cyclic-tr-loop-second-boundary-three-sheeted-cover-pants-graph))
    ( x)
equiv-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr x) =
  equiv-reindexing-family-of-sets-𝕊¹-map-torus
    ( third-boundary-three-sheeted-cover-pants-graph)
    ( is-set-three-sheeted-cover-pants-graph ∘ third-boundary-map-pants-graph)
    ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
    ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4))
    ( compute-tr-power-neg-three-is-involution-tr-loop-𝕊¹
      ( third-boundary-three-sheeted-cover-pants-graph)
      ( is-involution-tr-loop-third-boundary-three-sheeted-cover-pants-graph))
    ( compute-tr-power-four-is-involution-tr-loop-𝕊¹
      ( third-boundary-three-sheeted-cover-pants-graph)
      ( is-involution-tr-loop-third-boundary-three-sheeted-cover-pants-graph))
    ( x)

descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  descent-data-pushout span-diagram-finite-Seifert-type-2-3-4 lzero lzero
pr1 descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  left-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
pr1 (pr2 descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4) =
  right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
pr2 (pr2 descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4) =
  equiv-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
```

### The three-sheeted cover of `M(2,3,4)`

```agda
three-sheeted-cover-finite-Seifert-type-2-3-4 :
  finite-Seifert-type-2-3-4 → UU lzero
three-sheeted-cover-finite-Seifert-type-2-3-4 =
  family-cocone-descent-data-pushout
    ( up-pushout
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
    ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)

equiv-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  equiv-descent-data-pushout
    ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( descent-data-family-cocone-span-diagram
      ( cocone-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
      ( three-sheeted-cover-finite-Seifert-type-2-3-4))
equiv-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  inv-equiv-family-cocone-descent-data-pushout
    ( up-pushout
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
    ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)

total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 : UU lzero
total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  Σ finite-Seifert-type-2-3-4 three-sheeted-cover-finite-Seifert-type-2-3-4
```

## Properties

### The fibers of the three-sheeted cover are sets

```agda
abstract
  is-set-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    (x : finite-Seifert-type-2-3-4) →
    is-set (three-sheeted-cover-finite-Seifert-type-2-3-4 x)
  is-set-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    dependent-cogap
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( ( λ a →
          is-set-equiv
            ( three-sheeted-cover-pants-graph (pr1 a))
            ( compute-left-family-cocone-descent-data-pushout
              ( up-pushout
                ( left-map-span-finite-Seifert-type
                  ( int-ℕ 2)
                  ( int-ℕ 3)
                  ( int-ℕ 4))
                ( right-map-span-finite-Seifert-type
                  ( int-ℕ 2)
                  ( int-ℕ 3)
                  ( int-ℕ 4)))
              ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( a))
            ( is-set-three-sheeted-cover-pants-graph (pr1 a))) ,
        ( λ where
          ( inl (inl u)) →
            is-set-equiv
              ( first-boundary-three-sheeted-cover-pants-graph u)
              ( compute-right-family-cocone-descent-data-pushout
                ( up-pushout
                  ( left-map-span-finite-Seifert-type
                    ( int-ℕ 2)
                    ( int-ℕ 3)
                    ( int-ℕ 4))
                  ( right-map-span-finite-Seifert-type
                    ( int-ℕ 2)
                    ( int-ℕ 3)
                    ( int-ℕ 4)))
                ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( inl (inl u)))
              ( is-set-three-sheeted-cover-pants-graph
                ( first-boundary-map-pants-graph u))
          ( inl (inr u)) →
            is-set-equiv
              ( second-boundary-three-sheeted-cover-pants-graph u)
              ( compute-right-family-cocone-descent-data-pushout
                ( up-pushout
                  ( left-map-span-finite-Seifert-type
                    ( int-ℕ 2)
                    ( int-ℕ 3)
                    ( int-ℕ 4))
                  ( right-map-span-finite-Seifert-type
                    ( int-ℕ 2)
                    ( int-ℕ 3)
                    ( int-ℕ 4)))
                ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( inl (inr u)))
              ( is-set-three-sheeted-cover-pants-graph
                ( second-boundary-map-pants-graph u))
          ( inr u) →
            is-set-equiv
              ( third-boundary-three-sheeted-cover-pants-graph u)
              ( compute-right-family-cocone-descent-data-pushout
                ( up-pushout
                  ( left-map-span-finite-Seifert-type
                    ( int-ℕ 2)
                    ( int-ℕ 3)
                    ( int-ℕ 4))
                  ( right-map-span-finite-Seifert-type
                    ( int-ℕ 2)
                    ( int-ℕ 3)
                    ( int-ℕ 4)))
                ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( inr u))
              ( is-set-three-sheeted-cover-pants-graph
                ( third-boundary-map-pants-graph u))) ,
        ( λ s → eq-is-prop (is-prop-is-set _)))
```

### The flattening lemma for the three-sheeted cover

```agda
abstract
  up-cocone-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    universal-property-pushout
      ( vertical-map-span-flattening-descent-data-pushout
        ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( cocone-flattening-descent-data-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( cocone-pushout
          ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
          ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
        ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( equiv-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
  up-cocone-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    flattening-lemma-descent-data-pushout
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( cocone-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
      ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( equiv-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( up-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
```

### Total spaces of families over the torus that are constant in the second variable

```agda
module _
  {l1 l2 : Level} {T : UU l1} (P : 𝕊¹ → UU l2) (c : T → Σ 𝕊¹ P)
  where

  map-product-chart-total-space-family-torus :
    T × 𝕊¹ → Σ (𝕊¹ × 𝕊¹) (P ∘ pr1)
  map-product-chart-total-space-family-torus (x , t) =
    ((pr1 (c x) , t) , pr2 (c x))

  is-equiv-map-product-chart-total-space-family-torus :
    is-equiv c → is-equiv map-product-chart-total-space-family-torus
  is-equiv-map-product-chart-total-space-family-torus H =
    is-equiv-comp
      ( λ (((u , y) , t) : Σ 𝕊¹ P × 𝕊¹) → ((u , t) , y))
      ( map-product c id)
      ( is-equiv-map-product c id H is-equiv-id)
      ( is-equiv-is-invertible
        ( λ ((u , t) , y) → ((u , y) , t))
        ( refl-htpy)
        ( refl-htpy))
```

### The five circles in the total spaces of the restrictions to the filling circles

```agda
double-map-first-boundary-three-sheeted-cover-pants-graph :
  𝕊¹ → Σ 𝕊¹ first-boundary-three-sheeted-cover-pants-graph
double-map-first-boundary-three-sheeted-cover-pants-graph =
  double-map-total-space-transposition-cover-𝕊¹
    ( first-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
    ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph)

single-map-first-boundary-three-sheeted-cover-pants-graph :
  𝕊¹ → Σ 𝕊¹ first-boundary-three-sheeted-cover-pants-graph
single-map-first-boundary-three-sheeted-cover-pants-graph =
  single-map-total-space-transposition-cover-𝕊¹
    ( first-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
    ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph)

map-second-boundary-three-sheeted-cover-pants-graph :
  𝕊¹ → Σ 𝕊¹ second-boundary-three-sheeted-cover-pants-graph
map-second-boundary-three-sheeted-cover-pants-graph =
  map-compute-total-space-cycle-cover-𝕊¹
    ( second-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
    ( coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph)

double-map-third-boundary-three-sheeted-cover-pants-graph :
  𝕊¹ → Σ 𝕊¹ third-boundary-three-sheeted-cover-pants-graph
double-map-third-boundary-three-sheeted-cover-pants-graph =
  double-map-total-space-transposition-cover-𝕊¹
    ( third-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
    ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)

single-map-third-boundary-three-sheeted-cover-pants-graph :
  𝕊¹ → Σ 𝕊¹ third-boundary-three-sheeted-cover-pants-graph
single-map-third-boundary-three-sheeted-cover-pants-graph =
  single-map-total-space-transposition-cover-𝕊¹
    ( third-boundary-three-sheeted-cover-pants-graph)
    ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
    ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)
```

### The span of five tori and five circles

The total space of the three-sheeted cover of the pants graph is denoted `W̃`.
The five tori are attached to `W̃ × 𝕊¹` along the lifts of the three boundary
maps, in the order `A₀`, `A₂`, `B₀`, `C₁`, `C₀` of {{#cite Yang26}}.

```agda
total-space-three-sheeted-cover-pants-graph : UU lzero
total-space-three-sheeted-cover-pants-graph =
  Σ pants-graph three-sheeted-cover-pants-graph

spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  UU lzero
spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) + ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹))

codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  UU lzero
codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  ((𝕊¹ + 𝕊¹) + 𝕊¹) + (𝕊¹ + 𝕊¹)

boundary-map-total-space-three-sheeted-cover-pants-graph :
  ((𝕊¹ + 𝕊¹) + 𝕊¹) + (𝕊¹ + 𝕊¹) → total-space-three-sheeted-cover-pants-graph
boundary-map-total-space-three-sheeted-cover-pants-graph (inl (inl (inl v))) =
  map-Σ-map-base
    ( first-boundary-map-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( double-map-first-boundary-three-sheeted-cover-pants-graph v)
boundary-map-total-space-three-sheeted-cover-pants-graph (inl (inl (inr v))) =
  map-Σ-map-base
    ( first-boundary-map-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( single-map-first-boundary-three-sheeted-cover-pants-graph v)
boundary-map-total-space-three-sheeted-cover-pants-graph (inl (inr v)) =
  map-Σ-map-base
    ( second-boundary-map-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( map-second-boundary-three-sheeted-cover-pants-graph v)
boundary-map-total-space-three-sheeted-cover-pants-graph (inr (inl v)) =
  map-Σ-map-base
    ( third-boundary-map-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( double-map-third-boundary-three-sheeted-cover-pants-graph v)
boundary-map-total-space-three-sheeted-cover-pants-graph (inr (inr v)) =
  map-Σ-map-base
    ( third-boundary-map-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( single-map-third-boundary-three-sheeted-cover-pants-graph v)

left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  total-space-three-sheeted-cover-pants-graph × 𝕊¹
left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inl (v , t)))) =
  ( boundary-map-total-space-three-sheeted-cover-pants-graph
      ( inl (inl (inl v))) ,
    t)
left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inr (v , t)))) =
  ( boundary-map-total-space-three-sheeted-cover-pants-graph
      ( inl (inl (inr v))) ,
    t)
left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr (v , t))) =
  ( boundary-map-total-space-three-sheeted-cover-pants-graph (inl (inr v)) , t)
left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl (v , t))) =
  ( boundary-map-total-space-three-sheeted-cover-pants-graph (inr (inl v)) , t)
left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr (v , t))) =
  ( boundary-map-total-space-three-sheeted-cover-pants-graph (inr (inr v)) , t)

right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  map-coproduct
    ( map-coproduct
      ( map-coproduct
        ( unit-map-torus-𝕊¹ (int-ℕ 1))
        ( unit-map-torus-𝕊¹ (int-ℕ 2)))
      ( unit-map-torus-𝕊¹ (int-ℕ 1)))
    ( map-coproduct
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2))
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)))
```

### The equivalence of spans from the span of five tori to the flattened span

```agda
map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  total-space-three-sheeted-cover-pants-graph × 𝕊¹ →
  Σ ( pants-graph × 𝕊¹)
    ( left-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( (w , y) , t) =
  ( (w , t) , y)

is-equiv-map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  is-equiv
    map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
is-equiv-map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  is-equiv-is-invertible
    ( λ ((w , t) , y) → ((w , y) , t))
    ( refl-htpy)
    ( refl-htpy)

map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  Σ ( (𝕊¹ + 𝕊¹) + 𝕊¹)
    ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  ( map-inv-right-distributive-Σ-coproduct
    ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)) ∘
  ( map-coproduct
    ( ( map-inv-right-distributive-Σ-coproduct
        ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
          inl)) ∘
      ( map-coproduct
        ( map-compute-total-space-transposition-cover-𝕊¹
          ( first-boundary-three-sheeted-cover-pants-graph)
          ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
          ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph))
        ( map-second-boundary-three-sheeted-cover-pants-graph)))
    ( map-compute-total-space-transposition-cover-𝕊¹
      ( third-boundary-three-sheeted-cover-pants-graph)
      ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
      ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)))

is-equiv-map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  is-equiv
    map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
is-equiv-map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  is-equiv-comp _ _
    ( is-equiv-map-coproduct
      ( is-equiv-comp _ _
        ( is-equiv-map-coproduct
          ( is-equiv-map-compute-total-space-transposition-cover-𝕊¹
            ( first-boundary-three-sheeted-cover-pants-graph)
            ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
            ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph))
          ( is-equiv-map-compute-total-space-cycle-cover-𝕊¹
            ( second-boundary-three-sheeted-cover-pants-graph)
            ( equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
            ( coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph)))
        ( is-equiv-map-inv-right-distributive-Σ-coproduct
          ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
            inl)))
      ( is-equiv-map-compute-total-space-transposition-cover-𝕊¹
        ( third-boundary-three-sheeted-cover-pants-graph)
        ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
        ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)))
    ( is-equiv-map-inv-right-distributive-Σ-coproduct
      ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))

family-spanning-type-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹) → UU lzero
family-spanning-type-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  left-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
  left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)

map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 →
  Σ ( ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
    ( family-spanning-type-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4)
map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  ( map-inv-right-distributive-Σ-coproduct
    ( family-spanning-type-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4)) ∘
  ( map-coproduct
    ( ( map-inv-right-distributive-Σ-coproduct
        ( family-spanning-type-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
          inl)) ∘
      ( map-coproduct
        ( ( map-product-chart-total-space-family-torus
            ( first-boundary-three-sheeted-cover-pants-graph)
            ( map-compute-total-space-transposition-cover-𝕊¹
              ( first-boundary-three-sheeted-cover-pants-graph)
              ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
              ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph))) ∘
          ( map-inv-right-distributive-product-coproduct))
        ( map-product-chart-total-space-family-torus
          ( second-boundary-three-sheeted-cover-pants-graph)
          ( map-second-boundary-three-sheeted-cover-pants-graph))))
    ( ( map-product-chart-total-space-family-torus
        ( third-boundary-three-sheeted-cover-pants-graph)
        ( map-compute-total-space-transposition-cover-𝕊¹
          ( third-boundary-three-sheeted-cover-pants-graph)
          ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
          ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph))) ∘
      ( map-inv-right-distributive-product-coproduct)))

is-equiv-map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  is-equiv
    map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
is-equiv-map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  is-equiv-comp _ _
    ( is-equiv-map-coproduct
      ( is-equiv-comp _ _
        ( is-equiv-map-coproduct
          ( is-equiv-comp _ _
            ( is-equiv-map-equiv inv-right-distributive-product-coproduct)
            ( is-equiv-map-product-chart-total-space-family-torus
              ( first-boundary-three-sheeted-cover-pants-graph)
              ( map-compute-total-space-transposition-cover-𝕊¹
                ( first-boundary-three-sheeted-cover-pants-graph)
                ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
                ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph))
              ( is-equiv-map-compute-total-space-transposition-cover-𝕊¹
                ( first-boundary-three-sheeted-cover-pants-graph)
                ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
                ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph))))
          ( is-equiv-map-product-chart-total-space-family-torus
            ( second-boundary-three-sheeted-cover-pants-graph)
            ( map-second-boundary-three-sheeted-cover-pants-graph)
            ( is-equiv-map-compute-total-space-cycle-cover-𝕊¹
              ( second-boundary-three-sheeted-cover-pants-graph)
              ( equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
              ( coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph))))
        ( is-equiv-map-inv-right-distributive-Σ-coproduct
          ( family-spanning-type-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
            inl)))
      ( is-equiv-comp _ _
        ( is-equiv-map-equiv inv-right-distributive-product-coproduct)
        ( is-equiv-map-product-chart-total-space-family-torus
          ( third-boundary-three-sheeted-cover-pants-graph)
          ( map-compute-total-space-transposition-cover-𝕊¹
            ( third-boundary-three-sheeted-cover-pants-graph)
            ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
            ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph))
          ( is-equiv-map-compute-total-space-transposition-cover-𝕊¹
            ( third-boundary-three-sheeted-cover-pants-graph)
            ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
            ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)))))
    ( is-equiv-map-inv-right-distributive-Σ-coproduct
      ( family-spanning-type-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4))
```

### The squares of the equivalence of spans

```agda
coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  coherence-square-maps
    ( map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( vertical-map-span-flattening-descent-data-pushout
      ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inl x))) =
  refl
coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inr x))) =
  refl
coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr x)) =
  refl
coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl x)) =
  refl
coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr x)) =
  refl

inclusion-first-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  Σ 𝕊¹ first-boundary-three-sheeted-cover-pants-graph →
  Σ ( (𝕊¹ + 𝕊¹) + 𝕊¹)
    ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
inclusion-first-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( u , y) =
  ( inl (inl u) , y)

inclusion-second-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  Σ 𝕊¹ second-boundary-three-sheeted-cover-pants-graph →
  Σ ( (𝕊¹ + 𝕊¹) + 𝕊¹)
    ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
inclusion-second-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( u , y) =
  ( inl (inr u) , y)

inclusion-third-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  Σ 𝕊¹ third-boundary-three-sheeted-cover-pants-graph →
  Σ ( (𝕊¹ + 𝕊¹) + 𝕊¹)
    ( right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
inclusion-third-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( u , y) =
  ( inr u , y)

coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  coherence-square-maps
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( horizontal-map-span-flattening-descent-data-pushout
      ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inl x))) =
  ap
    ( inclusion-first-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( htpy-square-unit-map-torus-two-double-map-transposition-cover-𝕊¹
      ( first-boundary-three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph ∘ first-boundary-map-pants-graph)
      ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
      ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph)
      ( x))
coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl (inr x))) =
  ap
    ( inclusion-first-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( htpy-square-unit-map-torus-two-single-map-transposition-cover-𝕊¹
      ( first-boundary-three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph ∘ first-boundary-map-pants-graph)
      ( equiv-chart-first-boundary-three-sheeted-cover-pants-graph)
      ( coherence-square-chart-first-boundary-three-sheeted-cover-pants-graph)
      ( x))
coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr x)) =
  ap
    ( inclusion-second-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( htpy-square-unit-map-torus-three-map-cycle-cover-𝕊¹
      ( second-boundary-three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph ∘ second-boundary-map-pants-graph)
      ( equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
      ( coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph)
      ( x))
coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inl x)) =
  ap
    ( inclusion-third-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( htpy-square-map-torus-neg-three-four-double-map-transposition-cover-𝕊¹
      ( third-boundary-three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph ∘ third-boundary-map-pants-graph)
      ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
      ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)
      ( x))
coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr (inr x)) =
  ap
    ( inclusion-third-boundary-total-space-right-family-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( htpy-square-map-torus-neg-three-four-single-map-transposition-cover-𝕊¹
      ( third-boundary-three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph ∘ third-boundary-map-pants-graph)
      ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
      ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph)
      ( x))
```

### The total space of the three-sheeted cover is a pushout of five tori and five circles

```agda
cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  cocone
    ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  comp-cocone-hom-span
    ( vertical-map-span-flattening-descent-data-pushout
      ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( horizontal-map-span-flattening-descent-data-pushout
      ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-flattening-descent-data-pushout
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( cocone-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
      ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( equiv-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
    ( coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)

abstract
  up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    universal-property-pushout
      ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    universal-property-pushout-extended-by-equivalences
      ( vertical-map-span-flattening-descent-data-pushout
        ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-flattening-descent-data-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( cocone-pushout
          ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
          ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
        ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( equiv-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( up-cocone-flattening-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-equiv-map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-equiv-map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-equiv-map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

### The projection of the three-sheeted cover is a map of pushouts

The projection `Σ M(2,3,4) Q → M(2,3,4)` is the map of pushouts induced by the
morphism of spans from the span of five tori to the defining span of `M(2,3,4)`
that consists of the projection `W̃ × 𝕊¹ → (𝕊¹ ∨ 𝕊¹) × 𝕊¹` and the projections of
the total spaces of the restrictions of the cover to the three tori and the
three filling circles.

```agda
htpy-cocone-map-pr1-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  htpy-cocone
    ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-map
      ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( pr1))
    ( comp-cocone-hom-span
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( pr1 ∘
        map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( pr1 ∘
        map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( pr1 ∘
        map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
      ( pr1 ·l
        coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( pr1 ·l
        coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
htpy-cocone-map-pr1-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  htpy-cocone-map-pr1-comp-cocone-hom-span-flattening-descent-data-pushout
    ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
    ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
    ( cocone-pushout
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
    ( descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( equiv-descent-data-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

### The total space of the cover of the pants graph is a bouquet of four circles

```agda
bouquet-structure-total-space-three-sheeted-cover-pants-graph :
  bouquet-structure
    ( index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles)
    ( total-space-three-sheeted-cover-pants-graph)
bouquet-structure-total-space-three-sheeted-cover-pants-graph =
  bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)

up-bouquet-structure-total-space-three-sheeted-cover-pants-graph :
  universal-property-bouquet-of-circles
    ( bouquet-structure-total-space-three-sheeted-cover-pants-graph)
up-bouquet-structure-total-space-three-sheeted-cover-pants-graph =
  up-bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
    ( bouquet-structure-pants-graph)
    ( three-sheeted-cover-pants-graph)
    ( equiv-chart-three-sheeted-cover-pants-graph)
    ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
    ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
    ( up-bouquet-structure-pants-graph)
```

### The free loops of the five boundary maps

In terms of the four loops `ξ₁ , ξ₂ , ξ₃ , ξ₄` of the bouquet structure of `W̃`,
the five boundary maps have the free loops `ξ₁`, `ξ₃`, `ξ₄ ∙ ξ₂`,
`ξ₄⁻¹ ∙ (ξ₃⁻¹ ∙ ξ₁⁻¹)` and `ξ₂⁻¹`.

```agda
module _
  (let
    v₀ =
      base-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-pants-graph))
  (let
    ξ =
      loop-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-pants-graph))
  where

  has-free-loop-first-boundary-map-total-space-three-sheeted-cover-pants-graph :
    has-free-loop-map-𝕊¹
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
        inl ∘ inl ∘ inl)
      ( v₀ , ξ (inl (inl star)))
  has-free-loop-first-boundary-map-total-space-three-sheeted-cover-pants-graph =
    has-free-loop-double-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles
      ( bouquet-structure-pants-graph)
      ( three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph)
      ( equiv-chart-three-sheeted-cover-pants-graph)
      ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
      ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
      ( first-boundary-map-pants-graph)
      ( has-free-loop-first-boundary-map-pants-graph)

  has-free-loop-second-boundary-map-total-space-three-sheeted-cover-pants-graph :
    has-free-loop-map-𝕊¹
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
        inl ∘ inl ∘ inr)
      ( v₀ , ξ (inr (inl star)))
  has-free-loop-second-boundary-map-total-space-three-sheeted-cover-pants-graph =
    has-free-loop-single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles
      ( bouquet-structure-pants-graph)
      ( three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph)
      ( equiv-chart-three-sheeted-cover-pants-graph)
      ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
      ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
      ( first-boundary-map-pants-graph)
      ( has-free-loop-first-boundary-map-pants-graph)

  has-free-loop-third-boundary-map-total-space-three-sheeted-cover-pants-graph :
    has-free-loop-map-𝕊¹
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘ inl ∘ inr)
      ( v₀ , ξ (inr (inr star)) ∙ ξ (inl (inr star)))
  has-free-loop-third-boundary-map-total-space-three-sheeted-cover-pants-graph =
    has-free-loop-map-second-boundary-three-sheeted-cover-bouquet-of-two-circles
      ( bouquet-structure-pants-graph)
      ( three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph)
      ( equiv-chart-three-sheeted-cover-pants-graph)
      ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
      ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
      ( second-boundary-map-pants-graph)
      ( has-free-loop-second-boundary-map-pants-graph)

  has-free-loop-fourth-boundary-map-total-space-three-sheeted-cover-pants-graph :
    has-free-loop-map-𝕊¹
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘ inr ∘ inl)
      ( v₀ ,
        inv (ξ (inr (inr star))) ∙
        ( inv (ξ (inr (inl star))) ∙ inv (ξ (inl (inl star)))))
  has-free-loop-fourth-boundary-map-total-space-three-sheeted-cover-pants-graph =
    has-free-loop-double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles
      ( bouquet-structure-pants-graph)
      ( three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph)
      ( equiv-chart-three-sheeted-cover-pants-graph)
      ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
      ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
      ( third-boundary-map-pants-graph)
      ( has-free-loop-third-boundary-map-pants-graph)

  has-free-loop-fifth-boundary-map-total-space-three-sheeted-cover-pants-graph :
    has-free-loop-map-𝕊¹
      ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘ inr ∘ inr)
      ( v₀ , inv (ξ (inl (inr star))))
  has-free-loop-fifth-boundary-map-total-space-three-sheeted-cover-pants-graph =
    has-free-loop-single-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles
      ( bouquet-structure-pants-graph)
      ( three-sheeted-cover-pants-graph)
      ( is-set-three-sheeted-cover-pants-graph)
      ( equiv-chart-three-sheeted-cover-pants-graph)
      ( coherence-square-first-loop-three-sheeted-cover-pants-graph)
      ( coherence-square-second-loop-three-sheeted-cover-pants-graph)
      ( third-boundary-map-pants-graph)
      ( has-free-loop-third-boundary-map-pants-graph)
```

## References

{{#bibliography}}
