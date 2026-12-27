# The inversion family over the circle

```agda
module synthetic-homotopy-theory.inversion-family-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositions
open import foundation.transport-along-identifications
open import foundation.unit-type
open import foundation.univalence
open import foundation.universal-property-unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.coequalizers
open import synthetic-homotopy-theory.coforks
open import synthetic-homotopy-theory.fillings-three-sheeted-covers-circle
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.inversion-mapping-torus-circle
open import synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-coequalizers
```

</details>

## Idea

The inversion map of the [circle](synthetic-homotopy-theory.circle.md) is an
involution. More precisely, there is a
[homotopy](foundation-core.homotopies.md) `inv-𝕊¹ ∘ inv-𝕊¹ ~ id` whose value at
the base point is the canonical identification `inv-𝕊¹ (inv-𝕊¹ base) ＝ base`.

The {{#concept "inversion family" Disambiguation="over the circle" Agda=inversion-family-𝕊¹}}
is the type family over the circle with fiber `𝕊¹` at the base point and with
[transport](foundation-core.transport-along-identifications.md) along the loop
given by the inversion map. Its total space is the
[inversion mapping torus](synthetic-homotopy-theory.inversion-mapping-torus-circle.md)
of the circle.

## Definitions

### The inversion map of the circle is an involution

```agda
has-free-loop-inv-𝕊¹ :
  has-free-loop-map-𝕊¹ inv-𝕊¹ (base-𝕊¹ , inv loop-𝕊¹)
pr1 has-free-loop-inv-𝕊¹ = compute-base-inv-𝕊¹
pr2 has-free-loop-inv-𝕊¹ = compute-loop-inv-𝕊¹

has-free-loop-comp-inv-𝕊¹ :
  has-free-loop-map-𝕊¹ (inv-𝕊¹ ∘ inv-𝕊¹) (base-𝕊¹ , loop-𝕊¹)
has-free-loop-comp-inv-𝕊¹ =
  has-free-loop-concat-map-𝕊¹
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( has-free-loop-comp-map-𝕊¹ inv-𝕊¹ inv-𝕊¹ has-free-loop-inv-𝕊¹)
    ( compute-base-inv-𝕊¹)
    ( ( ap (_∙ compute-base-inv-𝕊¹) (ap-inv inv-𝕊¹ loop-𝕊¹)) ∙
      ( coherence-square-inv-loops-Id
        ( ap inv-𝕊¹ loop-𝕊¹)
        ( compute-base-inv-𝕊¹)
        ( inv loop-𝕊¹)
        ( compute-loop-inv-𝕊¹)) ∙
      ( ap (compute-base-inv-𝕊¹ ∙_) (inv-inv loop-𝕊¹)))

is-involution-inv-𝕊¹ : inv-𝕊¹ ∘ inv-𝕊¹ ~ id
is-involution-inv-𝕊¹ =
  htpy-has-free-loop-map-𝕊¹
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( id)
    ( base-𝕊¹ , loop-𝕊¹)
    ( has-free-loop-comp-inv-𝕊¹)
    ( refl , right-unit ∙ ap-id loop-𝕊¹)

compute-base-is-involution-inv-𝕊¹ :
  is-involution-inv-𝕊¹ base-𝕊¹ ＝
  ap inv-𝕊¹ compute-base-inv-𝕊¹ ∙ compute-base-inv-𝕊¹
compute-base-is-involution-inv-𝕊¹ =
  ( compute-base-htpy-has-free-loop-map-𝕊¹
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( id)
    ( base-𝕊¹ , loop-𝕊¹)
    ( has-free-loop-comp-inv-𝕊¹)
    ( refl , right-unit ∙ ap-id loop-𝕊¹)) ∙
  ( right-unit)

is-equiv-inv-𝕊¹ : is-equiv inv-𝕊¹
is-equiv-inv-𝕊¹ =
  is-equiv-is-invertible inv-𝕊¹ is-involution-inv-𝕊¹ is-involution-inv-𝕊¹

equiv-inv-𝕊¹ : 𝕊¹ ≃ 𝕊¹
pr1 equiv-inv-𝕊¹ = inv-𝕊¹
pr2 equiv-inv-𝕊¹ = is-equiv-inv-𝕊¹
```

### The inversion family over the circle

```agda
bouquet-structure-UU-inversion-family-𝕊¹ : bouquet-structure unit (UU lzero)
pr1 bouquet-structure-UU-inversion-family-𝕊¹ = 𝕊¹
pr2 bouquet-structure-UU-inversion-family-𝕊¹ _ = eq-equiv equiv-inv-𝕊¹

inversion-family-𝕊¹ : 𝕊¹ → UU lzero
inversion-family-𝕊¹ =
  map-inv-is-equiv
    ( up-bouquet-structure-𝕊¹ (UU lzero))
    ( bouquet-structure-UU-inversion-family-𝕊¹)

eq-ev-bouquet-structure-inversion-family-𝕊¹ :
  ev-bouquet-structure bouquet-structure-𝕊¹ (UU lzero) inversion-family-𝕊¹ ＝
  bouquet-structure-UU-inversion-family-𝕊¹
eq-ev-bouquet-structure-inversion-family-𝕊¹ =
  is-section-map-inv-is-equiv
    ( up-bouquet-structure-𝕊¹ (UU lzero))
    ( bouquet-structure-UU-inversion-family-𝕊¹)

equiv-chart-inversion-family-𝕊¹ : 𝕊¹ ≃ inversion-family-𝕊¹ base-𝕊¹
equiv-chart-inversion-family-𝕊¹ =
  equiv-chart-eq-ev-bouquet-structure-UU
    ( bouquet-structure-𝕊¹)
    ( inversion-family-𝕊¹)
    ( bouquet-structure-UU-inversion-family-𝕊¹)
    ( eq-ev-bouquet-structure-inversion-family-𝕊¹)

coherence-square-chart-inversion-family-𝕊¹ :
  coherence-square-maps
    ( inv-𝕊¹)
    ( map-equiv equiv-chart-inversion-family-𝕊¹)
    ( map-equiv equiv-chart-inversion-family-𝕊¹)
    ( tr inversion-family-𝕊¹ loop-𝕊¹)
coherence-square-chart-inversion-family-𝕊¹ t =
  ( coherence-square-chart-eq-ev-bouquet-structure-UU
    ( bouquet-structure-𝕊¹)
    ( inversion-family-𝕊¹)
    ( bouquet-structure-UU-inversion-family-𝕊¹)
    ( eq-ev-bouquet-structure-inversion-family-𝕊¹)
    ( star)
    ( t)) ∙
  ( ap
    ( map-equiv equiv-chart-inversion-family-𝕊¹)
    ( htpy-eq (ap map-equiv (is-section-eq-equiv equiv-inv-𝕊¹)) t))
```

### The cofork on the total space of the inversion family

```agda
total-space-inversion-family-𝕊¹ : UU lzero
total-space-inversion-family-𝕊¹ = Σ 𝕊¹ inversion-family-𝕊¹

vertex-total-space-inversion-family-𝕊¹ : 𝕊¹ → total-space-inversion-family-𝕊¹
vertex-total-space-inversion-family-𝕊¹ =
  vertex-total-space-family-bouquet-structure
    ( bouquet-structure-𝕊¹)
    ( inversion-family-𝕊¹)
    ( equiv-chart-inversion-family-𝕊¹)
    ( λ _ → inv-𝕊¹)
    ( λ _ → coherence-square-chart-inversion-family-𝕊¹)

edge-total-space-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  vertex-total-space-inversion-family-𝕊¹ t ＝
  vertex-total-space-inversion-family-𝕊¹ (inv-𝕊¹ t)
edge-total-space-inversion-family-𝕊¹ =
  edge-total-space-family-bouquet-structure
    ( bouquet-structure-𝕊¹)
    ( inversion-family-𝕊¹)
    ( equiv-chart-inversion-family-𝕊¹)
    ( λ _ → inv-𝕊¹)
    ( λ _ → coherence-square-chart-inversion-family-𝕊¹)
    ( star)

cofork-total-space-inversion-family-𝕊¹ :
  cofork double-arrow-inversion-mapping-torus-𝕊¹ total-space-inversion-family-𝕊¹
pr1 cofork-total-space-inversion-family-𝕊¹ =
  vertex-total-space-inversion-family-𝕊¹
pr2 cofork-total-space-inversion-family-𝕊¹ =
  edge-total-space-inversion-family-𝕊¹
```

## Properties

### The total space of the inversion family is the inversion mapping torus

```agda
abstract
  up-cofork-total-space-inversion-family-𝕊¹ :
    universal-property-coequalizer
      ( double-arrow-inversion-mapping-torus-𝕊¹)
      ( cofork-total-space-inversion-family-𝕊¹)
  up-cofork-total-space-inversion-family-𝕊¹ Z =
    is-equiv-comp
      ( tot (λ g K → K star))
      ( ev-vertex-edge-total-space-family-bouquet-structure
        ( bouquet-structure-𝕊¹)
        ( inversion-family-𝕊¹)
        ( equiv-chart-inversion-family-𝕊¹)
        ( λ _ → inv-𝕊¹)
        ( λ _ → coherence-square-chart-inversion-family-𝕊¹)
        ( Z))
      ( is-equiv-ev-vertex-edge-total-space-family-bouquet-structure
        ( bouquet-structure-𝕊¹)
        ( inversion-family-𝕊¹)
        ( equiv-chart-inversion-family-𝕊¹)
        ( λ _ → inv-𝕊¹)
        ( λ _ → coherence-square-chart-inversion-family-𝕊¹)
        ( Z)
        ( up-bouquet-structure-𝕊¹))
      ( is-equiv-tot-is-fiberwise-equiv
        ( λ g → dependent-universal-property-unit (λ _ → g ~ g ∘ inv-𝕊¹)))

map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ :
  inversion-mapping-torus-𝕊¹ → total-space-inversion-family-𝕊¹
map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ =
  map-universal-property-coequalizer
    ( double-arrow-inversion-mapping-torus-𝕊¹)
    ( cofork-inversion-mapping-torus-𝕊¹)
    ( up-standard-coequalizer double-arrow-inversion-mapping-torus-𝕊¹)
    ( cofork-total-space-inversion-family-𝕊¹)

eq-cofork-map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ :
  cofork-map
    ( double-arrow-inversion-mapping-torus-𝕊¹)
    ( cofork-inversion-mapping-torus-𝕊¹)
    ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹) ＝
  cofork-total-space-inversion-family-𝕊¹
eq-cofork-map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ =
  is-section-map-inv-is-equiv
    ( up-standard-coequalizer
      ( double-arrow-inversion-mapping-torus-𝕊¹)
      ( total-space-inversion-family-𝕊¹))
    ( cofork-total-space-inversion-family-𝕊¹)

is-equiv-map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ :
  is-equiv map-total-space-inversion-family-inversion-mapping-torus-𝕊¹
is-equiv-map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ =
  is-equiv-eq-cofork-map-universal-property-coequalizer
    ( double-arrow-inversion-mapping-torus-𝕊¹)
    ( cofork-inversion-mapping-torus-𝕊¹)
    ( cofork-total-space-inversion-family-𝕊¹)
    ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
    ( eq-cofork-map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
    ( up-standard-coequalizer double-arrow-inversion-mapping-torus-𝕊¹)
    ( up-cofork-total-space-inversion-family-𝕊¹)
```

### The total space of the inversion family is a 1-type

```agda
abstract
  is-1-type-inversion-family-𝕊¹ :
    (x : 𝕊¹) → is-1-type (inversion-family-𝕊¹ x)
  is-1-type-inversion-family-𝕊¹ =
    function-apply-dependent-universal-property-𝕊¹
      ( λ x → is-1-type (inversion-family-𝕊¹ x))
      ( is-1-type-equiv' 𝕊¹ equiv-chart-inversion-family-𝕊¹ is-1-type-𝕊¹)
      ( eq-is-prop (is-prop-is-1-type _))

  is-1-type-total-space-inversion-family-𝕊¹ :
    is-1-type total-space-inversion-family-𝕊¹
  is-1-type-total-space-inversion-family-𝕊¹ =
    is-1-type-Σ is-1-type-𝕊¹ is-1-type-inversion-family-𝕊¹
```

### The equivalence preserves the inverted free loops

```agda
eq-map-inverted-free-loop-total-space-inversion-family-inversion-mapping-torus-𝕊¹ :
  map-inverted-free-loop
    ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
    ( inverted-free-loop-inversion-mapping-torus-𝕊¹) ＝
  inverted-free-loop-cofork-inversion-𝕊¹ cofork-total-space-inversion-family-𝕊¹
eq-map-inverted-free-loop-total-space-inversion-family-inversion-mapping-torus-𝕊¹ =
  ( inv
    ( naturality-inverted-free-loop-cofork-inversion-𝕊¹
      ( cofork-inversion-mapping-torus-𝕊¹)
      ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹))) ∙
  ( ap
    ( inverted-free-loop-cofork-inversion-𝕊¹)
    ( eq-cofork-map-total-space-inversion-family-inversion-mapping-torus-𝕊¹))
```
