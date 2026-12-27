# The circle bundle over the real projective plane

```agda
module synthetic-homotopy-theory.circle-bundle-real-projective-plane where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.contractible-maps
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.mere-equivalences
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.span-diagrams
open import foundation.transport-along-identifications
open import foundation.truncated-maps
open import foundation.truncation-levels
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.unit-type
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.base-change-families-maps-out-of-circle
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.descent-data-pushouts
open import synthetic-homotopy-theory.descent-pushouts
open import synthetic-homotopy-theory.equivalences-descent-data-pushouts
open import synthetic-homotopy-theory.fillings-three-sheeted-covers-circle
open import synthetic-homotopy-theory.finite-seifert-type-2-2-4
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.flattening-lemma-pushouts
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.homotopies-maps-out-of-torus
open import synthetic-homotopy-theory.inversion-family-circle
open import synthetic-homotopy-theory.inversion-mapping-torus-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.real-projective-plane
open import synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

The finite Seifert type `M(2,2,4)` is the total space of a family of
[circles](synthetic-homotopy-theory.circle.md) over the
[real projective plane](synthetic-homotopy-theory.real-projective-plane.md)
{{#cite Yang26}}. The real projective plane is the cofiber of the degree two
map of the circle, and the family is defined by descent data:

- On the circle it is the
  [inversion family](synthetic-homotopy-theory.inversion-family-circle.md) `D`,
  whose total space is the inversion mapping torus `K`.
- On the point it is the circle.
- The restriction `D₂` of `D` along the degree two map has trivial monodromy,
  because the inversion map is an involution. It is trivialized by a family of
  equivalences `τ u : 𝕊¹ ≃ D₂ u`, and the two families are glued by the
  equivalences `v ↦ u⁴ · (τ u)⁻¹ v`.

## Definitions

### The restriction of the inversion family along the degree two map

```agda
has-free-loop-power-two-𝕊¹ :
  has-free-loop-map-𝕊¹ (power-int-𝕊¹ (int-ℕ 2)) (base-𝕊¹ , loop-𝕊¹ ∙ loop-𝕊¹)
pr1 has-free-loop-power-two-𝕊¹ = compute-base-power-int-𝕊¹ (int-ℕ 2)
pr2 has-free-loop-power-two-𝕊¹ = compute-loop-power-int-𝕊¹ (int-ℕ 2)

double-inversion-family-𝕊¹ : 𝕊¹ → UU lzero
double-inversion-family-𝕊¹ = inversion-family-𝕊¹ ∘ power-int-𝕊¹ (int-ℕ 2)

coherence-square-concat-loop-chart-inversion-family-𝕊¹ :
  coherence-square-maps
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( map-equiv equiv-chart-inversion-family-𝕊¹)
    ( map-equiv equiv-chart-inversion-family-𝕊¹)
    ( tr inversion-family-𝕊¹ (loop-𝕊¹ ∙ loop-𝕊¹))
coherence-square-concat-loop-chart-inversion-family-𝕊¹ t =
  ( tr-concat loop-𝕊¹ loop-𝕊¹ (map-equiv equiv-chart-inversion-family-𝕊¹ t)) ∙
  ( ap
    ( tr inversion-family-𝕊¹ loop-𝕊¹)
    ( coherence-square-chart-inversion-family-𝕊¹ t)) ∙
  ( coherence-square-chart-inversion-family-𝕊¹ (inv-𝕊¹ t))

equiv-chart-double-inversion-family-𝕊¹ : 𝕊¹ ≃ double-inversion-family-𝕊¹ base-𝕊¹
equiv-chart-double-inversion-family-𝕊¹ =
  equiv-chart-base-change-family-map-𝕊¹
    ( inversion-family-𝕊¹)
    ( power-int-𝕊¹ (int-ℕ 2))
    ( has-free-loop-power-two-𝕊¹)
    ( equiv-chart-inversion-family-𝕊¹)
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( coherence-square-concat-loop-chart-inversion-family-𝕊¹)

coherence-square-chart-double-inversion-family-𝕊¹ :
  coherence-square-maps
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( map-equiv equiv-chart-double-inversion-family-𝕊¹)
    ( map-equiv equiv-chart-double-inversion-family-𝕊¹)
    ( tr double-inversion-family-𝕊¹ loop-𝕊¹)
coherence-square-chart-double-inversion-family-𝕊¹ =
  coherence-square-chart-base-change-family-map-𝕊¹
    ( inversion-family-𝕊¹)
    ( power-int-𝕊¹ (int-ℕ 2))
    ( has-free-loop-power-two-𝕊¹)
    ( equiv-chart-inversion-family-𝕊¹)
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( coherence-square-concat-loop-chart-inversion-family-𝕊¹)

total-space-double-inversion-family-𝕊¹ : UU lzero
total-space-double-inversion-family-𝕊¹ = Σ 𝕊¹ double-inversion-family-𝕊¹

vertex-total-space-double-inversion-family-𝕊¹ :
  𝕊¹ → total-space-double-inversion-family-𝕊¹
vertex-total-space-double-inversion-family-𝕊¹ =
  vertex-total-space-family-bouquet-structure
    ( bouquet-structure-𝕊¹)
    ( double-inversion-family-𝕊¹)
    ( equiv-chart-double-inversion-family-𝕊¹)
    ( λ _ → inv-𝕊¹ ∘ inv-𝕊¹)
    ( λ _ → coherence-square-chart-double-inversion-family-𝕊¹)

edge-total-space-double-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  vertex-total-space-double-inversion-family-𝕊¹ t ＝
  vertex-total-space-double-inversion-family-𝕊¹ (inv-𝕊¹ (inv-𝕊¹ t))
edge-total-space-double-inversion-family-𝕊¹ =
  edge-total-space-family-bouquet-structure
    ( bouquet-structure-𝕊¹)
    ( double-inversion-family-𝕊¹)
    ( equiv-chart-double-inversion-family-𝕊¹)
    ( λ _ → inv-𝕊¹ ∘ inv-𝕊¹)
    ( λ _ → coherence-square-chart-double-inversion-family-𝕊¹)
    ( star)

loop-total-space-double-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  vertex-total-space-double-inversion-family-𝕊¹ t ＝
  vertex-total-space-double-inversion-family-𝕊¹ t
loop-total-space-double-inversion-family-𝕊¹ t =
  ( edge-total-space-double-inversion-family-𝕊¹ t) ∙
  ( ap vertex-total-space-double-inversion-family-𝕊¹ (is-involution-inv-𝕊¹ t))
```

### The torus chart of the total space of the restriction

```agda
map-torus-total-space-double-inversion-family-𝕊¹ :
  𝕊¹ × 𝕊¹ → total-space-double-inversion-family-𝕊¹
map-torus-total-space-double-inversion-family-𝕊¹ (u , t) =
  map-apply-universal-property-𝕊¹
    ( vertex-total-space-double-inversion-family-𝕊¹ t)
    ( loop-total-space-double-inversion-family-𝕊¹ t)
    ( u)

compute-base-map-torus-total-space-double-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  map-torus-total-space-double-inversion-family-𝕊¹ (base-𝕊¹ , t) ＝
  vertex-total-space-double-inversion-family-𝕊¹ t
compute-base-map-torus-total-space-double-inversion-family-𝕊¹ t =
  base-universal-property-𝕊¹
    ( vertex-total-space-double-inversion-family-𝕊¹ t)
    ( loop-total-space-double-inversion-family-𝕊¹ t)

Eq-pair-of-loops-map-torus-total-space-double-inversion-family-𝕊¹ :
  Eq-pair-of-loops-map-torus
    ( map-torus-total-space-double-inversion-family-𝕊¹)
    ( vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( loop-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( ap vertex-total-space-double-inversion-family-𝕊¹ loop-𝕊¹)
Eq-pair-of-loops-map-torus-total-space-double-inversion-family-𝕊¹ =
  Eq-pair-of-loops-map-torus-htpy
    ( map-torus-total-space-double-inversion-family-𝕊¹)
    ( left-circle-map-torus map-torus-total-space-double-inversion-family-𝕊¹)
    ( vertex-total-space-double-inversion-family-𝕊¹)
    ( refl-htpy)
    ( compute-base-map-torus-total-space-double-inversion-family-𝕊¹)
    ( compute-base-map-torus-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( refl)
    ( loop-universal-property-𝕊¹
      ( vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
      ( loop-total-space-double-inversion-family-𝕊¹ base-𝕊¹))
    ( right-unit)
    ( inv right-unit)
```

### The trivialization of the restriction

```agda
compute-ap-pr1-loop-total-space-double-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  ap pr1 (loop-total-space-double-inversion-family-𝕊¹ t) ＝ loop-𝕊¹
compute-ap-pr1-loop-total-space-double-inversion-family-𝕊¹ t =
  ( ap-concat pr1
    ( edge-total-space-double-inversion-family-𝕊¹ t)
    ( ap
      ( vertex-total-space-double-inversion-family-𝕊¹)
      ( is-involution-inv-𝕊¹ t))) ∙
  ( ap-binary
    ( _∙_)
    ( compute-ap-pr1-edge-total-space-family-bouquet-structure
      ( bouquet-structure-𝕊¹)
      ( double-inversion-family-𝕊¹)
      ( equiv-chart-double-inversion-family-𝕊¹)
      ( λ _ → inv-𝕊¹ ∘ inv-𝕊¹)
      ( λ _ → coherence-square-chart-double-inversion-family-𝕊¹)
      ( star)
      ( t))
    ( compute-ap-pr1-ap-vertex (is-involution-inv-𝕊¹ t))) ∙
  ( right-unit)
  where
  compute-ap-pr1-ap-vertex :
    {t t' : 𝕊¹} (q : t ＝ t') →
    ap pr1 (ap vertex-total-space-double-inversion-family-𝕊¹ q) ＝ refl
  compute-ap-pr1-ap-vertex refl = refl

has-free-loop-pr1-map-torus-total-space-double-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  has-free-loop-map-𝕊¹
    ( λ u → pr1 (map-torus-total-space-double-inversion-family-𝕊¹ (u , t)))
    ( base-𝕊¹ , loop-𝕊¹)
has-free-loop-pr1-map-torus-total-space-double-inversion-family-𝕊¹ t =
  has-free-loop-eq-loop-map-𝕊¹
    ( λ u → pr1 (map-torus-total-space-double-inversion-family-𝕊¹ (u , t)))
    ( compute-ap-pr1-loop-total-space-double-inversion-family-𝕊¹ t)
    ( has-free-loop-comp-map-𝕊¹ pr1
      ( λ u → map-torus-total-space-double-inversion-family-𝕊¹ (u , t))
      ( has-free-loop-map-apply-universal-property-𝕊¹
        ( vertex-total-space-double-inversion-family-𝕊¹ t)
        ( loop-total-space-double-inversion-family-𝕊¹ t)))

htpy-pr1-map-torus-total-space-double-inversion-family-𝕊¹ :
  pr1 ∘ map-torus-total-space-double-inversion-family-𝕊¹ ~ pr1
htpy-pr1-map-torus-total-space-double-inversion-family-𝕊¹ (u , t) =
  htpy-id-has-free-loop-map-𝕊¹
    ( λ u' → pr1 (map-torus-total-space-double-inversion-family-𝕊¹ (u' , t)))
    ( has-free-loop-pr1-map-torus-total-space-double-inversion-family-𝕊¹ t)
    ( u)

map-trivialization-double-inversion-family-𝕊¹ :
  (u : 𝕊¹) → 𝕊¹ → double-inversion-family-𝕊¹ u
map-trivialization-double-inversion-family-𝕊¹ u t =
  tr
    ( double-inversion-family-𝕊¹)
    ( htpy-pr1-map-torus-total-space-double-inversion-family-𝕊¹ (u , t))
    ( pr2 (map-torus-total-space-double-inversion-family-𝕊¹ (u , t)))

htpy-base-map-trivialization-double-inversion-family-𝕊¹ :
  map-trivialization-double-inversion-family-𝕊¹ base-𝕊¹ ~
  map-equiv equiv-chart-double-inversion-family-𝕊¹
htpy-base-map-trivialization-double-inversion-family-𝕊¹ t =
  ( ap
    ( λ r →
      tr
        ( double-inversion-family-𝕊¹)
        ( r)
        ( pr2 (map-torus-total-space-double-inversion-family-𝕊¹ (base-𝕊¹ , t))))
    ( compute-base-htpy-id-has-free-loop-map-𝕊¹
      ( λ u → pr1 (map-torus-total-space-double-inversion-family-𝕊¹ (u , t)))
      ( has-free-loop-pr1-map-torus-total-space-double-inversion-family-𝕊¹ t))) ∙
  ( dependent-identification-eq-pair
    ( compute-base-map-torus-total-space-double-inversion-family-𝕊¹ t))

abstract
  is-equiv-map-trivialization-double-inversion-family-𝕊¹ :
    (u : 𝕊¹) → is-equiv (map-trivialization-double-inversion-family-𝕊¹ u)
  is-equiv-map-trivialization-double-inversion-family-𝕊¹ =
    apply-dependent-universal-property-is-0-connected
      ( base-𝕊¹)
      ( is-0-connected-𝕊¹)
      ( λ u →
        is-equiv-Prop (map-trivialization-double-inversion-family-𝕊¹ u))
      ( is-equiv-htpy
        ( map-equiv equiv-chart-double-inversion-family-𝕊¹)
        ( htpy-base-map-trivialization-double-inversion-family-𝕊¹)
        ( is-equiv-map-equiv equiv-chart-double-inversion-family-𝕊¹))

equiv-trivialization-double-inversion-family-𝕊¹ :
  (u : 𝕊¹) → 𝕊¹ ≃ double-inversion-family-𝕊¹ u
pr1 (equiv-trivialization-double-inversion-family-𝕊¹ u) =
  map-trivialization-double-inversion-family-𝕊¹ u
pr2 (equiv-trivialization-double-inversion-family-𝕊¹ u) =
  is-equiv-map-trivialization-double-inversion-family-𝕊¹ u

htpy-map-torus-tot-trivialization-double-inversion-family-𝕊¹ :
  map-torus-total-space-double-inversion-family-𝕊¹ ~
  tot map-trivialization-double-inversion-family-𝕊¹
htpy-map-torus-tot-trivialization-double-inversion-family-𝕊¹ x =
  eq-pair-Σ (htpy-pr1-map-torus-total-space-double-inversion-family-𝕊¹ x) refl
```

### The pair of loops of the map from the torus to the total space of the inversion family

The composite of the torus chart with the map
`Σ 𝕊¹ D₂ → Σ 𝕊¹ D` over the degree two map has the pair of loops
`(j ∙ j , r)`, where `r` is the loop of the vertices and `j` is the edge at the
base point.

```agda
module _
  {l : Level} {Z : UU l}
  where

  interchange-concat-coherence-Id :
    {a b c d e f : Z} (x : a ＝ b) (y : b ＝ c) (z : c ＝ d) (w : d ＝ e)
    (u : b ＝ f) (v : f ＝ d) →
    y ∙ z ＝ u ∙ v → (x ∙ y) ∙ (z ∙ w) ＝ (x ∙ u) ∙ (v ∙ w)
  interchange-concat-coherence-Id refl y z refl u v α =
    ap (y ∙_) right-unit ∙ α ∙ ap (u ∙_) (inv right-unit)

map-total-space-double-inversion-family-𝕊¹ :
  total-space-double-inversion-family-𝕊¹ → total-space-inversion-family-𝕊¹
map-total-space-double-inversion-family-𝕊¹ =
  map-Σ-map-base (power-int-𝕊¹ (int-ℕ 2)) inversion-family-𝕊¹

eq-vertex-total-space-double-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  map-total-space-double-inversion-family-𝕊¹
    ( vertex-total-space-double-inversion-family-𝕊¹ t) ＝
  vertex-total-space-inversion-family-𝕊¹ t
eq-vertex-total-space-double-inversion-family-𝕊¹ =
  eq-vertex-base-change-family-map-𝕊¹
    ( inversion-family-𝕊¹)
    ( power-int-𝕊¹ (int-ℕ 2))
    ( has-free-loop-power-two-𝕊¹)
    ( equiv-chart-inversion-family-𝕊¹)
    ( inv-𝕊¹ ∘ inv-𝕊¹)
    ( coherence-square-concat-loop-chart-inversion-family-𝕊¹)

base-loop-total-space-inversion-family-𝕊¹ :
  vertex-total-space-inversion-family-𝕊¹ base-𝕊¹ ＝
  vertex-total-space-inversion-family-𝕊¹ base-𝕊¹
base-loop-total-space-inversion-family-𝕊¹ =
  ( edge-total-space-inversion-family-𝕊¹ base-𝕊¹) ∙
  ( ap vertex-total-space-inversion-family-𝕊¹ compute-base-inv-𝕊¹)

coherence-square-edge-total-space-double-inversion-family-𝕊¹ :
  (t : 𝕊¹) →
  ( ap
    ( map-total-space-double-inversion-family-𝕊¹)
    ( edge-total-space-double-inversion-family-𝕊¹ t)) ∙
  ( eq-vertex-total-space-double-inversion-family-𝕊¹ (inv-𝕊¹ (inv-𝕊¹ t))) ＝
  ( eq-vertex-total-space-double-inversion-family-𝕊¹ t) ∙
  ( edge-total-space-inversion-family-𝕊¹ t ∙
    edge-total-space-inversion-family-𝕊¹ (inv-𝕊¹ t))
coherence-square-edge-total-space-double-inversion-family-𝕊¹ t =
  ( coherence-square-ap-map-Σ-map-base-eq-pair-Σ
    ( inversion-family-𝕊¹)
    ( power-int-𝕊¹ (int-ℕ 2))
    ( loop-𝕊¹)
    ( compute-base-power-int-𝕊¹ (int-ℕ 2))
    ( compute-base-power-int-𝕊¹ (int-ℕ 2))
    ( loop-𝕊¹ ∙ loop-𝕊¹)
    ( compute-loop-power-int-𝕊¹ (int-ℕ 2))
    ( map-equiv equiv-chart-inversion-family-𝕊¹ t)
    ( coherence-square-concat-loop-chart-inversion-family-𝕊¹ t)) ∙
  ( ap
    ( eq-vertex-total-space-double-inversion-family-𝕊¹ t ∙_)
    ( compute-eq-pair-Σ-concat
      ( inversion-family-𝕊¹)
      ( loop-𝕊¹)
      ( loop-𝕊¹)
      ( map-equiv equiv-chart-inversion-family-𝕊¹ t)
      ( coherence-square-chart-inversion-family-𝕊¹ t)
      ( coherence-square-chart-inversion-family-𝕊¹ (inv-𝕊¹ t))))

coherence-square-loop-total-space-double-inversion-family-𝕊¹ :
  ( ap
    ( map-total-space-double-inversion-family-𝕊¹)
    ( loop-total-space-double-inversion-family-𝕊¹ base-𝕊¹)) ∙
  ( eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹) ＝
  ( eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹) ∙
  ( base-loop-total-space-inversion-family-𝕊¹ ∙
    base-loop-total-space-inversion-family-𝕊¹)
coherence-square-loop-total-space-double-inversion-family-𝕊¹ =
  ( ap
    ( _∙ eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( ap-concat
      ( map-total-space-double-inversion-family-𝕊¹)
      ( edge-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
      ( ap
        ( vertex-total-space-double-inversion-family-𝕊¹)
        ( is-involution-inv-𝕊¹ base-𝕊¹)))) ∙
  ( horizontal-concat-coherence-square-Id
    ( ap
      ( map-total-space-double-inversion-family-𝕊¹)
      ( edge-total-space-double-inversion-family-𝕊¹ base-𝕊¹))
    ( ap
      ( map-total-space-double-inversion-family-𝕊¹)
      ( ap
        ( vertex-total-space-double-inversion-family-𝕊¹)
        ( is-involution-inv-𝕊¹ base-𝕊¹)))
    ( eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( eq-vertex-total-space-double-inversion-family-𝕊¹
      ( inv-𝕊¹ (inv-𝕊¹ base-𝕊¹)))
    ( eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( edge-total-space-inversion-family-𝕊¹ base-𝕊¹ ∙
      edge-total-space-inversion-family-𝕊¹ (inv-𝕊¹ base-𝕊¹))
    ( ap
      ( vertex-total-space-inversion-family-𝕊¹)
      ( is-involution-inv-𝕊¹ base-𝕊¹))
    ( coherence-square-edge-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( ( ap
        ( _∙ eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
        ( inv
          ( ap-comp
            ( map-total-space-double-inversion-family-𝕊¹)
            ( vertex-total-space-double-inversion-family-𝕊¹)
            ( is-involution-inv-𝕊¹ base-𝕊¹)))) ∙
      ( inv
        ( nat-htpy
          ( eq-vertex-total-space-double-inversion-family-𝕊¹)
          ( is-involution-inv-𝕊¹ base-𝕊¹))))) ∙
  ( ap
    ( eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹ ∙_)
    ( ( ap
        ( λ q →
          ( edge-total-space-inversion-family-𝕊¹ base-𝕊¹ ∙
            edge-total-space-inversion-family-𝕊¹ (inv-𝕊¹ base-𝕊¹)) ∙
          ( q))
        ( ( ap
            ( ap vertex-total-space-inversion-family-𝕊¹)
            ( compute-base-is-involution-inv-𝕊¹)) ∙
          ( ap-concat
            ( vertex-total-space-inversion-family-𝕊¹)
            ( ap inv-𝕊¹ compute-base-inv-𝕊¹)
            ( compute-base-inv-𝕊¹)) ∙
          ( ap
            ( _∙ ap vertex-total-space-inversion-family-𝕊¹ compute-base-inv-𝕊¹)
            ( inv
              ( ap-comp
                ( vertex-total-space-inversion-family-𝕊¹)
                ( inv-𝕊¹)
                ( compute-base-inv-𝕊¹)))))) ∙
      ( interchange-concat-coherence-Id
        ( edge-total-space-inversion-family-𝕊¹ base-𝕊¹)
        ( edge-total-space-inversion-family-𝕊¹ (inv-𝕊¹ base-𝕊¹))
        ( ap
          ( vertex-total-space-inversion-family-𝕊¹ ∘ inv-𝕊¹)
          ( compute-base-inv-𝕊¹))
        ( ap vertex-total-space-inversion-family-𝕊¹ compute-base-inv-𝕊¹)
        ( ap vertex-total-space-inversion-family-𝕊¹ compute-base-inv-𝕊¹)
        ( edge-total-space-inversion-family-𝕊¹ base-𝕊¹)
        ( nat-htpy
          ( edge-total-space-inversion-family-𝕊¹)
          ( compute-base-inv-𝕊¹)))))

Eq-pair-of-loops-map-torus-total-space-inversion-family-𝕊¹ :
  Eq-pair-of-loops-map-torus
    ( map-total-space-double-inversion-family-𝕊¹ ∘
      map-torus-total-space-double-inversion-family-𝕊¹)
    ( vertex-total-space-inversion-family-𝕊¹ base-𝕊¹)
    ( base-loop-total-space-inversion-family-𝕊¹ ∙
      base-loop-total-space-inversion-family-𝕊¹)
    ( ap vertex-total-space-inversion-family-𝕊¹ loop-𝕊¹)
Eq-pair-of-loops-map-torus-total-space-inversion-family-𝕊¹ =
  concat-Eq-pair-of-loops-map-torus
    ( map-total-space-double-inversion-family-𝕊¹ ∘
      map-torus-total-space-double-inversion-family-𝕊¹)
    ( map-Eq-pair-of-loops-map-torus
      ( map-total-space-double-inversion-family-𝕊¹)
      ( map-torus-total-space-double-inversion-family-𝕊¹)
      ( Eq-pair-of-loops-map-torus-total-space-double-inversion-family-𝕊¹))
    ( eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
    ( coherence-square-loop-total-space-double-inversion-family-𝕊¹)
    ( ( ap
        ( _∙ eq-vertex-total-space-double-inversion-family-𝕊¹ base-𝕊¹)
        ( inv
          ( ap-comp
            ( map-total-space-double-inversion-family-𝕊¹)
            ( vertex-total-space-double-inversion-family-𝕊¹)
            ( loop-𝕊¹)))) ∙
      ( inv
        ( nat-htpy
          ( eq-vertex-total-space-double-inversion-family-𝕊¹)
          ( loop-𝕊¹))))
```

### The pair of loops of the composite of the left map of the span of `M(2,2,4)` with the equivalence `K ≃ Σ 𝕊¹ D`

```agda
module _
  {l : Level} {Y : UU l} (F : 𝕊¹ × 𝕊¹ → Y)
  where

  Eq-pair-of-loops-map-torus-eq-inverted-free-loop :
    (I I' : inverted-free-loop Y) → I ＝ I' →
    Eq-pair-of-loops-map-torus F
      ( base-free-loop (pr1 I))
      ( pr1 (pr2 I) ∙ pr1 (pr2 I))
      ( loop-free-loop (pr1 I)) →
    Eq-pair-of-loops-map-torus F
      ( base-free-loop (pr1 I'))
      ( pr1 (pr2 I') ∙ pr1 (pr2 I'))
      ( loop-free-loop (pr1 I'))
  Eq-pair-of-loops-map-torus-eq-inverted-free-loop I .I refl E = E

Eq-pair-of-loops-left-map-span-total-space-inversion-family-𝕊¹ :
  Eq-pair-of-loops-map-torus
    ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ ∘
      left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( vertex-total-space-inversion-family-𝕊¹ base-𝕊¹)
    ( base-loop-total-space-inversion-family-𝕊¹ ∙
      base-loop-total-space-inversion-family-𝕊¹)
    ( ap vertex-total-space-inversion-family-𝕊¹ loop-𝕊¹)
Eq-pair-of-loops-left-map-span-total-space-inversion-family-𝕊¹ =
  Eq-pair-of-loops-map-torus-eq-inverted-free-loop
    ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ ∘
      left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( map-inverted-free-loop
      ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
      ( inverted-free-loop-inversion-mapping-torus-𝕊¹))
    ( inverted-free-loop-cofork-inversion-𝕊¹
      ( cofork-total-space-inversion-family-𝕊¹))
    ( eq-map-inverted-free-loop-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
    ( tr
      ( λ ω →
        Eq-pair-of-loops-map-torus
          ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ ∘
            left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
          ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹
            ( point-inversion-mapping-torus-𝕊¹))
          ( ω)
          ( ap
            ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
            ( fiber-loop-inversion-mapping-torus-𝕊¹)))
      ( ap-concat
        ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
        ( base-loop-inversion-mapping-torus-𝕊¹)
        ( base-loop-inversion-mapping-torus-𝕊¹))
      ( map-Eq-pair-of-loops-map-torus
        ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
        ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
        ( Eq-pair-of-loops-left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)))

abstract
  htpy-left-map-span-total-space-inversion-family-𝕊¹ :
    map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ ∘
    left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 ~
    map-total-space-double-inversion-family-𝕊¹ ∘
    tot map-trivialization-double-inversion-family-𝕊¹
  htpy-left-map-span-total-space-inversion-family-𝕊¹ =
    ( htpy-Eq-pair-of-loops-map-torus
      ( is-1-type-total-space-inversion-family-𝕊¹)
      ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹ ∘
        left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( map-total-space-double-inversion-family-𝕊¹ ∘
        map-torus-total-space-double-inversion-family-𝕊¹)
      ( Eq-pair-of-loops-left-map-span-total-space-inversion-family-𝕊¹)
      ( Eq-pair-of-loops-map-torus-total-space-inversion-family-𝕊¹)) ∙h
    ( map-total-space-double-inversion-family-𝕊¹ ·l
      htpy-map-torus-tot-trivialization-double-inversion-family-𝕊¹)
```

### The descent data of the circle bundle

```agda
equiv-gluing-double-inversion-family-𝕊¹ :
  (u : 𝕊¹) → double-inversion-family-𝕊¹ u ≃ 𝕊¹
equiv-gluing-double-inversion-family-𝕊¹ u =
  ( mul-𝕊¹ (power-int-𝕊¹ (int-ℕ 4) u) ,
    is-equiv-mul-𝕊¹ (power-int-𝕊¹ (int-ℕ 4) u)) ∘e
  ( inv-equiv (equiv-trivialization-double-inversion-family-𝕊¹ u))

span-diagram-real-projective-plane : span-diagram lzero lzero lzero
span-diagram-real-projective-plane =
  make-span-diagram (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹)

descent-data-circle-bundle-real-projective-plane :
  descent-data-pushout span-diagram-real-projective-plane lzero lzero
pr1 descent-data-circle-bundle-real-projective-plane = inversion-family-𝕊¹
pr1 (pr2 descent-data-circle-bundle-real-projective-plane) _ = 𝕊¹
pr2 (pr2 descent-data-circle-bundle-real-projective-plane) =
  equiv-gluing-double-inversion-family-𝕊¹

circle-bundle-real-projective-plane : real-projective-plane → UU lzero
circle-bundle-real-projective-plane =
  family-cocone-descent-data-pushout
    ( up-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
    ( descent-data-circle-bundle-real-projective-plane)

equiv-descent-data-circle-bundle-real-projective-plane :
  equiv-descent-data-pushout
    ( descent-data-circle-bundle-real-projective-plane)
    ( descent-data-family-cocone-span-diagram
      ( cocone-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
      ( circle-bundle-real-projective-plane))
equiv-descent-data-circle-bundle-real-projective-plane =
  inv-equiv-family-cocone-descent-data-pushout
    ( up-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
    ( descent-data-circle-bundle-real-projective-plane)

total-space-circle-bundle-real-projective-plane : UU lzero
total-space-circle-bundle-real-projective-plane =
  Σ real-projective-plane circle-bundle-real-projective-plane
```

### The pair of loops of the map `(u , t) ↦ u⁴ · t`

```agda
unit-map-torus-𝕊¹' : ℤ → 𝕊¹ × 𝕊¹ → 𝕊¹
unit-map-torus-𝕊¹' n (u , t) = mul-𝕊¹ (power-int-𝕊¹ n u) t

module _
  (n : ℤ)
  where

  coherence-base-unit-map-torus-𝕊¹' :
    {x : 𝕊¹} (c : x ＝ base-𝕊¹) →
    right-unit-law-mul-𝕊¹ x ∙ c ＝
    (ap (λ x' → mul-𝕊¹ x' base-𝕊¹) c ∙ left-unit-law-mul-𝕊¹ base-𝕊¹) ∙ refl
  coherence-base-unit-map-torus-𝕊¹' refl =
    ap (_∙ refl) (inv coherence-unit-laws-mul-𝕊¹)

  Eq-pair-of-loops-unit-map-torus-𝕊¹' :
    Eq-pair-of-loops-map-torus
      ( unit-map-torus-𝕊¹' n)
      ( base-𝕊¹)
      ( power-int-Ω n 𝕊¹-Pointed-Type loop-𝕊¹)
      ( loop-𝕊¹)
  Eq-pair-of-loops-unit-map-torus-𝕊¹' =
    Eq-pair-of-loops-map-torus-htpy
      ( unit-map-torus-𝕊¹' n)
      ( power-int-𝕊¹ n)
      ( id)
      ( λ u → right-unit-law-mul-𝕊¹ (power-int-𝕊¹ n u))
      ( λ t →
        ( ap (λ x → mul-𝕊¹ x t) (compute-base-power-int-𝕊¹ n)) ∙
        ( left-unit-law-mul-𝕊¹ t))
      ( compute-base-power-int-𝕊¹ n)
      ( refl)
      ( compute-loop-power-int-𝕊¹ n)
      ( right-unit ∙ ap-id loop-𝕊¹)
      ( coherence-base-unit-map-torus-𝕊¹' (compute-base-power-int-𝕊¹ n))

abstract
  htpy-right-map-span-unit-map-torus-𝕊¹' :
    unit-map-torus-𝕊¹' (int-ℕ 4) ~
    right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4
  htpy-right-map-span-unit-map-torus-𝕊¹' =
    htpy-Eq-pair-of-loops-map-torus
      ( is-1-type-𝕊¹)
      ( unit-map-torus-𝕊¹' (int-ℕ 4))
      ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹' (int-ℕ 4))
      ( Eq-pair-of-loops-right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
```

### The total space of the circle bundle is a pushout of the inversion mapping torus and the circle

```agda
abstract
  up-cocone-flattening-circle-bundle-real-projective-plane :
    universal-property-pushout
      ( vertical-map-span-flattening-descent-data-pushout
        ( descent-data-circle-bundle-real-projective-plane))
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-circle-bundle-real-projective-plane))
      ( cocone-flattening-descent-data-pushout
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( cocone-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
        ( descent-data-circle-bundle-real-projective-plane)
        ( circle-bundle-real-projective-plane)
        ( equiv-descent-data-circle-bundle-real-projective-plane))
  up-cocone-flattening-circle-bundle-real-projective-plane =
    flattening-lemma-descent-data-pushout
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( cocone-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
      ( descent-data-circle-bundle-real-projective-plane)
      ( circle-bundle-real-projective-plane)
      ( equiv-descent-data-circle-bundle-real-projective-plane)
      ( up-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))

map-codomain-equiv-span-circle-bundle-real-projective-plane :
  𝕊¹ → Σ unit (λ _ → 𝕊¹)
map-codomain-equiv-span-circle-bundle-real-projective-plane = pair star

is-equiv-map-codomain-equiv-span-circle-bundle-real-projective-plane :
  is-equiv map-codomain-equiv-span-circle-bundle-real-projective-plane
is-equiv-map-codomain-equiv-span-circle-bundle-real-projective-plane =
  is-equiv-is-invertible pr2 refl-htpy refl-htpy

coherence-square-right-map-equiv-span-circle-bundle-real-projective-plane :
  coherence-square-maps
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( tot map-trivialization-double-inversion-family-𝕊¹)
    ( map-codomain-equiv-span-circle-bundle-real-projective-plane)
    ( horizontal-map-span-flattening-descent-data-pushout
      ( descent-data-circle-bundle-real-projective-plane))
coherence-square-right-map-equiv-span-circle-bundle-real-projective-plane
  ( u , t) =
  ap
    ( pair star)
    ( ( ap
        ( mul-𝕊¹ (power-int-𝕊¹ (int-ℕ 4) u))
        ( is-retraction-map-inv-equiv
          ( equiv-trivialization-double-inversion-family-𝕊¹ u)
          ( t))) ∙
      ( htpy-right-map-span-unit-map-torus-𝕊¹' (u , t)))

cocone-total-space-circle-bundle-real-projective-plane :
  cocone
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( total-space-circle-bundle-real-projective-plane)
cocone-total-space-circle-bundle-real-projective-plane =
  comp-cocone-hom-span
    ( vertical-map-span-flattening-descent-data-pushout
      ( descent-data-circle-bundle-real-projective-plane))
    ( horizontal-map-span-flattening-descent-data-pushout
      ( descent-data-circle-bundle-real-projective-plane))
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
    ( map-codomain-equiv-span-circle-bundle-real-projective-plane)
    ( tot map-trivialization-double-inversion-family-𝕊¹)
    ( cocone-flattening-descent-data-pushout
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( cocone-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
      ( descent-data-circle-bundle-real-projective-plane)
      ( circle-bundle-real-projective-plane)
      ( equiv-descent-data-circle-bundle-real-projective-plane))
    ( htpy-left-map-span-total-space-inversion-family-𝕊¹)
    ( coherence-square-right-map-equiv-span-circle-bundle-real-projective-plane)

abstract
  up-cocone-total-space-circle-bundle-real-projective-plane :
    universal-property-pushout
      ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( cocone-total-space-circle-bundle-real-projective-plane)
  up-cocone-total-space-circle-bundle-real-projective-plane =
    universal-property-pushout-extended-by-equivalences
      ( vertical-map-span-flattening-descent-data-pushout
        ( descent-data-circle-bundle-real-projective-plane))
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-circle-bundle-real-projective-plane))
      ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
      ( map-codomain-equiv-span-circle-bundle-real-projective-plane)
      ( tot map-trivialization-double-inversion-family-𝕊¹)
      ( cocone-flattening-descent-data-pushout
        ( power-int-𝕊¹ (int-ℕ 2))
        ( terminal-map 𝕊¹)
        ( cocone-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
        ( descent-data-circle-bundle-real-projective-plane)
        ( circle-bundle-real-projective-plane)
        ( equiv-descent-data-circle-bundle-real-projective-plane))
      ( up-cocone-flattening-circle-bundle-real-projective-plane)
      ( htpy-left-map-span-total-space-inversion-family-𝕊¹)
      ( coherence-square-right-map-equiv-span-circle-bundle-real-projective-plane)
      ( is-equiv-map-total-space-inversion-family-inversion-mapping-torus-𝕊¹)
      ( is-equiv-map-codomain-equiv-span-circle-bundle-real-projective-plane)
      ( is-equiv-tot-is-fiberwise-equiv
        ( is-equiv-map-trivialization-double-inversion-family-𝕊¹))
```

### The finite Seifert type `M(2,2,4)` is the total space of the circle bundle

```agda
map-third-filling-total-space-circle-bundle-real-projective-plane :
  third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4) →
  total-space-circle-bundle-real-projective-plane
map-third-filling-total-space-circle-bundle-real-projective-plane =
  map-universal-property-pushout
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( up-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( cocone-total-space-circle-bundle-real-projective-plane)

htpy-cocone-map-third-filling-total-space-circle-bundle-real-projective-plane :
  htpy-cocone
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( cocone-map
      ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( map-third-filling-total-space-circle-bundle-real-projective-plane))
    ( cocone-total-space-circle-bundle-real-projective-plane)
htpy-cocone-map-third-filling-total-space-circle-bundle-real-projective-plane =
  htpy-cocone-map-universal-property-pushout
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( up-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( cocone-total-space-circle-bundle-real-projective-plane)

abstract
  is-equiv-map-third-filling-total-space-circle-bundle-real-projective-plane :
    is-equiv map-third-filling-total-space-circle-bundle-real-projective-plane
  is-equiv-map-third-filling-total-space-circle-bundle-real-projective-plane =
    is-equiv-up-pushout-up-pushout
      ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( cocone-total-space-circle-bundle-real-projective-plane)
      ( map-third-filling-total-space-circle-bundle-real-projective-plane)
      ( htpy-cocone-map-third-filling-total-space-circle-bundle-real-projective-plane)
      ( up-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( up-cocone-total-space-circle-bundle-real-projective-plane)

equiv-total-space-circle-bundle-real-projective-plane :
  finite-Seifert-type-2-2-4 ≃ total-space-circle-bundle-real-projective-plane
equiv-total-space-circle-bundle-real-projective-plane =
  ( map-third-filling-total-space-circle-bundle-real-projective-plane ,
    is-equiv-map-third-filling-total-space-circle-bundle-real-projective-plane) ∘e
  ( compute-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))

map-circle-bundle-real-projective-plane :
  finite-Seifert-type-2-2-4 → real-projective-plane
map-circle-bundle-real-projective-plane =
  pr1 ∘ map-equiv equiv-total-space-circle-bundle-real-projective-plane
```

## Properties

### The circle bundle map is constant on the third filling circle

```agda
htpy-third-filling-circle-map-circle-bundle-real-projective-plane :
  (t : 𝕊¹) →
  map-circle-bundle-real-projective-plane
    ( inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4) (inr t)) ＝
  point-real-projective-plane
htpy-third-filling-circle-map-circle-bundle-real-projective-plane t =
  ( ap
    ( pr1 ∘ map-third-filling-total-space-circle-bundle-real-projective-plane)
    ( compute-inr-map-compute-third-filling-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2)
      ( int-ℕ 4)
      ( inr t))) ∙
  ( ap
    ( pr1)
    ( vertical-htpy-cocone-map-universal-property-pushout
      ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( up-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( cocone-total-space-circle-bundle-real-projective-plane)
      ( t)))
```

### The fibers of the circle bundle are circles

```agda
abstract
  mere-equiv-𝕊¹-inversion-family-𝕊¹ :
    (u : 𝕊¹) → mere-equiv 𝕊¹ (inversion-family-𝕊¹ u)
  mere-equiv-𝕊¹-inversion-family-𝕊¹ =
    function-apply-dependent-universal-property-𝕊¹
      ( λ u → mere-equiv 𝕊¹ (inversion-family-𝕊¹ u))
      ( unit-trunc-Prop equiv-chart-inversion-family-𝕊¹)
      ( eq-is-prop is-prop-type-trunc-Prop)

  mere-equiv-𝕊¹-circle-bundle-real-projective-plane :
    (x : real-projective-plane) →
    mere-equiv 𝕊¹ (circle-bundle-real-projective-plane x)
  mere-equiv-𝕊¹-circle-bundle-real-projective-plane =
    dependent-cogap
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( ( λ u →
          map-trunc-Prop
            ( λ h →
              ( inv-equiv
                ( compute-left-family-cocone-descent-data-pushout
                  ( up-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
                  ( descent-data-circle-bundle-real-projective-plane)
                  ( u))) ∘e
              ( h))
            ( mere-equiv-𝕊¹-inversion-family-𝕊¹ u)) ,
        ( λ b →
          unit-trunc-Prop
            ( inv-equiv
              ( compute-right-family-cocone-descent-data-pushout
                ( up-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
                ( descent-data-circle-bundle-real-projective-plane)
                ( b)))) ,
        ( λ s → eq-is-prop is-prop-type-trunc-Prop))

equiv-fiber-map-circle-bundle-real-projective-plane :
  (x : real-projective-plane) →
  fiber map-circle-bundle-real-projective-plane x ≃
  circle-bundle-real-projective-plane x
equiv-fiber-map-circle-bundle-real-projective-plane x =
  ( equiv-fiber-pr1 circle-bundle-real-projective-plane x) ∘e
  ( right-unit-law-Σ-is-contr
    ( λ t →
      is-contr-map-is-equiv
        ( is-equiv-map-equiv
          ( equiv-total-space-circle-bundle-real-projective-plane))
        ( pr1 t))) ∘e
  ( compute-fiber-comp
    ( pr1)
    ( map-equiv equiv-total-space-circle-bundle-real-projective-plane)
    ( x))
```

### The circle bundle map is 1-truncated

```agda
abstract
  is-1-type-circle-bundle-real-projective-plane :
    (x : real-projective-plane) →
    is-1-type (circle-bundle-real-projective-plane x)
  is-1-type-circle-bundle-real-projective-plane x =
    apply-universal-property-trunc-Prop
      ( mere-equiv-𝕊¹-circle-bundle-real-projective-plane x)
      ( is-1-type-Prop (circle-bundle-real-projective-plane x))
      ( λ h → is-1-type-equiv' 𝕊¹ h is-1-type-𝕊¹)

  is-1-truncated-map-map-circle-bundle-real-projective-plane :
    is-trunc-map one-𝕋 map-circle-bundle-real-projective-plane
  is-1-truncated-map-map-circle-bundle-real-projective-plane =
    is-trunc-map-comp one-𝕋
      ( pr1)
      ( map-equiv equiv-total-space-circle-bundle-real-projective-plane)
      ( is-trunc-map-pr1 one-𝕋 is-1-type-circle-bundle-real-projective-plane)
      ( is-trunc-map-equiv one-𝕋
        ( equiv-total-space-circle-bundle-real-projective-plane))
```

## References

{{#bibliography}}
