# Base change of type families along maps out of the circle

```agda
module synthetic-homotopy-theory.base-change-families-maps-out-of-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identifications-total-spaces-families-of-sets
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
```

</details>

## Idea

Let `Q` be a type family over `X` and let `∂ : 𝕊¹ → X` be a map out of the
[circle](synthetic-homotopy-theory.circle.md) with
[free loop](synthetic-homotopy-theory.free-loops-of-maps-out-of-circle.md)
`(x₀ , ω)`, witnessed by `c : ∂ base ＝ x₀`. Suppose that `Q x₀` has a chart
`e : F ≃ Q x₀` under which transport along `ω` is a map `π : F → F`. Then

- the family `Q ∘ ∂` over the circle has the chart `tr Q c⁻¹ ∘ e` at the base
  point, under which transport along the loop of the circle is `π`, and
- the points `(base , tr Q c⁻¹ (e i))` of `Σ 𝕊¹ (Q ∘ ∂)` are sent to the
  points `(x₀ , e i)` of `Σ X Q` by the map `(u , y) ↦ (∂ u , y)`, up to an
  identification over `c`.

If `Q` is a family of [sets](foundation-core.sets.md), then identifications in
`Σ X Q` are
[determined by their projections](foundation.identifications-total-spaces-families-of-sets.md)
to `X`. Hence the free loop of a composite `𝕊¹ → Σ 𝕊¹ (Q ∘ ∂) → Σ X Q` can be
computed in `X`.

## Definitions

### A lemma on transport along a commuting square of identifications

```agda
module _
  {l1 l2 : Level} {A : UU l1} (P : A → UU l2)
  where

  coherence-tr-inv-coherence-square :
    {x x' y y' : A} (e : y ＝ x) (e' : y' ＝ x') (l' : y ＝ y') (ω : x ＝ x') →
    l' ∙ e' ＝ e ∙ ω →
    (b : P x) → tr P l' (tr P (inv e) b) ＝ tr P (inv e') (tr P ω b)
  coherence-tr-inv-coherence-square refl refl l' ω s b =
    ap (λ q → tr P q b) (inv right-unit ∙ s)
```

### The chart of the base change

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} (Q : X → UU l2)
  (∂ : 𝕊¹ → X) {x₀ : X} {ω : x₀ ＝ x₀}
  (E : has-free-loop-map-𝕊¹ ∂ (x₀ , ω))
  {F : UU l3} (e : F ≃ Q x₀) (π : F → F)
  (K : coherence-square-maps π (map-equiv e) (map-equiv e) (tr Q ω))
  where

  equiv-chart-base-change-family-map-𝕊¹ : F ≃ Q (∂ base-𝕊¹)
  equiv-chart-base-change-family-map-𝕊¹ = equiv-tr Q (inv (pr1 E)) ∘e e

  coherence-square-chart-base-change-family-map-𝕊¹ :
    coherence-square-maps
      ( π)
      ( map-equiv equiv-chart-base-change-family-map-𝕊¹)
      ( map-equiv equiv-chart-base-change-family-map-𝕊¹)
      ( tr (Q ∘ ∂) loop-𝕊¹)
  coherence-square-chart-base-change-family-map-𝕊¹ i =
    ( inv (substitution-law-tr Q ∂ loop-𝕊¹)) ∙
    ( coherence-tr-inv-coherence-square Q
      ( pr1 E)
      ( pr1 E)
      ( ap ∂ loop-𝕊¹)
      ( ω)
      ( pr2 E)
      ( map-equiv e i)) ∙
    ( ap (tr Q (inv (pr1 E))) (K i))

  eq-vertex-base-change-family-map-𝕊¹ :
    (i : F) →
    map-Σ-map-base ∂ Q
      ( base-𝕊¹ , map-equiv equiv-chart-base-change-family-map-𝕊¹ i) ＝
    ( x₀ , map-equiv e i)
  eq-vertex-base-change-family-map-𝕊¹ i =
    eq-pair-Σ (pr1 E) (is-section-inv-tr Q (pr1 E) (map-equiv e i))

  compute-ap-pr1-eq-vertex-base-change-family-map-𝕊¹ :
    (i : F) → ap pr1 (eq-vertex-base-change-family-map-𝕊¹ i) ＝ pr1 E
  compute-ap-pr1-eq-vertex-base-change-family-map-𝕊¹ i =
    ap-pr1-eq-pair-Σ (pr1 E) (is-section-inv-tr Q (pr1 E) (map-equiv e i))
```

## Properties

### The projection of the action on identifications of a map of total spaces

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} (Q : X → UU l3) (f : A → X)
  where

  compute-ap-pr1-ap-map-Σ-map-base :
    {s t : Σ A (Q ∘ f)} (p : s ＝ t) →
    ap pr1 (ap (map-Σ-map-base f Q) p) ＝ ap f (ap pr1 p)
  compute-ap-pr1-ap-map-Σ-map-base refl = refl
```

### The action of a map of total spaces on lifts of identifications

Consider a map `∂ : S → X`, an identification `p : a ＝ b` in `S` and a
commuting square `ap ∂ p ∙ c' ＝ c ∙ ω`. The map `(u , y) ↦ (∂ u , y)` sends
the lift of `p` to the lift of `ω`, up to the identifications over `c` and
`c'`.

```agda
module _
  {l1 l2 l3 : Level} {S : UU l1} {X : UU l2} (Q : X → UU l3) (∂ : S → X)
  where

  coherence-square-ap-map-Σ-map-base-eq-pair-Σ :
    {a b : S} (p : a ＝ b) {x x' : X} (c : ∂ a ＝ x) (c' : ∂ b ＝ x')
    (ω : x ＝ x') (s : ap ∂ p ∙ c' ＝ c ∙ ω)
    (y : Q x) {z : Q x'} (k : tr Q ω y ＝ z) →
    ( ap
      ( map-Σ-map-base ∂ Q)
      ( ( eq-pair-Σ p refl) ∙
        ( ap
          ( pair b)
          ( ( inv (substitution-law-tr Q ∂ p)) ∙
            ( coherence-tr-inv-coherence-square Q c c' (ap ∂ p) ω s y) ∙
            ( ap (tr Q (inv c')) k))))) ∙
    ( eq-pair-Σ c' (is-section-inv-tr Q c' z)) ＝
    ( eq-pair-Σ c (is-section-inv-tr Q c y)) ∙
    ( eq-pair-Σ ω refl ∙ ap (pair x') k)
  coherence-square-ap-map-Σ-map-base-eq-pair-Σ refl refl refl ._ refl y refl =
    refl
```

### Lifts of concatenations of identifications

```agda
module _
  {l1 l2 : Level} {A : UU l1} (D : A → UU l2)
  where

  compute-eq-pair-Σ-concat :
    {a b c : A} (p : a ＝ b) (q : b ＝ c) (y : D a)
    {y₁ : D b} (h₁ : tr D p y ＝ y₁) {y₂ : D c} (h₂ : tr D q y₁ ＝ y₂) →
    ( eq-pair-Σ (p ∙ q) refl) ∙
    ( ap (pair c) (tr-concat p q y ∙ ap (tr D q) h₁ ∙ h₂)) ＝
    ( eq-pair-Σ p refl ∙ ap (pair b) h₁) ∙
    ( eq-pair-Σ q refl ∙ ap (pair c) h₂)
  compute-eq-pair-Σ-concat refl refl y refl refl = refl
```

### Free loops of composites into the total space of a family of sets

```agda
module _
  {l1 l2 : Level} {X : UU l1} (Q : X → UU l2) (H : (x : X) → is-set (Q x))
  (∂ : 𝕊¹ → X) (χ : 𝕊¹ → Σ 𝕊¹ (Q ∘ ∂))
  {s : Σ 𝕊¹ (Q ∘ ∂)} {L : s ＝ s} (Eχ : has-free-loop-map-𝕊¹ χ (s , L))
  {v : Σ X Q} (κ : map-Σ-map-base ∂ Q s ＝ v) (E : v ＝ v)
  (α : ap ∂ (ap pr1 L) ∙ ap pr1 κ ＝ ap pr1 κ ∙ ap pr1 E)
  where

  coherence-square-has-free-loop-comp-map-Σ-map-base-map-𝕊¹ :
    ap (map-Σ-map-base ∂ Q) L ∙ κ ＝ κ ∙ E
  coherence-square-has-free-loop-comp-map-Σ-map-base-map-𝕊¹ =
    eq-eq-ap-pr1-family-of-sets H
      ( ap (map-Σ-map-base ∂ Q) L ∙ κ)
      ( κ ∙ E)
      ( ( ap-concat pr1 (ap (map-Σ-map-base ∂ Q) L) κ) ∙
        ( ap (_∙ ap pr1 κ) (compute-ap-pr1-ap-map-Σ-map-base Q ∂ L)) ∙
        ( α) ∙
        ( inv (ap-concat pr1 κ E)))

  has-free-loop-comp-map-Σ-map-base-map-𝕊¹ :
    has-free-loop-map-𝕊¹ (map-Σ-map-base ∂ Q ∘ χ) (v , E)
  has-free-loop-comp-map-Σ-map-base-map-𝕊¹ =
    has-free-loop-concat-map-𝕊¹
      ( map-Σ-map-base ∂ Q ∘ χ)
      ( has-free-loop-comp-map-𝕊¹ (map-Σ-map-base ∂ Q) χ Eχ)
      ( κ)
      ( coherence-square-has-free-loop-comp-map-Σ-map-base-map-𝕊¹)
```
