# Boundary circles of three-sheeted covers of bouquets of two circles

```agda
module synthetic-homotopy-theory.boundary-circles-three-sheeted-covers-bouquets-of-two-circles where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-maps
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.base-change-families-maps-out-of-circle
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.three-sheeted-covers-bouquets-of-two-circles
open import synthetic-homotopy-theory.three-sheeted-covers-circle
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles

open import univalent-combinatorics.permutations-standard-3-element-type
open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

Let `Q` be a
[three-sheeted cover](synthetic-homotopy-theory.three-sheeted-covers-bouquets-of-two-circles.md)
of a type `X` with a universal bouquet structure `(x₀ , a , b)` of two loops,
with vertices `v₀ , v₁ , v₂` and edges `aᵢ`, `bᵢ` in its total space, and
suppose that `Q` is a family of [sets](foundation-core.sets.md). Consider a map
`∂ : 𝕊¹ → X` out of the [circle](synthetic-homotopy-theory.circle.md). The
total space of `Q ∘ ∂` is a
[sum of circles](synthetic-homotopy-theory.three-sheeted-covers-circle.md),
which map to `Σ X Q`. We compute the
[free loops](synthetic-homotopy-theory.free-loops-of-maps-out-of-circle.md) of
these maps in three cases.

- If `∂` has the free loop `(x₀ , a)`, there are two circles, with free loops
  `(v₀ , a₀ ∙ a₁)` and `(v₂ , a₂)`.
- If `∂` has the free loop `(x₀ , b)`, there is one circle, with free loop
  `(v₀ , (b₀ ∙ b₂) ∙ b₁)`.
- If `∂` has the free loop `(x₀ , (a ∙ b)⁻¹)`, there are two circles, with free
  loops `(v₀ , (a₀ ∙ b₁)⁻¹)` and `(v₁ , (a₂ ∙ b₂)⁻¹ ∙ (a₁ ∙ b₀)⁻¹)`.

In terms of the four loops `ξ₁ , ξ₂ , ξ₃ , ξ₄` at `v₀` that generate `Σ X Q`,
these five maps have the free loops

```text
  ξ₁    ξ₃    ξ₄ ∙ ξ₂    ξ₂⁻¹    ξ₄⁻¹ ∙ (ξ₃⁻¹ ∙ ξ₁⁻¹)
```

at `v₀`.

## Lemmas on identifications

```agda
module _
  {l : Level} {Z : UU l}
  where

  coherence-square-conjugate-loop-Id :
    {u w : Z} (y : u ＝ w) (p : w ＝ w) →
    p ∙ inv y ＝ inv y ∙ ((y ∙ p) ∙ inv y)
  coherence-square-conjugate-loop-Id refl p = refl

  compute-concat-inv-concat-Id :
    {x y z w : Z} (p : x ＝ y) (q : z ＝ y) (r : y ＝ w) →
    p ∙ r ＝ (p ∙ inv q) ∙ (q ∙ r)
  compute-concat-inv-concat-Id p refl r = ap (_∙ r) (inv right-unit)

  coherence-square-inv-word-loops-Id :
    {x y z w : Z} (a₂ : x ＝ y) (b₂ : y ＝ z) (a₁ : w ＝ x) →
    (inv (a₂ ∙ b₂) ∙ inv (a₁ ∙ refl)) ∙ refl ＝
    inv (b₂ ∙ refl) ∙ (inv (a₂ ∙ refl) ∙ inv a₁)
  coherence-square-inv-word-loops-Id refl refl refl = refl

  coherence-square-inv-word-Id :
    {x₀ x₁ x₂ : Z} (a₀ : x₀ ＝ x₁) (b₀ : x₀ ＝ x₂)
    (a₁ : x₁ ＝ x₀) (a₂ : x₂ ＝ x₂) (b₂ : x₂ ＝ x₁) →
    (inv (a₂ ∙ b₂) ∙ inv (a₁ ∙ b₀)) ∙ inv a₀ ＝
    inv a₀ ∙
    ( inv ((b₀ ∙ b₂) ∙ inv a₀) ∙
      ( inv ((b₀ ∙ a₂) ∙ inv b₀) ∙ inv (a₀ ∙ a₁)))
  coherence-square-inv-word-Id refl refl a₁ a₂ b₂ =
    coherence-square-inv-word-loops-Id a₂ b₂ a₁

module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (f : X → Y)
  where

  coherence-square-ap-concat-loop :
    {x : X} {y₀ : Y} (p q : x ＝ x) (c : f x ＝ y₀) (ω ω' : y₀ ＝ y₀) →
    ap f p ∙ c ＝ c ∙ ω → ap f q ∙ c ＝ c ∙ ω' →
    ap f (p ∙ q) ∙ c ＝ c ∙ (ω ∙ ω')
  coherence-square-ap-concat-loop p q c ω ω' s t =
    ( ap (_∙ c) (ap-concat f p q)) ∙
    ( horizontal-concat-coherence-square-Id (ap f p) (ap f q) c c c ω ω' s t)

module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (f : X → Y)
  where

  coherence-square-eq-projections :
    {x : X} {y₀ : Y} {λ₀ λ₁ : x ＝ x} {c c' : f x ＝ y₀} {ω ω' : y₀ ＝ y₀} →
    λ₁ ＝ λ₀ → c' ＝ c → ω' ＝ ω → ap f λ₀ ∙ c ＝ c ∙ ω →
    ap f λ₁ ∙ c' ＝ c' ∙ ω'
  coherence-square-eq-projections refl refl refl s = s
```

## Definitions

### The action of the inverse of the composite loop on the sheets

```agda
module _
  {l1 l2 : Level} {X : UU l1} (s : bouquet-structure (unit + unit) X)
  (Q : X → UU l2) (e : Fin 3 ≃ Q (base-bouquet-structure s))
  (Ha :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inl star))))
  (Hb :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inr star))))
  (let la = loop-bouquet-structure s (inl star))
  (let lb = loop-bouquet-structure s (inr star))
  where

  coherence-square-concat-loop-three-sheeted-cover-bouquet-of-two-circles :
    coherence-square-maps
      ( transposition-one-two-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (la ∙ lb))
  coherence-square-concat-loop-three-sheeted-cover-bouquet-of-two-circles i =
    ( tr-concat la lb (map-equiv e i)) ∙
    ( ap (tr Q lb) (Ha i)) ∙
    ( Hb (transposition-zero-one-Fin-3 i)) ∙
    ( ap
      ( map-equiv e)
      ( compute-comp-cycle-zero-two-one-transposition-zero-one-Fin-3 i))

  coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles :
    coherence-square-maps
      ( transposition-one-two-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (inv (la ∙ lb)))
  coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles i =
    ( ap
      ( tr Q (inv (la ∙ lb)) ∘ map-equiv e)
      ( inv (is-involution-transposition-one-two-Fin-3 i))) ∙
    ( ap
      ( tr Q (inv (la ∙ lb)))
      ( inv
        ( coherence-square-concat-loop-three-sheeted-cover-bouquet-of-two-circles
          ( transposition-one-two-Fin-3 i)))) ∙
    ( is-retraction-inv-tr Q
      ( la ∙ lb)
      ( map-equiv e (transposition-one-two-Fin-3 i)))
```

### The edges over the inverse of the composite loop

```agda
module _
  {l1 l2 : Level} {X : UU l1} (s : bouquet-structure (unit + unit) X)
  (Q : X → UU l2) (e : Fin 3 ≃ Q (base-bouquet-structure s))
  (Ha :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inl star))))
  (Hb :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inr star))))
  (let la = loop-bouquet-structure s (inl star))
  (let lb = loop-bouquet-structure s (inr star))
  (let
    v = vertex-total-space-three-sheeted-cover-bouquet-of-two-circles s Q e Ha Hb)
  (let
    a =
      first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  (let
    b =
      second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  where

  compute-ap-pr1-inv-concat-edges-three-sheeted-cover-bouquet-of-two-circles :
    (i : Fin 3) →
    ap pr1 (inv (a i ∙ b (transposition-zero-one-Fin-3 i))) ＝ inv (la ∙ lb)
  compute-ap-pr1-inv-concat-edges-three-sheeted-cover-bouquet-of-two-circles
    i =
    ( ap-inv pr1 (a i ∙ b (transposition-zero-one-Fin-3 i))) ∙
    ( ap
      ( inv)
      ( ( ap-concat pr1 (a i) (b (transposition-zero-one-Fin-3 i))) ∙
        ( ap-binary
          ( _∙_)
          ( compute-ap-pr1-first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
            s Q e Ha Hb i)
          ( compute-ap-pr1-second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
            s Q e Ha Hb (transposition-zero-one-Fin-3 i)))))
```

## Properties

### Boundary circles over the first loop

```agda
module _
  {l1 l2 : Level} {X : UU l1} (s : bouquet-structure (unit + unit) X)
  (Q : X → UU l2) (H : (x : X) → is-set (Q x))
  (e : Fin 3 ≃ Q (base-bouquet-structure s))
  (Ha :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inl star))))
  (Hb :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inr star))))
  (∂ : 𝕊¹ → X)
  (E :
    has-free-loop-map-𝕊¹ ∂
      ( base-bouquet-structure s , loop-bouquet-structure s (inl star)))
  (let la = loop-bouquet-structure s (inl star))
  (let
    v = vertex-total-space-three-sheeted-cover-bouquet-of-two-circles s Q e Ha Hb)
  (let
    a =
      first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  (let
    b =
      second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  (let
    ξ =
      loop-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
          s Q e Ha Hb))
  where

  equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles :
    Fin 3 ≃ Q (∂ base-𝕊¹)
  equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles =
    equiv-chart-base-change-family-map-𝕊¹ Q ∂ E e
      ( transposition-zero-one-Fin-3)
      ( Ha)

  coherence-square-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv
        ( equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( map-equiv
        ( equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( tr (Q ∘ ∂) loop-𝕊¹)
  coherence-square-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles =
    coherence-square-chart-base-change-family-map-𝕊¹ Q ∂ E e
      ( transposition-zero-one-Fin-3)
      ( Ha)

  double-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles :
    𝕊¹ → Σ 𝕊¹ (Q ∘ ∂)
  double-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles =
    double-map-total-space-transposition-cover-𝕊¹
      ( Q ∘ ∂)
      ( equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles)

  single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles :
    𝕊¹ → Σ 𝕊¹ (Q ∘ ∂)
  single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles =
    single-map-total-space-transposition-cover-𝕊¹
      ( Q ∘ ∂)
      ( equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles)

  has-free-loop-double-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( double-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (zero-Fin 2) , ξ (inl (inl star)))
  has-free-loop-double-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles =
    has-free-loop-comp-map-Σ-map-base-map-𝕊¹ Q H ∂
      ( double-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
        ( transposition-zero-one-Fin-3)
        ( Ha)
        ( zero-Fin 2))
      ( a (zero-Fin 2) ∙ a (one-Fin 2))
      ( coherence-square-eq-projections ∂
        ( compute-ap-pr1-double-loop-total-space-transposition-cover-𝕊¹
          ( Q ∘ ∂)
          ( equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles)
          ( coherence-square-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles))
        ( compute-ap-pr1-eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
          ( transposition-zero-one-Fin-3)
          ( Ha)
          ( zero-Fin 2))
        ( ( ap-concat pr1 (a (zero-Fin 2)) (a (one-Fin 2))) ∙
          ( ap-binary
            ( _∙_)
            ( compute-ap-pr1-first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
              s Q e Ha Hb (zero-Fin 2))
            ( compute-ap-pr1-first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
              s Q e Ha Hb (one-Fin 2))))
        ( coherence-square-ap-concat-loop ∂ loop-𝕊¹ loop-𝕊¹ (pr1 E) la la
          ( pr2 E)
          ( pr2 E)))

  has-free-loop-single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles' :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (neg-one-Fin 2) , a (neg-one-Fin 2))
  has-free-loop-single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles' =
    has-free-loop-comp-map-Σ-map-base-map-𝕊¹ Q H ∂
      ( single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
        ( transposition-zero-one-Fin-3)
        ( Ha)
        ( neg-one-Fin 2))
      ( a (neg-one-Fin 2))
      ( coherence-square-eq-projections ∂
        ( compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹
          ( Q ∘ ∂)
          ( equiv-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles)
          ( coherence-square-chart-first-boundary-three-sheeted-cover-bouquet-of-two-circles)
          ( neg-one-Fin 2))
        ( compute-ap-pr1-eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
          ( transposition-zero-one-Fin-3)
          ( Ha)
          ( neg-one-Fin 2))
        ( compute-ap-pr1-first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
          s Q e Ha Hb (neg-one-Fin 2))
        ( pr2 E))

  has-free-loop-single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (zero-Fin 2) , ξ (inr (inl star)))
  has-free-loop-single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles =
    has-free-loop-concat-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( has-free-loop-single-map-first-boundary-three-sheeted-cover-bouquet-of-two-circles')
      ( inv (b (zero-Fin 2)))
      ( coherence-square-conjugate-loop-Id
        ( b (zero-Fin 2))
        ( a (neg-one-Fin 2)))
```

### Boundary circles over the second loop

```agda
module _
  {l1 l2 : Level} {X : UU l1} (s : bouquet-structure (unit + unit) X)
  (Q : X → UU l2) (H : (x : X) → is-set (Q x))
  (e : Fin 3 ≃ Q (base-bouquet-structure s))
  (Ha :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inl star))))
  (Hb :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inr star))))
  (∂ : 𝕊¹ → X)
  (E :
    has-free-loop-map-𝕊¹ ∂
      ( base-bouquet-structure s , loop-bouquet-structure s (inr star)))
  (let lb = loop-bouquet-structure s (inr star))
  (let
    v = vertex-total-space-three-sheeted-cover-bouquet-of-two-circles s Q e Ha Hb)
  (let
    a =
      first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  (let
    b =
      second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  (let
    ξ =
      loop-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
          s Q e Ha Hb))
  where

  equiv-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles :
    Fin 3 ≃ Q (∂ base-𝕊¹)
  equiv-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles =
    equiv-chart-base-change-family-map-𝕊¹ Q ∂ E e
      ( cycle-zero-two-one-Fin-3)
      ( Hb)

  coherence-square-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv
        ( equiv-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( map-equiv
        ( equiv-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( tr (Q ∘ ∂) loop-𝕊¹)
  coherence-square-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles =
    coherence-square-chart-base-change-family-map-𝕊¹ Q ∂ E e
      ( cycle-zero-two-one-Fin-3)
      ( Hb)

  map-second-boundary-three-sheeted-cover-bouquet-of-two-circles :
    𝕊¹ → Σ 𝕊¹ (Q ∘ ∂)
  map-second-boundary-three-sheeted-cover-bouquet-of-two-circles =
    map-compute-total-space-cycle-cover-𝕊¹
      ( Q ∘ ∂)
      ( equiv-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles)

  has-free-loop-map-second-boundary-three-sheeted-cover-bouquet-of-two-circles' :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( map-second-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (zero-Fin 2) ,
        (b (zero-Fin 2) ∙ b (neg-one-Fin 2)) ∙ b (one-Fin 2))
  has-free-loop-map-second-boundary-three-sheeted-cover-bouquet-of-two-circles' =
    has-free-loop-comp-map-Σ-map-base-map-𝕊¹ Q H ∂
      ( map-second-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
        ( cycle-zero-two-one-Fin-3)
        ( Hb)
        ( zero-Fin 2))
      ( (b (zero-Fin 2) ∙ b (neg-one-Fin 2)) ∙ b (one-Fin 2))
      ( coherence-square-eq-projections ∂
        ( compute-ap-pr1-loop-total-space-cycle-cover-𝕊¹
          ( Q ∘ ∂)
          ( equiv-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles)
          ( coherence-square-chart-second-boundary-three-sheeted-cover-bouquet-of-two-circles))
        ( compute-ap-pr1-eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
          ( cycle-zero-two-one-Fin-3)
          ( Hb)
          ( zero-Fin 2))
        ( ( ap-concat pr1
            ( b (zero-Fin 2) ∙ b (neg-one-Fin 2))
            ( b (one-Fin 2))) ∙
          ( ap-binary
            ( _∙_)
            ( ( ap-concat pr1 (b (zero-Fin 2)) (b (neg-one-Fin 2))) ∙
              ( ap-binary
                ( _∙_)
                ( compute-ap-pr1-second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
                  s Q e Ha Hb (zero-Fin 2))
                ( compute-ap-pr1-second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
                  s Q e Ha Hb (neg-one-Fin 2))))
            ( compute-ap-pr1-second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
              s Q e Ha Hb (one-Fin 2))))
        ( coherence-square-ap-concat-loop ∂
          ( loop-𝕊¹ ∙ loop-𝕊¹)
          ( loop-𝕊¹)
          ( pr1 E)
          ( lb ∙ lb)
          ( lb)
          ( coherence-square-ap-concat-loop ∂ loop-𝕊¹ loop-𝕊¹ (pr1 E) lb lb
            ( pr2 E)
            ( pr2 E))
          ( pr2 E)))

  has-free-loop-map-second-boundary-three-sheeted-cover-bouquet-of-two-circles :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( map-second-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (zero-Fin 2) , ξ (inr (inr star)) ∙ ξ (inl (inr star)))
  has-free-loop-map-second-boundary-three-sheeted-cover-bouquet-of-two-circles =
    has-free-loop-eq-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( map-second-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( compute-concat-inv-concat-Id
        ( b (zero-Fin 2) ∙ b (neg-one-Fin 2))
        ( a (zero-Fin 2))
        ( b (one-Fin 2)))
      ( has-free-loop-map-second-boundary-three-sheeted-cover-bouquet-of-two-circles')
```

### Boundary circles over the inverse of the composite loop

```agda
module _
  {l1 l2 : Level} {X : UU l1} (s : bouquet-structure (unit + unit) X)
  (Q : X → UU l2) (H : (x : X) → is-set (Q x))
  (e : Fin 3 ≃ Q (base-bouquet-structure s))
  (Ha :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inl star))))
  (Hb :
    coherence-square-maps
      ( cycle-zero-two-one-Fin-3)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s (inr star))))
  (∂ : 𝕊¹ → X)
  (E :
    has-free-loop-map-𝕊¹ ∂
      ( base-bouquet-structure s ,
        inv
          ( loop-bouquet-structure s (inl star) ∙
            loop-bouquet-structure s (inr star))))
  (let la = loop-bouquet-structure s (inl star))
  (let lb = loop-bouquet-structure s (inr star))
  (let
    v = vertex-total-space-three-sheeted-cover-bouquet-of-two-circles s Q e Ha Hb)
  (let
    a =
      first-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  (let
    b =
      second-edge-total-space-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
  (let
    ξ =
      loop-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-bouquet-of-two-circles
          s Q e Ha Hb))
  where

  equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles' :
    Fin 3 ≃ Q (∂ base-𝕊¹)
  equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles' =
    equiv-chart-base-change-family-map-𝕊¹ Q ∂ E e
      ( transposition-one-two-Fin-3)
      ( coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)

  equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles :
    Fin 3 ≃ Q (∂ base-𝕊¹)
  equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles =
    equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles' ∘e
    equiv-cycle-zero-one-two-Fin-3

  coherence-square-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles :
    coherence-square-maps
      ( transposition-zero-one-Fin-3)
      ( map-equiv
        ( equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( map-equiv
        ( equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( tr (Q ∘ ∂) loop-𝕊¹)
  coherence-square-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles
    i =
    ( coherence-square-chart-base-change-family-map-𝕊¹ Q ∂ E e
      ( transposition-one-two-Fin-3)
      ( coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles
        s Q e Ha Hb)
      ( cycle-zero-one-two-Fin-3 i)) ∙
    ( ap
      ( map-equiv
        ( equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles'))
      ( coherence-square-cycle-zero-one-two-transposition-Fin-3 i))

  double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles :
    𝕊¹ → Σ 𝕊¹ (Q ∘ ∂)
  double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles =
    double-map-total-space-transposition-cover-𝕊¹
      ( Q ∘ ∂)
      ( equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles)

  single-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles :
    𝕊¹ → Σ 𝕊¹ (Q ∘ ∂)
  single-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles =
    single-map-total-space-transposition-cover-𝕊¹
      ( Q ∘ ∂)
      ( equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( coherence-square-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles)

  has-free-loop-single-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( single-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (zero-Fin 2) , inv (ξ (inl (inr star))))
  has-free-loop-single-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles =
    has-free-loop-comp-map-Σ-map-base-map-𝕊¹ Q H ∂
      ( single-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
        ( transposition-one-two-Fin-3)
        ( coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles
          s Q e Ha Hb)
        ( zero-Fin 2))
      ( inv (a (zero-Fin 2) ∙ b (one-Fin 2)))
      ( coherence-square-eq-projections ∂
        ( compute-ap-pr1-edge-total-space-transposition-cover-𝕊¹
          ( Q ∘ ∂)
          ( equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles)
          ( coherence-square-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles)
          ( neg-one-Fin 2))
        ( compute-ap-pr1-eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
          ( transposition-one-two-Fin-3)
          ( coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles
            s Q e Ha Hb)
          ( zero-Fin 2))
        ( compute-ap-pr1-inv-concat-edges-three-sheeted-cover-bouquet-of-two-circles
          s Q e Ha Hb (zero-Fin 2))
        ( pr2 E))

  has-free-loop-double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles' :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (one-Fin 2) ,
        inv (a (neg-one-Fin 2) ∙ b (neg-one-Fin 2)) ∙
        inv (a (one-Fin 2) ∙ b (zero-Fin 2)))
  has-free-loop-double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles' =
    has-free-loop-comp-map-Σ-map-base-map-𝕊¹ Q H ∂
      ( double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles)
      ( has-free-loop-map-apply-universal-property-𝕊¹ _ _)
      ( eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
        ( transposition-one-two-Fin-3)
        ( coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles
          s Q e Ha Hb)
        ( one-Fin 2))
      ( inv (a (neg-one-Fin 2) ∙ b (neg-one-Fin 2)) ∙
        inv (a (one-Fin 2) ∙ b (zero-Fin 2)))
      ( coherence-square-eq-projections ∂
        ( compute-ap-pr1-double-loop-total-space-transposition-cover-𝕊¹
          ( Q ∘ ∂)
          ( equiv-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles)
          ( coherence-square-chart-third-boundary-three-sheeted-cover-bouquet-of-two-circles))
        ( compute-ap-pr1-eq-vertex-base-change-family-map-𝕊¹ Q ∂ E e
          ( transposition-one-two-Fin-3)
          ( coherence-square-third-loop-three-sheeted-cover-bouquet-of-two-circles
            s Q e Ha Hb)
          ( one-Fin 2))
        ( ( ap-concat pr1
            ( inv (a (neg-one-Fin 2) ∙ b (neg-one-Fin 2)))
            ( inv (a (one-Fin 2) ∙ b (zero-Fin 2)))) ∙
          ( ap-binary
            ( _∙_)
            ( compute-ap-pr1-inv-concat-edges-three-sheeted-cover-bouquet-of-two-circles
              s Q e Ha Hb (neg-one-Fin 2))
            ( compute-ap-pr1-inv-concat-edges-three-sheeted-cover-bouquet-of-two-circles
              s Q e Ha Hb (one-Fin 2))))
        ( coherence-square-ap-concat-loop ∂ loop-𝕊¹ loop-𝕊¹
          ( pr1 E)
          ( inv (la ∙ lb))
          ( inv (la ∙ lb))
          ( pr2 E)
          ( pr2 E)))

  has-free-loop-double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles :
    has-free-loop-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( v (zero-Fin 2) ,
        inv (ξ (inr (inr star))) ∙
        ( inv (ξ (inr (inl star))) ∙ inv (ξ (inl (inl star)))))
  has-free-loop-double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles =
    has-free-loop-concat-map-𝕊¹
      ( ( map-Σ-map-base ∂ Q) ∘
        ( double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles))
      ( has-free-loop-double-map-third-boundary-three-sheeted-cover-bouquet-of-two-circles')
      ( inv (a (zero-Fin 2)))
      ( coherence-square-inv-word-Id
        ( a (zero-Fin 2))
        ( b (zero-Fin 2))
        ( a (one-Fin 2))
        ( a (neg-one-Fin 2))
        ( b (neg-one-Fin 2)))
```
