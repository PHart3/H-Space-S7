# Total spaces of reindexings of families of sets over the circle along maps from the torus

```agda
module synthetic-homotopy-theory.total-spaces-reindexing-families-of-sets-circle-along-torus-maps where
```

<details><summary>Imports</summary>

```agda
open import foundation.1-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identifications-total-spaces-families-of-sets
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.homotopies-maps-out-of-torus
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.reindexing-families-of-sets-circle-along-torus-maps
```

</details>

## Idea

Let `P` be a family of [sets](foundation-core.sets.md) over the
[circle](synthetic-homotopy-theory.circle.md) and let `F : 𝕊¹ × 𝕊¹ → 𝕊¹` be a map
along which `P` can be
[reindexed](synthetic-homotopy-theory.reindexing-families-of-sets-circle-along-torus-maps.md),
with maps `m (u , t) : P u → P (F (u , t))`. These induce a map

```text
  M : Σ (𝕊¹ × 𝕊¹) (P ∘ pr1) → Σ 𝕊¹ P,    ((u , t) , y) ↦ (F (u , t) , m (u , t) y)
```

of total spaces. Consider a map `χ : 𝕊¹ → Σ 𝕊¹ P` with
[free loop](synthetic-homotopy-theory.free-loops-of-maps-out-of-circle.md)
`((base , y₀) , L)` and a second map `F' : 𝕊¹ × 𝕊¹ → 𝕊¹`. We give a criterion for
the square

```text
               F'
    𝕊¹ × 𝕊¹ ---------> 𝕊¹
       |               |
       |               | χ
       ∨               ∨
  Σ (𝕊¹ × 𝕊¹) (P ∘ pr1) -> Σ 𝕊¹ P
               M
```

to commute, where the left map is `(v , t) ↦ ((pr1 (χ v) , t) , pr2 (χ v))`.
Both composites are maps from the torus into a
[1-type](foundation-core.1-types.md), so it suffices to compare their
[pairs of loops](synthetic-homotopy-theory.homotopies-maps-out-of-torus.md).
These are identifications in the total space of a family of sets, so it
suffices to compare their projections to the circle.

## Lemmas on identifications

```agda
module _
  {l1 l2 : Level} {A : UU l1} {B : A → UU l2}
  where

  compute-ap-pr1-conjugate-Id :
    {s' s : Σ A B} (q : s' ＝ s) (X : s' ＝ s') (θ : pr1 s ＝ pr1 s) →
    ap pr1 X ∙ ap pr1 q ＝ ap pr1 q ∙ θ →
    ap pr1 (inv q ∙ (X ∙ q)) ＝ θ
  compute-ap-pr1-conjugate-Id refl X θ α =
    ap (ap pr1) right-unit ∙ inv right-unit ∙ α

module _
  {l1 l2 l3 : Level} {S : UU l1} {T : UU l2} {Z : UU l3} (F : S × T → Z)
  where

  coherence-square-ap-binary-Id :
    {x x' : S} {t : T} {z : Z} (q : x ＝ x') (l : t ＝ t)
    (e : F (x' , t) ＝ z) (ω : z ＝ z) →
    ap (λ t' → F (x' , t')) l ∙ e ＝ e ∙ ω →
    ap (λ t' → F (x , t')) l ∙ (ap (λ u → F (u , t)) q ∙ e) ＝
    (ap (λ u → F (u , t)) q ∙ e) ∙ ω
  coherence-square-ap-binary-Id refl l e ω α = α
```

## Definitions

### The map of total spaces

```agda
module _
  {l : Level} (P : 𝕊¹ → UU l) (H : (x : 𝕊¹) → is-set (P x))
  (F : 𝕊¹ × 𝕊¹ → 𝕊¹) {ω₁ ω₂ : base-𝕊¹ ＝ base-𝕊¹}
  (EF : Eq-pair-of-loops-map-torus F base-𝕊¹ ω₁ ω₂)
  (K₁ : tr P ω₁ ~ tr P loop-𝕊¹) (K₂ : tr P ω₂ ~ id)
  where

  map-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    Σ (𝕊¹ × 𝕊¹) (P ∘ pr1) → Σ 𝕊¹ P
  map-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    map-Σ P F (map-reindexing-family-of-sets-𝕊¹-map-torus P H F EF K₁ K₂)

  left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    (χ : 𝕊¹ → Σ 𝕊¹ P) → 𝕊¹ × 𝕊¹ → Σ 𝕊¹ P
  left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus χ (v , t) =
    map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
      ( (pr1 (χ v) , t) , pr2 (χ v))

  left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    Σ 𝕊¹ P → Σ 𝕊¹ P
  left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus s =
    map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
      ( (pr1 s , base-𝕊¹) , pr2 s)

  eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    (y : P base-𝕊¹) →
    left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
      ( base-𝕊¹ , y) ＝
    ( base-𝕊¹ , y)
  eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
    y =
    eq-pair-Σ
      ( pr1 EF)
      ( ( ap
          ( tr P (pr1 EF))
          ( htpy-eq
            ( compute-base-map-reindexing-family-of-sets-𝕊¹-map-torus
              P H F EF K₁ K₂)
            ( y))) ∙
        ( is-section-inv-tr P (pr1 EF) y))

  compute-ap-pr1-eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    (y : P base-𝕊¹) →
    ap pr1
      ( eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
        ( y)) ＝
    pr1 EF
  compute-ap-pr1-eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
    y =
    ap-pr1-eq-pair-Σ (pr1 EF) _

  compute-ap-pr1-ap-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    {s t : Σ 𝕊¹ P} (p : s ＝ t) →
    ap pr1
      ( ap
        ( left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
        ( p)) ＝
    ap (left-circle-map-torus F) (ap pr1 p)
  compute-ap-pr1-ap-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
    refl =
    refl
```

## Properties

### A criterion for the square of total spaces to commute

```agda
module _
  {l : Level} (P : 𝕊¹ → UU l) (H : (x : 𝕊¹) → is-set (P x))
  (F : 𝕊¹ × 𝕊¹ → 𝕊¹) {ω₁ ω₂ : base-𝕊¹ ＝ base-𝕊¹}
  (EF : Eq-pair-of-loops-map-torus F base-𝕊¹ ω₁ ω₂)
  (K₁ : tr P ω₁ ~ tr P loop-𝕊¹) (K₂ : tr P ω₂ ~ id)
  (χ : 𝕊¹ → Σ 𝕊¹ P) {y₀ : P base-𝕊¹}
  {L : Id {A = Σ 𝕊¹ P} (base-𝕊¹ , y₀) (base-𝕊¹ , y₀)}
  (Eχ : has-free-loop-map-𝕊¹ χ ((base-𝕊¹ , y₀) , L))
  (F' : 𝕊¹ × 𝕊¹ → 𝕊¹) {ω₁' ω₂' : base-𝕊¹ ＝ base-𝕊¹}
  (EF' : Eq-pair-of-loops-map-torus F' base-𝕊¹ ω₁' ω₂')
  {θ₁ : base-𝕊¹ ＝ base-𝕊¹}
  (h₁ : ap (left-circle-map-torus F) (ap pr1 L) ∙ pr1 EF ＝ pr1 EF ∙ θ₁)
  (h₁' : ap (pr1 ∘ χ) ω₁' ∙ ap pr1 (pr1 Eχ) ＝ ap pr1 (pr1 Eχ) ∙ θ₁)
  (h₂ : ap (pr1 ∘ χ) ω₂' ∙ ap pr1 (pr1 Eχ) ＝ ap pr1 (pr1 Eχ) ∙ ω₂)
  (let M = map-total-space-reindexing-family-of-sets-𝕊¹-map-torus P H F EF K₁ K₂)
  (let
    J =
      left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
        P H F EF K₁ K₂)
  (let
    eJ =
      eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
        P H F EF K₁ K₂ y₀)
  (let q = pr1 Eχ)
  (let
    Φ =
      left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus
        P H F EF K₁ K₂ χ)
  where

  first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    Id {A = Σ 𝕊¹ P} (base-𝕊¹ , y₀) (base-𝕊¹ , y₀)
  first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    inv q ∙ (ap χ ω₁' ∙ q)

  second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    Id {A = Σ 𝕊¹ P} (base-𝕊¹ , y₀) (base-𝕊¹ , y₀)
  second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    inv q ∙ (ap χ ω₂' ∙ q)

  compute-ap-pr1-first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    ap pr1
      ( first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus) ＝
    θ₁
  compute-ap-pr1-first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    compute-ap-pr1-conjugate-Id q (ap χ ω₁') θ₁
      ( ap (_∙ ap pr1 q) (inv (ap-comp pr1 χ ω₁')) ∙ h₁')

  compute-ap-pr1-second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    ap pr1
      ( second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus) ＝
    ω₂
  compute-ap-pr1-second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    compute-ap-pr1-conjugate-Id q (ap χ ω₂') ω₂
      ( ap (_∙ ap pr1 q) (inv (ap-comp pr1 χ ω₂')) ∙ h₂)

  Eq-pair-of-loops-right-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    Eq-pair-of-loops-map-torus
      ( χ ∘ F')
      ( base-𝕊¹ , y₀)
      ( first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
      ( second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
  Eq-pair-of-loops-right-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    concat-Eq-pair-of-loops-map-torus
      ( χ ∘ F')
      ( map-Eq-pair-of-loops-map-torus χ F' EF')
      ( q)
      ( inv (is-section-inv-concat q (ap χ ω₁' ∙ q)))
      ( inv (is-section-inv-concat q (ap χ ω₂' ∙ q)))

  coherence-square-first-loop-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    ap J L ∙ eJ ＝
    eJ ∙ first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus
  coherence-square-first-loop-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    eq-eq-ap-pr1-family-of-sets H _ _
      ( ( ap-concat pr1 (ap J L) eJ) ∙
        ( ap-binary
          ( _∙_)
          ( compute-ap-pr1-ap-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
            P H F EF K₁ K₂ L)
          ( compute-ap-pr1-eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
            P H F EF K₁ K₂ y₀)) ∙
        ( h₁) ∙
        ( inv
          ( ap-binary
            ( _∙_)
            ( compute-ap-pr1-eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
              P H F EF K₁ K₂ y₀)
            ( compute-ap-pr1-first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus))) ∙
        ( inv
          ( ap-concat pr1 eJ
            ( first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus))))

  compute-ap-pr1-eq-base-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    ap pr1 (ap J q ∙ eJ) ＝
    ap (left-circle-map-torus F) (ap pr1 q) ∙ pr1 EF
  compute-ap-pr1-eq-base-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    ( ap-concat pr1 (ap J q) eJ) ∙
    ( ap-binary
      ( _∙_)
      ( compute-ap-pr1-ap-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
        P H F EF K₁ K₂ q)
      ( compute-ap-pr1-eq-base-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus
        P H F EF K₁ K₂ y₀))

  coherence-square-second-loop-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    ap
      ( right-circle-map-torus Φ)
      ( loop-𝕊¹) ∙
    ( ap J q ∙ eJ) ＝
    ( ap J q ∙ eJ) ∙
    second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus
  coherence-square-second-loop-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    eq-eq-ap-pr1-family-of-sets H _ _
      ( ( ap-concat pr1
          ( ap
            ( right-circle-map-torus Φ)
            ( loop-𝕊¹))
          ( ap J q ∙ eJ)) ∙
        ( ap-binary
          ( _∙_)
          ( inv
            ( ap-comp pr1
              ( right-circle-map-torus Φ)
              ( loop-𝕊¹)))
          ( compute-ap-pr1-eq-base-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)) ∙
        ( coherence-square-ap-binary-Id F
          ( ap pr1 q)
          ( loop-𝕊¹)
          ( pr1 EF)
          ( ω₂)
          ( pr2 (pr2 EF))) ∙
        ( inv
          ( ap-binary
            ( _∙_)
            ( compute-ap-pr1-eq-base-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
            ( compute-ap-pr1-second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus))) ∙
        ( inv
          ( ap-concat pr1
            ( ap J q ∙ eJ)
            ( second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus))))

  Eq-pair-of-loops-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
    Eq-pair-of-loops-map-torus
      ( Φ)
      ( base-𝕊¹ , y₀)
      ( first-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
      ( second-loop-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
  pr1
    Eq-pair-of-loops-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
    ap J q ∙ eJ
  pr1
    ( pr2
      Eq-pair-of-loops-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus) =
    pr2
      ( has-free-loop-concat-map-𝕊¹
        ( J ∘ χ)
        ( has-free-loop-comp-map-𝕊¹ J χ Eχ)
        ( eJ)
        ( coherence-square-first-loop-left-circle-map-total-space-reindexing-family-of-sets-𝕊¹-map-torus))
  pr2
    ( pr2
      Eq-pair-of-loops-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus) =
    coherence-square-second-loop-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus

  abstract
    htpy-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus :
      Φ ~
      χ ∘ F'
    htpy-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus =
      htpy-Eq-pair-of-loops-map-torus
        ( is-1-type-Σ
          ( is-1-type-𝕊¹)
          ( λ x → is-trunc-succ-is-trunc zero-𝕋 (H x)))
        ( Φ)
        ( χ ∘ F')
        ( Eq-pair-of-loops-left-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
        ( Eq-pair-of-loops-right-map-square-total-space-reindexing-family-of-sets-𝕊¹-map-torus)
```
