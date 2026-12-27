# The total space of the three-sheeted cover of `M(2,3,4)` is `M(2,2,4)`

```agda
module synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers

open import foundation.0-maps
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.coproduct-types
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
open import foundation.transport-along-identifications
open import foundation.truncated-maps
open import foundation.truncation-levels
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.fillings-three-sheeted-covers-circle
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.homotopies-maps-out-of-torus
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.three-fillings-total-space-three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.three-sheeted-covers-circle
open import synthetic-homotopy-theory.unit-fillings-products-with-circle
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

The total space of the
[three-sheeted cover](synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4.md)
`Q` of the
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2,3,4)` is a
[pushout of three tori and three circles](synthetic-homotopy-theory.three-fillings-total-space-three-sheeted-cover-finite-seifert-type-2-3-4.md)
under `U × 𝕊¹`, where `U` is a bouquet of two circles `a` and `b`. With `h` the
loop of the circle factor, the three tori are attached along the pairs of loops
`(b⁻¹ a⁻¹ h⁻¹ , h)`, `(a , h)` and `(b h⁻¹ , h)`, and they are mapped to the
circles by `[-3 , 2]`, `[1 , 2]` and `[-3 , 4]`.

The type `M(2,2,4)` is the pushout of three tori and three circles under
`(𝕊¹ ∨ 𝕊¹) × 𝕊¹`, where the tori are attached along the pairs of loops
`(x , h)`, `(y , h)` and `((x y)⁻¹ , h)`, and they are mapped to the circles by
`[1 , 2]`, `[1 , 2]` and `[-3 , 4]`. The two spans are equivalent:

- The loops `b⁻¹ a⁻¹` and `a` form a second basis of the bouquet `U`, so there
  is an equivalence `β : 𝕊¹ ∨ 𝕊¹ ≃ U` that sends `x` to `b⁻¹ a⁻¹` and `y` to
  `a`. It sends `(x y)⁻¹` to `b`.
- Let `χ : 𝕊¹ ∨ 𝕊¹ → 𝕊¹` be the map that sends `x` to the loop of the circle
  and `y` to the constant loop. The equivalence `(w , t) ↦ (β w , χ w · t)`
  sends the three pairs of loops to `(b⁻¹ a⁻¹ h , h)`, `(a , h)` and
  `(b h⁻¹ , h)`.
- The self-equivalence `(u , t) ↦ (u , t · u · u)` of the first torus turns the
  pair of loops `(b⁻¹ a⁻¹ h⁻¹ , h)` into `(b⁻¹ a⁻¹ h , h)` and the map
  `[-3 , 2]` into `[1 , 2]`.

Hence we obtain an [equivalence](foundation-core.equivalences.md)
`M(2,2,4) ≃ Σ M(2,3,4) Q`, and its composite with the first projection is a
three-sheeted covering map `M(2,2,4) → M(2,3,4)`
{{#cite Yang26}}. Since the equivalence of spans is the identity on the three
circles, this map restricts to the identity on the third filling circles.

## Definitions

### The basis change of the bouquet of two circles

```agda
module _
  {l : Level} {Z : UU l} {z : Z}
  where

  loop-basis-change-bouquet-of-two-circles :
    (unit + unit → z ＝ z) → unit + unit → z ＝ z
  loop-basis-change-bouquet-of-two-circles L (inl star) =
    inv (L (inr star)) ∙ inv (L (inl star))
  loop-basis-change-bouquet-of-two-circles L (inr star) = L (inl star)

  loop-inv-basis-change-bouquet-of-two-circles :
    (unit + unit → z ＝ z) → unit + unit → z ＝ z
  loop-inv-basis-change-bouquet-of-two-circles L (inl star) = L (inr star)
  loop-inv-basis-change-bouquet-of-two-circles L (inr star) =
    inv (L (inl star) ∙ L (inr star))

  is-section-loop-inv-basis-change-bouquet-of-two-circles :
    (L : unit + unit → z ＝ z) →
    loop-basis-change-bouquet-of-two-circles
      ( loop-inv-basis-change-bouquet-of-two-circles L) ~
    L
  is-section-loop-inv-basis-change-bouquet-of-two-circles L (inl star) =
    ( ap (_∙ inv (L (inr star))) (inv-inv (L (inl star) ∙ L (inr star)))) ∙
    ( is-retraction-inv-concat' (L (inr star)) (L (inl star)))
  is-section-loop-inv-basis-change-bouquet-of-two-circles L (inr star) = refl

  is-retraction-loop-inv-basis-change-bouquet-of-two-circles :
    (L : unit + unit → z ＝ z) →
    loop-inv-basis-change-bouquet-of-two-circles
      ( loop-basis-change-bouquet-of-two-circles L) ~
    L
  is-retraction-loop-inv-basis-change-bouquet-of-two-circles L (inl star) =
    refl
  is-retraction-loop-inv-basis-change-bouquet-of-two-circles L (inr star) =
    ( ap inv (is-section-inv-concat' (L (inl star)) (inv (L (inr star))))) ∙
    ( inv-inv (L (inr star)))

module _
  {l : Level} (Z : UU l)
  where

  basis-change-bouquet-of-two-circles :
    bouquet-structure (unit + unit) Z → bouquet-structure (unit + unit) Z
  basis-change-bouquet-of-two-circles (z , L) =
    ( z , loop-basis-change-bouquet-of-two-circles L)

  is-equiv-basis-change-bouquet-of-two-circles :
    is-equiv basis-change-bouquet-of-two-circles
  is-equiv-basis-change-bouquet-of-two-circles =
    is-equiv-is-invertible
      ( λ (z , L) → (z , loop-inv-basis-change-bouquet-of-two-circles L))
      ( λ (z , L) →
        eq-pair-eq-fiber
          ( eq-htpy
            ( is-section-loop-inv-basis-change-bouquet-of-two-circles L)))
      ( λ (z , L) →
        eq-pair-eq-fiber
          ( eq-htpy
            ( is-retraction-loop-inv-basis-change-bouquet-of-two-circles L)))

module _
  {l1 : Level} {X : UU l1} (s : bouquet-structure (unit + unit) X)
  where

  htpy-loop-ev-basis-change-bouquet-of-two-circles :
    {l2 : Level} {Z : UU l2} (f : X → Z) →
    (λ x → ap f (loop-basis-change-bouquet-of-two-circles (pr2 s) x)) ~
    loop-basis-change-bouquet-of-two-circles (λ x → ap f (pr2 s x))
  htpy-loop-ev-basis-change-bouquet-of-two-circles f (inl star) =
    ( ap-concat f (inv (pr2 s (inr star))) (inv (pr2 s (inl star)))) ∙
    ( ap-binary
      ( _∙_)
      ( ap-inv f (pr2 s (inr star)))
      ( ap-inv f (pr2 s (inl star))))
  htpy-loop-ev-basis-change-bouquet-of-two-circles f (inr star) = refl

  abstract
    up-basis-change-bouquet-of-two-circles :
      universal-property-bouquet-of-circles s →
      universal-property-bouquet-of-circles
        ( basis-change-bouquet-of-two-circles X s)
    up-basis-change-bouquet-of-two-circles up-s Z =
      is-equiv-htpy
        ( basis-change-bouquet-of-two-circles Z ∘ ev-bouquet-structure s Z)
        ( λ f →
          eq-pair-eq-fiber
            ( eq-htpy (htpy-loop-ev-basis-change-bouquet-of-two-circles f)))
        ( is-equiv-comp
          ( basis-change-bouquet-of-two-circles Z)
          ( ev-bouquet-structure s Z)
          ( up-s Z)
          ( is-equiv-basis-change-bouquet-of-two-circles Z))

boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph :
  bouquet-structure
    ( unit + unit)
    ( reduced-total-space-three-sheeted-cover-pants-graph)
boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph =
  basis-change-bouquet-of-two-circles
    ( reduced-total-space-three-sheeted-cover-pants-graph)
    ( bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)

up-boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph :
  universal-property-bouquet-of-circles
    ( boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
up-boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph =
  up-basis-change-bouquet-of-two-circles
    ( bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
    ( up-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
```

### The equivalence from the pants graph to the bouquet of two circles

```agda
map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph :
  pants-graph → reduced-total-space-three-sheeted-cover-pants-graph
map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph =
  map-equiv-universal-property-bouquet-of-circles
    ( bouquet-structure-pants-graph)
    ( up-bouquet-structure-pants-graph)
    ( boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
    ( up-boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)

is-equiv-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph :
  is-equiv map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph
is-equiv-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph =
  is-equiv-map-equiv-universal-property-bouquet-of-circles
    ( bouquet-structure-pants-graph)
    ( up-bouquet-structure-pants-graph)
    ( boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
    ( up-boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)

Eq-bouquet-structure-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph :
  Eq-bouquet-structure
    ( ev-bouquet-structure
      ( bouquet-structure-pants-graph)
      ( reduced-total-space-three-sheeted-cover-pants-graph)
      ( map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph))
    ( boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
Eq-bouquet-structure-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph =
  Eq-eq-bouquet-structure _ _
    ( is-section-map-inv-is-equiv
      ( up-bouquet-structure-pants-graph
        ( reduced-total-space-three-sheeted-cover-pants-graph))
      ( boundary-bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph))
```

### The map from the pants graph to the circle

```agda
loop-bouquet-structure-winding-map-pants-graph :
  unit + unit → base-𝕊¹ ＝ base-𝕊¹
loop-bouquet-structure-winding-map-pants-graph (inl star) = loop-𝕊¹
loop-bouquet-structure-winding-map-pants-graph (inr star) = refl

winding-map-pants-graph : pants-graph → 𝕊¹
winding-map-pants-graph =
  map-inv-is-equiv
    ( up-bouquet-structure-pants-graph 𝕊¹)
    ( base-𝕊¹ , loop-bouquet-structure-winding-map-pants-graph)

Eq-bouquet-structure-winding-map-pants-graph :
  Eq-bouquet-structure
    ( ev-bouquet-structure
      ( bouquet-structure-pants-graph)
      ( 𝕊¹)
      ( winding-map-pants-graph))
    ( base-𝕊¹ , loop-bouquet-structure-winding-map-pants-graph)
Eq-bouquet-structure-winding-map-pants-graph =
  Eq-eq-bouquet-structure _ _
    ( is-section-map-inv-is-equiv
      ( up-bouquet-structure-pants-graph 𝕊¹)
      ( base-𝕊¹ , loop-bouquet-structure-winding-map-pants-graph))
```

### The equivalence of spans

```agda
map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  pants-graph × 𝕊¹ →
  reduced-total-space-three-sheeted-cover-pants-graph × 𝕊¹
map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  sheared-map-product-𝕊¹
    ( map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
    ( winding-map-pants-graph)

is-equiv-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  is-equiv
    map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
is-equiv-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  is-equiv-comp
    ( map-product
      ( map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
      ( id))
    ( shear-product-𝕊¹ winding-map-pants-graph)
    ( is-equiv-shear-product-𝕊¹ winding-map-pants-graph)
    ( is-equiv-map-product
      ( map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
      ( id)
      ( is-equiv-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
      ( is-equiv-id))

map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹) →
  ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)
map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  map-coproduct
    ( map-coproduct (transposed-shear-torus ∘ transposed-shear-torus) id)
    ( id)

is-equiv-map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  is-equiv
    map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
is-equiv-map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  is-equiv-map-coproduct
    ( is-equiv-map-coproduct
      ( is-equiv-comp
        ( transposed-shear-torus)
        ( transposed-shear-torus)
        ( is-equiv-transposed-shear-torus)
        ( is-equiv-transposed-shear-torus))
      ( is-equiv-id))
    ( is-equiv-id)
```

## Properties

### Lemmas on identifications

```agda
module _
  {l1 l2 : Level} {S : UU l1} {Z : UU l2} (f : S → Z)
  where

  coherence-square-ap-inv-concat-Id :
    {x₀ x₁ x₂ : S} (l₁ : x₀ ＝ x₁) (l₂ : x₁ ＝ x₂) {z₀ z₁ z₂ : Z}
    (e₀ : f x₀ ＝ z₀) (e₁ : f x₁ ＝ z₁) (e₂ : f x₂ ＝ z₂)
    (m₁ : z₀ ＝ z₁) (m₂ : z₁ ＝ z₂) →
    ap f l₁ ∙ e₁ ＝ e₀ ∙ m₁ → ap f l₂ ∙ e₂ ＝ e₁ ∙ m₂ →
    ap f (inv (l₁ ∙ l₂)) ∙ e₀ ＝ e₂ ∙ inv (m₁ ∙ m₂)
  coherence-square-ap-inv-concat-Id
    refl refl refl ._ ._ refl refl refl refl =
    refl

module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2}
  where

  compute-concat-eq-pair-eq-pair-refl-eq-pair-refl :
    {x y : A} {s t u v : B}
    (p : x ＝ y) (q : s ＝ t) (r : t ＝ u) (r' : u ＝ v) →
    (eq-pair p q ∙ eq-pair refl r) ∙ eq-pair refl r' ＝
    eq-pair p ((q ∙ r) ∙ r')
  compute-concat-eq-pair-eq-pair-refl-eq-pair-refl refl refl refl r' = refl
```

### The pairs of loops of the three tori

```agda
module _
  (let t = bouquet-structure-reduced-total-space-three-sheeted-cover-pants-graph)
  (let a = loop-bouquet-structure t (inl star))
  (let b = loop-bouquet-structure t (inr star))
  (let β = map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
  (let χ = winding-map-pants-graph)
  (let
    e =
      pr1
        Eq-bouquet-structure-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
  (let
    ε =
      pr2
        Eq-bouquet-structure-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
  (let p = pr1 Eq-bouquet-structure-winding-map-pants-graph)
  (let σ = pr2 Eq-bouquet-structure-winding-map-pants-graph)
  where

  coherence-square-third-loop-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph :
    ap β third-loop-pants-graph ∙ e ＝ e ∙ b
  coherence-square-third-loop-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph =
    ( coherence-square-ap-inv-concat-Id β
      ( first-loop-pants-graph)
      ( second-loop-pants-graph)
      ( e)
      ( e)
      ( e)
      ( inv b ∙ inv a)
      ( a)
      ( ε (inl star))
      ( ε (inr star))) ∙
    ( ap
      ( e ∙_)
      ( is-retraction-loop-inv-basis-change-bouquet-of-two-circles
        ( loop-bouquet-structure t)
        ( inr star)))

  coherence-square-third-loop-winding-map-pants-graph :
    ap χ third-loop-pants-graph ∙ p ＝ p ∙ inv loop-𝕊¹
  coherence-square-third-loop-winding-map-pants-graph =
    ( coherence-square-ap-inv-concat-Id χ
      ( first-loop-pants-graph)
      ( second-loop-pants-graph)
      ( p)
      ( p)
      ( p)
      ( loop-𝕊¹)
      ( refl)
      ( σ (inl star))
      ( σ (inr star))) ∙
    ( ap (p ∙_) (ap inv right-unit))

  Eq-pair-of-loops-first-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    Eq-pair-of-loops-map-torus
      ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
        map-product first-boundary-map-pants-graph id)
      ( base-bouquet-structure t , base-𝕊¹)
      ( eq-pair (inv b ∙ inv a) loop-𝕊¹)
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-first-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    Eq-pair-of-loops-sheared-map-product-𝕊¹ β χ
      ( first-boundary-map-pants-graph)
      ( has-free-loop-first-boundary-map-pants-graph)
      ( e)
      ( ε (inl star))
      ( p)
      ( σ (inl star))

  Eq-pair-of-loops-second-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    Eq-pair-of-loops-map-torus
      ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
        map-product second-boundary-map-pants-graph id)
      ( base-bouquet-structure t , base-𝕊¹)
      ( eq-pair a refl)
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-second-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    Eq-pair-of-loops-sheared-map-product-𝕊¹ β χ
      ( second-boundary-map-pants-graph)
      ( has-free-loop-second-boundary-map-pants-graph)
      ( e)
      ( ε (inr star))
      ( p)
      ( σ (inr star))

  Eq-pair-of-loops-third-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    Eq-pair-of-loops-map-torus
      ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
        map-product third-boundary-map-pants-graph id)
      ( base-bouquet-structure t , base-𝕊¹)
      ( eq-pair b (inv loop-𝕊¹))
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-third-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    Eq-pair-of-loops-sheared-map-product-𝕊¹ β χ
      ( third-boundary-map-pants-graph)
      ( has-free-loop-third-boundary-map-pants-graph)
      ( e)
      ( coherence-square-third-loop-map-pants-graph-reduced-total-space-three-sheeted-cover-pants-graph)
      ( p)
      ( coherence-square-third-loop-winding-map-pants-graph)

  Eq-pair-of-loops-sheared-first-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    Eq-pair-of-loops-map-torus
      ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
        inl ∘
        inl ∘
        transposed-shear-torus ∘
        transposed-shear-torus)
      ( base-bouquet-structure t , base-𝕊¹)
      ( eq-pair (inv b ∙ inv a) loop-𝕊¹)
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-sheared-first-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    tr
      ( λ ω →
        Eq-pair-of-loops-map-torus
          ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
            inl ∘
            inl ∘
            transposed-shear-torus ∘
            transposed-shear-torus)
          ( base-bouquet-structure t , base-𝕊¹)
          ( ω)
          ( eq-pair refl loop-𝕊¹))
      ( ( compute-concat-eq-pair-eq-pair-refl-eq-pair-refl
          ( inv b ∙ inv a)
          ( inv loop-𝕊¹)
          ( loop-𝕊¹)
          ( loop-𝕊¹)) ∙
        ( ap
          ( λ ω → eq-pair (inv b ∙ inv a) (ω ∙ loop-𝕊¹))
          ( left-inv loop-𝕊¹)))
      ( Eq-pair-of-loops-map-torus-comp-transposed-shear-torus
        ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
          inl ∘
          inl ∘
          transposed-shear-torus)
        ( Eq-pair-of-loops-map-torus-comp-transposed-shear-torus
          ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
            inl ∘
            inl)
          ( Eq-pair-of-loops-first-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)))

Eq-pair-of-loops-sheared-map-torus-neg-three-two-𝕊¹ :
  Eq-pair-of-loops-map-torus
    ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2) ∘
      transposed-shear-torus ∘
      transposed-shear-torus)
    ( base-𝕊¹)
    ( loop-𝕊¹)
    ( power-int-Ω (int-ℕ 2) 𝕊¹-Pointed-Type loop-𝕊¹)
Eq-pair-of-loops-sheared-map-torus-neg-three-two-𝕊¹ =
  tr
    ( λ ω →
      Eq-pair-of-loops-map-torus
        ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2) ∘
          transposed-shear-torus ∘
          transposed-shear-torus)
        ( base-𝕊¹)
        ( ω)
        ( power-int-Ω (int-ℕ 2) 𝕊¹-Pointed-Type loop-𝕊¹))
    ( ( ap
        ( _∙ power-int-Ω (int-ℕ 2) 𝕊¹-Pointed-Type loop-𝕊¹)
        ( inv
          ( power-int-add-Ω 𝕊¹-Pointed-Type loop-𝕊¹
            ( int-ℕ 2)
            ( one-ℤ -ℤ int-ℕ 4)))) ∙
      ( inv
        ( power-int-add-Ω 𝕊¹-Pointed-Type loop-𝕊¹
          ( int-ℕ 2)
          ( int-ℕ 2 +ℤ (one-ℤ -ℤ int-ℕ 4)))))
    ( Eq-pair-of-loops-map-torus-comp-transposed-shear-torus
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2) ∘ transposed-shear-torus)
      ( Eq-pair-of-loops-map-torus-comp-transposed-shear-torus
        ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2))
        ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2))))
```

### The squares of the equivalence of spans commute

```agda
coherence-square-left-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  coherence-square-maps
    ( map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
coherence-square-left-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl x)) =
  htpy-Eq-pair-of-loops-map-torus
    ( is-1-type-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹)
    ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      map-product first-boundary-map-pants-graph id)
    ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      inl ∘
      inl ∘
      transposed-shear-torus ∘
      transposed-shear-torus)
    ( Eq-pair-of-loops-first-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( Eq-pair-of-loops-sheared-first-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( x)
coherence-square-left-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr x)) =
  htpy-Eq-pair-of-loops-map-torus
    ( is-1-type-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹)
    ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      map-product second-boundary-map-pants-graph id)
    ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      inl ∘
      inr)
    ( Eq-pair-of-loops-second-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( Eq-pair-of-loops-second-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( x)
coherence-square-left-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr x) =
  htpy-Eq-pair-of-loops-map-torus
    ( is-1-type-product-reduced-total-space-three-sheeted-cover-pants-graph-𝕊¹)
    ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      map-product third-boundary-map-pants-graph id)
    ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 ∘
      inr)
    ( Eq-pair-of-loops-third-torus-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( Eq-pair-of-loops-third-torus-left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( x)

coherence-square-right-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  coherence-square-maps
    ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( id)
    ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
coherence-square-right-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inl x)) =
  ap
    ( inl ∘ inl)
    ( htpy-Eq-pair-of-loops-map-torus
      ( is-1-type-𝕊¹)
      ( map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 2) ∘
        transposed-shear-torus ∘
        transposed-shear-torus)
      ( unit-map-torus-𝕊¹ (int-ℕ 2))
      ( Eq-pair-of-loops-sheared-map-torus-neg-three-two-𝕊¹)
      ( Eq-pair-of-loops-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( x))
coherence-square-right-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inl (inr x)) =
  refl
coherence-square-right-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  ( inr x) =
  refl
```

### The total space of the three-sheeted cover of `M(2,3,4)` is a pushout of the span of `M(2,2,4)`

```agda
cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  cocone
    ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  comp-cocone-hom-span
    ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( id)
    ( map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( coherence-square-left-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( coherence-square-right-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)

abstract
  up-cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    universal-property-pushout
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
      ( cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  up-cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    universal-property-pushout-extended-by-equivalences
      ( left-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( right-map-span-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
      ( map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( id)
      ( map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( up-cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( coherence-square-left-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( coherence-square-right-map-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-equiv-map-domain-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-equiv-id)
      ( is-equiv-map-spanning-type-equiv-span-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

### The equivalence `M(2,2,4) ≃ Σ M(2,3,4) Q`

```agda
map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  finite-Seifert-type-2-2-4 →
  total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  cogap
    ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
    ( cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)

abstract
  is-equiv-map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    is-equiv
      map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
  is-equiv-map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    is-equiv-up-pushout-up-pushout
      ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
      ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
      ( cocone-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4)))
      ( cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( htpy-compute-cogap
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
        ( cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( up-pushout
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4)))
      ( up-cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
```

### The three-sheeted covering map `M(2,2,4) → M(2,3,4)`

```agda
map-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  finite-Seifert-type-2-2-4 → finite-Seifert-type-2-3-4
map-three-sheeted-cover-finite-Seifert-type-2-3-4 =
  pr1 ∘
  map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
```

### The three-sheeted covering map restricts to the identity on the third filling circles

```agda
htpy-third-filling-circle-map-three-sheeted-cover-finite-Seifert-type-2-3-4 :
  (t : 𝕊¹) →
  map-three-sheeted-cover-finite-Seifert-type-2-3-4
    ( inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4) (inr t)) ＝
  inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4) (inr t)
htpy-third-filling-circle-map-three-sheeted-cover-finite-Seifert-type-2-3-4 t =
  ( ap
    ( pr1)
    ( ( compute-inr-cogap
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
        ( cocone-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( inr t)) ∙
      ( htpy-vertical-map-cocone-three-fillings-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( inr t)))) ∙
  ( pr1
    ( pr2
      htpy-cocone-map-pr1-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
    ( inr (inr t))) ∙
  ( ap
    ( inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4) ∘ inr)
    ( htpy-id-has-free-loop-map-𝕊¹
      ( pr1 ∘
        single-map-total-space-transposition-cover-𝕊¹
          ( third-boundary-three-sheeted-cover-pants-graph)
          ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
          ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph))
      ( has-free-loop-pr1-single-map-total-space-transposition-cover-𝕊¹
        ( third-boundary-three-sheeted-cover-pants-graph)
        ( equiv-chart-third-boundary-three-sheeted-cover-pants-graph)
        ( coherence-square-chart-third-boundary-three-sheeted-cover-pants-graph))
      ( t)))
```

### The three-sheeted covering map is 0-truncated

```agda
abstract
  is-0-map-map-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    is-0-map map-three-sheeted-cover-finite-Seifert-type-2-3-4
  is-0-map-map-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    is-trunc-map-comp zero-𝕋
      ( pr1)
      ( map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-trunc-map-pr1 zero-𝕋
        ( is-set-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( is-trunc-map-is-equiv zero-𝕋
        ( is-equiv-map-equiv-finite-Seifert-type-2-2-4-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
```

## References

{{#bibliography}}
