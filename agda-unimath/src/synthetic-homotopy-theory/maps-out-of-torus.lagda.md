# Maps out of the torus

```agda
module synthetic-homotopy-theory.maps-out-of-torus where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositions
open import foundation.transport-along-identifications
open import foundation.type-arithmetic-cartesian-product-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

The torus is the product `𝕊¹ × 𝕊¹` of two
[circles](synthetic-homotopy-theory.circle.md). A map `F : 𝕊¹ × 𝕊¹ → Z`
restricts to two maps `u ↦ F (u , base)` and `t ↦ F (base , t)` out of the
circle, which send the loop of the circle to two loops at `F (base , base)`. We
say that `F` has the
{{#concept "pair of loops" Disambiguation="of a map out of the torus" Agda=Eq-pair-of-loops-map-torus}}
`ω₁ ω₂ : z ＝ z` if there is an identification `e : F (base , base) ＝ z` that
identifies the two loops of `F` with `ω₁` and `ω₂`, i.e., such that the squares

```text
                   ap (u ↦ F (u , base)) loop
  F (base , base) ----------------------------> F (base , base)
         |                                             |
       e |                                             | e
         ∨                                             ∨
         z ------------------------------------------> z
                              ω₁
```

and

```text
                   ap (t ↦ F (base , t)) loop
  F (base , base) ----------------------------> F (base , base)
         |                                             |
       e |                                             | e
         ∨                                             ∨
         z ------------------------------------------> z
                              ω₂
```

commute.

The {{#concept "shear map" Disambiguation="of the torus" Agda=shear-torus}} is
the equivalence `(u , v) ↦ (v , u · v)` of the torus. If `F` has the pair of
loops `(ω₁ , ω₂)`, then the composite of `F` with the shear map has the pair of
loops `(ω₂ , ω₁ ∙ ω₂)`.

## Definitions

### The pair of loops of a map out of the torus

```agda
module _
  {l : Level} {Z : UU l} (F : 𝕊¹ × 𝕊¹ → Z)
  where

  left-circle-map-torus : 𝕊¹ → Z
  left-circle-map-torus u = F (u , base-𝕊¹)

  right-circle-map-torus : 𝕊¹ → Z
  right-circle-map-torus t = F (base-𝕊¹ , t)

  diagonal-circle-map-torus : 𝕊¹ → Z
  diagonal-circle-map-torus t = F (t , t)

  Eq-pair-of-loops-map-torus : (z : Z) (ω₁ ω₂ : z ＝ z) → UU l
  Eq-pair-of-loops-map-torus z ω₁ ω₂ =
    Σ ( F (base-𝕊¹ , base-𝕊¹) ＝ z)
      ( λ e →
        ( ap left-circle-map-torus loop-𝕊¹ ∙ e ＝ e ∙ ω₁) ×
        ( ap right-circle-map-torus loop-𝕊¹ ∙ e ＝ e ∙ ω₂))
```

### The shear map of the torus

```agda
shear-torus : 𝕊¹ × 𝕊¹ → 𝕊¹ × 𝕊¹
shear-torus (u , v) = (v , mul-𝕊¹ u v)
```

### The transposed shear map of the torus

The **transposed shear map** `(u , v) ↦ (u , v · u)` is the composite of the
transposition of the torus with the shear map.

```agda
transposed-shear-torus : 𝕊¹ × 𝕊¹ → 𝕊¹ × 𝕊¹
transposed-shear-torus (u , v) = (u , mul-𝕊¹ v u)
```

## Properties

### Lemmas on commuting squares of identifications

We state the following lemmas for identifications with arbitrary end points, so
that they can be proven by identification elimination.

```agda
module _
  {l1 l2 l3 : Level} {S : UU l1} {Z : UU l2} {Z' : UU l3}
  (h : Z → Z') {f : S → Z}
  where

  map-coherence-square-ap-Id :
    {a₀ a₂ : S} (l : a₀ ＝ a₂) {z₀ z₂ : Z}
    (e₀ : f a₀ ＝ z₀) (e₂ : f a₂ ＝ z₂) (ω : z₀ ＝ z₂) →
    ap f l ∙ e₂ ＝ e₀ ∙ ω →
    ap (h ∘ f) l ∙ ap h e₂ ＝ ap h e₀ ∙ ap h ω
  map-coherence-square-ap-Id refl refl ._ ω refl = refl

module _
  {l1 l2 : Level} {S : UU l1} {Z : UU l2} {f g : S → Z} (H : g ~ f)
  where

  left-whisker-htpy-coherence-square-ap-Id :
    {a₀ a₂ : S} (l : a₀ ＝ a₂) {z₀ z₂ : Z}
    (e₀ : f a₀ ＝ z₀) (e₂ : f a₂ ＝ z₂) (ω : z₀ ＝ z₂) →
    ap f l ∙ e₂ ＝ e₀ ∙ ω →
    ap g l ∙ (H a₂ ∙ e₂) ＝ (H a₀ ∙ e₀) ∙ ω
  left-whisker-htpy-coherence-square-ap-Id refl refl ._ refl refl =
    inv right-unit

module _
  {l : Level} {Z : UU l}
  where

  horizontal-concat-coherence-square-Id :
    {k₀ k₁ k₂ z₀ z₁ z₂ : Z} (L₁ : k₀ ＝ k₁) (L₂ : k₁ ＝ k₂)
    (e₀ : k₀ ＝ z₀) (e₁ : k₁ ＝ z₁) (e₂ : k₂ ＝ z₂)
    (ω₁ : z₀ ＝ z₁) (ω₂ : z₁ ＝ z₂) →
    L₁ ∙ e₁ ＝ e₀ ∙ ω₁ → L₂ ∙ e₂ ＝ e₁ ∙ ω₂ →
    (L₁ ∙ L₂) ∙ e₂ ＝ e₀ ∙ (ω₁ ∙ ω₂)
  horizontal-concat-coherence-square-Id
    refl refl refl refl refl ._ ._ refl refl =
    refl

  vertical-concat-coherence-square-Id :
    {k₀ k₂ z₀ z₂ z₀' z₂' : Z} (L : k₀ ＝ k₂)
    (e₀ : k₀ ＝ z₀) (e₂ : k₂ ＝ z₂) (W : z₀ ＝ z₂)
    (q₀ : z₀ ＝ z₀') (q₂ : z₂ ＝ z₂') (W' : z₀' ＝ z₂') →
    L ∙ e₂ ＝ e₀ ∙ W → W ∙ q₂ ＝ q₀ ∙ W' →
    L ∙ (e₂ ∙ q₂) ＝ (e₀ ∙ q₀) ∙ W'
  vertical-concat-coherence-square-Id refl refl refl ._ refl refl ._ refl refl =
    refl

module _
  {l1 l2 : Level} {S : UU l1} {Z : UU l2} (F : S × S → Z)
  where

  compute-ap-diagonal :
    {a₀ a₂ : S} (l : a₀ ＝ a₂) →
    ap (λ t → F (t , t)) l ＝
    ap (λ t → F (t , a₀)) l ∙ ap (λ t → F (a₂ , t)) l
  compute-ap-diagonal refl = refl
```

### The pair of loops of a composite

```agda
module _
  {l1 l2 : Level} {Z : UU l1} {Z' : UU l2} (h : Z → Z') (F : 𝕊¹ × 𝕊¹ → Z)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  where

  map-Eq-pair-of-loops-map-torus :
    Eq-pair-of-loops-map-torus F z ω₁ ω₂ →
    Eq-pair-of-loops-map-torus (h ∘ F) (h z) (ap h ω₁) (ap h ω₂)
  map-Eq-pair-of-loops-map-torus (e , s₁ , s₂) =
    ( ap h e ,
      map-coherence-square-ap-Id h loop-𝕊¹ e e ω₁ s₁ ,
      map-coherence-square-ap-Id h loop-𝕊¹ e e ω₂ s₂)
```

### Changing the base point of the pair of loops

```agda
module _
  {l : Level} {Z : UU l} (F : 𝕊¹ × 𝕊¹ → Z)
  {z z' : Z} {ω₁ ω₂ : z ＝ z} {ω₁' ω₂' : z' ＝ z'}
  where

  concat-Eq-pair-of-loops-map-torus :
    Eq-pair-of-loops-map-torus F z ω₁ ω₂ →
    (q : z ＝ z') → ω₁ ∙ q ＝ q ∙ ω₁' → ω₂ ∙ q ＝ q ∙ ω₂' →
    Eq-pair-of-loops-map-torus F z' ω₁' ω₂'
  concat-Eq-pair-of-loops-map-torus (e , s₁ , s₂) q t₁ t₂ =
    ( e ∙ q ,
      vertical-concat-coherence-square-Id _ e e ω₁ q q ω₁' s₁ t₁ ,
      vertical-concat-coherence-square-Id _ e e ω₂ q q ω₂' s₂ t₂)
```

### The pair of loops of a map out of the torus that restricts to given maps

```agda
module _
  {l : Level} {Z : UU l} (F : 𝕊¹ × 𝕊¹ → Z)
  (f₁ f₂ : 𝕊¹ → Z)
  (H₁ : left-circle-map-torus F ~ f₁) (H₂ : right-circle-map-torus F ~ f₂)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  (e₁ : f₁ base-𝕊¹ ＝ z) (e₂ : f₂ base-𝕊¹ ＝ z)
  (s₁ : ap f₁ loop-𝕊¹ ∙ e₁ ＝ e₁ ∙ ω₁)
  (s₂ : ap f₂ loop-𝕊¹ ∙ e₂ ＝ e₂ ∙ ω₂)
  (α : H₁ base-𝕊¹ ∙ e₁ ＝ H₂ base-𝕊¹ ∙ e₂)
  where

  Eq-pair-of-loops-map-torus-htpy :
    Eq-pair-of-loops-map-torus F z ω₁ ω₂
  pr1 Eq-pair-of-loops-map-torus-htpy = H₁ base-𝕊¹ ∙ e₁
  pr1 (pr2 Eq-pair-of-loops-map-torus-htpy) =
    left-whisker-htpy-coherence-square-ap-Id H₁ loop-𝕊¹ e₁ e₁ ω₁ s₁
  pr2 (pr2 Eq-pair-of-loops-map-torus-htpy) =
    inv-tr
      ( λ e → ap (right-circle-map-torus F) loop-𝕊¹ ∙ e ＝ e ∙ ω₂)
      ( α)
      ( left-whisker-htpy-coherence-square-ap-Id H₂ loop-𝕊¹ e₂ e₂ ω₂ s₂)
```

### The diagonal loop of a map out of the torus

```agda
module _
  {l : Level} {Z : UU l} (F : 𝕊¹ × 𝕊¹ → Z)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  where

  coherence-diagonal-Eq-pair-of-loops-map-torus :
    (E : Eq-pair-of-loops-map-torus F z ω₁ ω₂) →
    ap (diagonal-circle-map-torus F) loop-𝕊¹ ∙ pr1 E ＝ pr1 E ∙ (ω₁ ∙ ω₂)
  coherence-diagonal-Eq-pair-of-loops-map-torus (e , s₁ , s₂) =
    ( ap (_∙ e) (compute-ap-diagonal F loop-𝕊¹)) ∙
    ( horizontal-concat-coherence-square-Id
      ( ap (left-circle-map-torus F) loop-𝕊¹)
      ( ap (right-circle-map-torus F) loop-𝕊¹)
      ( e)
      ( e)
      ( e)
      ( ω₁)
      ( ω₂)
      ( s₁)
      ( s₂))
```

### The shear map of the torus is an equivalence

```agda
abstract
  is-equiv-right-mul-𝕊¹ : (v : 𝕊¹) → is-equiv (λ u → mul-𝕊¹ u v)
  is-equiv-right-mul-𝕊¹ =
    function-apply-dependent-universal-property-𝕊¹
      ( λ v → is-equiv (λ u → mul-𝕊¹ u v))
      ( is-equiv-htpy id right-unit-law-mul-𝕊¹ is-equiv-id)
      ( eq-is-prop (is-property-is-equiv (λ u → mul-𝕊¹ u base-𝕊¹)))

  is-equiv-shear-torus : is-equiv shear-torus
  is-equiv-shear-torus =
    is-equiv-comp
      ( tot (λ v u → mul-𝕊¹ u v))
      ( map-commutative-product)
      ( is-equiv-map-commutative-product)
      ( is-equiv-tot-is-fiberwise-equiv is-equiv-right-mul-𝕊¹)
```

### The pair of loops of the composite of a map out of the torus with the shear map

```agda
module _
  {l : Level} {Z : UU l} (F : 𝕊¹ × 𝕊¹ → Z)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  (E : Eq-pair-of-loops-map-torus F z ω₁ ω₂)
  where

  Eq-pair-of-loops-map-torus-comp-shear-torus :
    Eq-pair-of-loops-map-torus (F ∘ shear-torus) z ω₂ (ω₁ ∙ ω₂)
  Eq-pair-of-loops-map-torus-comp-shear-torus =
    Eq-pair-of-loops-map-torus-htpy
      ( F ∘ shear-torus)
      ( right-circle-map-torus F)
      ( diagonal-circle-map-torus F)
      ( λ u → ap (λ y → F (base-𝕊¹ , y)) (right-unit-law-mul-𝕊¹ u))
      ( λ t → ap (λ y → F (t , y)) (left-unit-law-mul-𝕊¹ t))
      ( pr1 E)
      ( pr1 E)
      ( pr2 (pr2 E))
      ( coherence-diagonal-Eq-pair-of-loops-map-torus F E)
      ( ap
        ( λ c → ap (λ y → F (base-𝕊¹ , y)) c ∙ pr1 E)
        ( inv coherence-unit-laws-mul-𝕊¹))
```

### The transposed shear map of the torus is an equivalence

```agda
is-equiv-transposed-shear-torus : is-equiv transposed-shear-torus
is-equiv-transposed-shear-torus =
  is-equiv-tot-is-fiberwise-equiv is-equiv-right-mul-𝕊¹
```

### The pair of loops of the composite of a map out of the torus with the transposed shear map

If `F` has the pair of loops `(ω₁ , ω₂)`, then the composite of `F` with the
transposed shear map has the pair of loops `(ω₁ ∙ ω₂ , ω₂)`.

```agda
module _
  {l : Level} {Z : UU l} (F : 𝕊¹ × 𝕊¹ → Z)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  (E : Eq-pair-of-loops-map-torus F z ω₁ ω₂)
  where

  Eq-pair-of-loops-map-torus-comp-transposed-shear-torus :
    Eq-pair-of-loops-map-torus (F ∘ transposed-shear-torus) z (ω₁ ∙ ω₂) ω₂
  Eq-pair-of-loops-map-torus-comp-transposed-shear-torus =
    ( pr1 E' , pr2 (pr2 E') , pr1 (pr2 E'))
    where
    E' = Eq-pair-of-loops-map-torus-comp-shear-torus F E
```

### The pair of loops of the maps from the torus to the circle

```agda
module _
  (s n : ℤ)
  where

  coherence-base-map-torus-𝕊¹ :
    {x y : 𝕊¹} (p : x ＝ base-𝕊¹) (q : y ＝ base-𝕊¹) →
    (ap (mul-𝕊¹ x) q ∙ right-unit-law-mul-𝕊¹ x) ∙ p ＝
    (ap (λ x' → mul-𝕊¹ x' y) p ∙ left-unit-law-mul-𝕊¹ y) ∙ q
  coherence-base-map-torus-𝕊¹ refl refl =
    ap (_∙ refl) (inv coherence-unit-laws-mul-𝕊¹)

  Eq-pair-of-loops-map-torus-𝕊¹ :
    Eq-pair-of-loops-map-torus
      ( map-torus-𝕊¹ s n)
      ( base-𝕊¹)
      ( power-int-Ω s 𝕊¹-Pointed-Type loop-𝕊¹)
      ( power-int-Ω n 𝕊¹-Pointed-Type loop-𝕊¹)
  Eq-pair-of-loops-map-torus-𝕊¹ =
    Eq-pair-of-loops-map-torus-htpy
      ( map-torus-𝕊¹ s n)
      ( power-int-𝕊¹ s)
      ( power-int-𝕊¹ n)
      ( λ u →
        ( ap (mul-𝕊¹ (power-int-𝕊¹ s u)) (compute-base-power-int-𝕊¹ n)) ∙
        ( right-unit-law-mul-𝕊¹ (power-int-𝕊¹ s u)))
      ( λ t →
        ( ap
          ( λ x → mul-𝕊¹ x (power-int-𝕊¹ n t))
          ( compute-base-power-int-𝕊¹ s)) ∙
        ( left-unit-law-mul-𝕊¹ (power-int-𝕊¹ n t)))
      ( compute-base-power-int-𝕊¹ s)
      ( compute-base-power-int-𝕊¹ n)
      ( compute-loop-power-int-𝕊¹ s)
      ( compute-loop-power-int-𝕊¹ n)
      ( coherence-base-map-torus-𝕊¹
        ( compute-base-power-int-𝕊¹ s)
        ( compute-base-power-int-𝕊¹ n))
```

### The restrictions of the map `[1 , n]` from the torus to the circle

The map `u ↦ [1 , n] (u , base)` is homotopic to the identity map, and the map
`t ↦ [1 , n] (base , t)` sends the loop of the circle to its `n`-th power.

```agda
module _
  (n : ℤ)
  where

  compute-left-circle-unit-map-torus-𝕊¹ :
    left-circle-map-torus (unit-map-torus-𝕊¹ n) ~ id
  compute-left-circle-unit-map-torus-𝕊¹ u =
    ( ap (mul-𝕊¹ u) (compute-base-power-int-𝕊¹ n)) ∙
    ( right-unit-law-mul-𝕊¹ u)

  compute-base-unit-map-torus-𝕊¹ :
    unit-map-torus-𝕊¹ n (base-𝕊¹ , base-𝕊¹) ＝ base-𝕊¹
  compute-base-unit-map-torus-𝕊¹ =
    compute-left-circle-unit-map-torus-𝕊¹ base-𝕊¹

  coherence-base-unit-map-torus-𝕊¹ :
    {x : 𝕊¹} (c : x ＝ base-𝕊¹) →
    left-unit-law-mul-𝕊¹ x ∙ c ＝
    ap (mul-𝕊¹ base-𝕊¹) c ∙ right-unit-law-mul-𝕊¹ base-𝕊¹
  coherence-base-unit-map-torus-𝕊¹ refl =
    right-unit ∙ coherence-unit-laws-mul-𝕊¹

  compute-loop-right-circle-unit-map-torus-𝕊¹ :
    ap (right-circle-map-torus (unit-map-torus-𝕊¹ n)) loop-𝕊¹ ∙
    compute-base-unit-map-torus-𝕊¹ ＝
    compute-base-unit-map-torus-𝕊¹ ∙
    power-int-Ω n 𝕊¹-Pointed-Type loop-𝕊¹
  compute-loop-right-circle-unit-map-torus-𝕊¹ =
    tr
      ( λ e →
        ap (right-circle-map-torus (unit-map-torus-𝕊¹ n)) loop-𝕊¹ ∙ e ＝
        e ∙ power-int-Ω n 𝕊¹-Pointed-Type loop-𝕊¹)
      ( coherence-base-unit-map-torus-𝕊¹ (compute-base-power-int-𝕊¹ n))
      ( left-whisker-htpy-coherence-square-ap-Id
        ( λ t → left-unit-law-mul-𝕊¹ (power-int-𝕊¹ n t))
        ( loop-𝕊¹)
        ( compute-base-power-int-𝕊¹ n)
        ( compute-base-power-int-𝕊¹ n)
        ( power-int-Ω n 𝕊¹-Pointed-Type loop-𝕊¹)
        ( compute-loop-power-int-𝕊¹ n))
```
