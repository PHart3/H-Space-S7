# Unit fillings of products with the circle

```agda
module synthetic-homotopy-theory.unit-fillings-products-with-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.cartesian-products-of-pushouts
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a family of maps `∂ᵢ : 𝕊¹ → V` out of the
[circle](synthetic-homotopy-theory.circle.md), indexed by `i : I`, and the
[pushout](synthetic-homotopy-theory.pushouts.md) `U` of the span

```text
         ∂            pr1
  V <------- I × 𝕊¹ -------> I,
```

which is obtained from `V` by attaching a disk along every circle `∂ᵢ`. The
{{#concept "unit filling" Disambiguation="of a product with the circle" Agda=cocone-unit-filling-product-𝕊¹}}
of `V × 𝕊¹` along the family `∂` is the pushout of the span

```text
           ∂ × id                    (i , u , t) ↦ (i , u · t)
  V × 𝕊¹ <-------- (I × 𝕊¹) × 𝕊¹ ---------------------------> I × 𝕊¹.
```

Suppose that there is a map `χ : V → 𝕊¹` such that `χ (∂ᵢ u) ＝ u` for all `i`
and `u`. Then the unit filling is the product `U × 𝕊¹`, with the inclusion

```text
  V × 𝕊¹ → U × 𝕊¹,    (w , t) ↦ (q w , χ w · t)
```

where `q : V → U` is the inclusion of `V`. Composing this inclusion with a map
`∂' × id : 𝕊¹ × 𝕊¹ → V × 𝕊¹` gives a map from the torus to `U × 𝕊¹`, whose
[pair of loops](synthetic-homotopy-theory.maps-out-of-torus.md) is determined by
the images of the
[free loop](synthetic-homotopy-theory.free-loops-of-maps-out-of-circle.md) of
`∂'` under `q` and `χ`.

Indeed, the
{{#concept "shear map" Disambiguation="of a product with the circle" Agda=shear-product-𝕊¹}}
`(w , t) ↦ (w , χ w · t)` is an
[equivalence](foundation-core.equivalences.md) of `V × 𝕊¹`, and so is the shear
map `(i , u , t) ↦ (i , u , u · t)` of `(I × 𝕊¹) × 𝕊¹`. They form an equivalence
from the span above to the span

```text
           ∂ × id                    pr1 × id
  V × 𝕊¹ <-------- (I × 𝕊¹) × 𝕊¹ ------------> I × 𝕊¹,
```

and
[products with a type preserve pushouts](synthetic-homotopy-theory.cartesian-products-of-pushouts.md).

## Definitions

### The shear map of a product with the circle

```agda
module _
  {l : Level} {V : UU l} (χ : V → 𝕊¹)
  where

  shear-product-𝕊¹ : V × 𝕊¹ → V × 𝕊¹
  shear-product-𝕊¹ = tot (λ w → mul-𝕊¹ (χ w))

  is-equiv-shear-product-𝕊¹ : is-equiv shear-product-𝕊¹
  is-equiv-shear-product-𝕊¹ =
    is-equiv-tot-is-fiberwise-equiv (λ w → is-equiv-mul-𝕊¹ (χ w))
```

### Sheared maps of products with the circle

```agda
module _
  {l1 l2 : Level} {V : UU l1} {U : UU l2} (g : V → U) (χ : V → 𝕊¹)
  where

  sheared-map-product-𝕊¹ : V × 𝕊¹ → U × 𝕊¹
  sheared-map-product-𝕊¹ (w , t) = (g w , mul-𝕊¹ (χ w) t)
```

### The right map of the span of a unit filling

```agda
right-map-span-unit-filling-product-𝕊¹ :
  {l : Level} {I : UU l} → (I × 𝕊¹) × 𝕊¹ → I × 𝕊¹
right-map-span-unit-filling-product-𝕊¹ ((i , u) , t) = (i , mul-𝕊¹ u t)
```

### The cocone of a unit filling

We allow the left map of the span to be any map homotopic to `∂ × id`.

```agda
module _
  {l1 l2 l3 : Level} {I : UU l1} {V : UU l2} {U : UU l3}
  (∂ : I × 𝕊¹ → V) (c : cocone ∂ pr1 U)
  (χ : V → 𝕊¹) (G : χ ∘ ∂ ~ pr2)
  (F : (I × 𝕊¹) × 𝕊¹ → V × 𝕊¹) (K : F ~ map-product ∂ id)
  where

  coherence-square-shear-unit-filling-product-𝕊¹ :
    coherence-square-maps
      ( shear-product-𝕊¹ pr2)
      ( F)
      ( map-product ∂ id)
      ( shear-product-𝕊¹ χ)
  coherence-square-shear-unit-filling-product-𝕊¹ ((i , u) , t) =
    ( ap (shear-product-𝕊¹ χ) (K ((i , u) , t))) ∙
    ( ap (λ y → (∂ (i , u) , mul-𝕊¹ y t)) (G (i , u)))

  cocone-unit-filling-product-𝕊¹ :
    cocone F right-map-span-unit-filling-product-𝕊¹ (U × 𝕊¹)
  cocone-unit-filling-product-𝕊¹ =
    comp-cocone-hom-span
      ( map-product ∂ id)
      ( map-product pr1 id)
      ( F)
      ( right-map-span-unit-filling-product-𝕊¹)
      ( shear-product-𝕊¹ χ)
      ( id)
      ( shear-product-𝕊¹ pr2)
      ( cocone-product-right ∂ pr1 c 𝕊¹)
      ( coherence-square-shear-unit-filling-product-𝕊¹)
      ( refl-htpy)
```

## Properties

### The unit filling is a pushout

```agda
  abstract
    up-cocone-unit-filling-product-𝕊¹ :
      universal-property-pushout ∂ pr1 c →
      universal-property-pushout
        ( F)
        ( right-map-span-unit-filling-product-𝕊¹)
        ( cocone-unit-filling-product-𝕊¹)
    up-cocone-unit-filling-product-𝕊¹ up-c =
      universal-property-pushout-extended-by-equivalences
        ( map-product ∂ id)
        ( map-product pr1 id)
        ( F)
        ( right-map-span-unit-filling-product-𝕊¹)
        ( shear-product-𝕊¹ χ)
        ( id)
        ( shear-product-𝕊¹ pr2)
        ( cocone-product-right ∂ pr1 c 𝕊¹)
        ( universal-property-pushout-cocone-product-right ∂ pr1 c 𝕊¹ up-c)
        ( coherence-square-shear-unit-filling-product-𝕊¹)
        ( refl-htpy)
        ( is-equiv-shear-product-𝕊¹ χ)
        ( is-equiv-id)
        ( is-equiv-shear-product-𝕊¹ pr2)
```

### The pair of loops of a sheared map restricted to a torus

Consider maps `g : V → U` and `χ : V → 𝕊¹`, and a map `∂ : 𝕊¹ → V` with the free
loop `(v , w)`. If `g` sends `w` to the loop `ω` and `χ` sends `w` to the loop
`ω'` of the circle, then the map `(u , t) ↦ (g (∂ u) , χ (∂ u) · t)` has the
pair of loops `(ω , ω')` and `(refl , loop)`.

```agda
module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2}
  where

  compute-ap-pair-eq-pair :
    (x : A) {y y' : B} (r : y ＝ y') → ap (pair x) r ＝ eq-pair refl r
  compute-ap-pair-eq-pair x refl = refl

  coherence-square-eq-pair-Id :
    {l3 : Level} {S : UU l3} (a : S → A) (b : S → B)
    {x₀ x₂ : S} (l : x₀ ＝ x₂)
    {u₀ u₂ : A} (e₀ : a x₀ ＝ u₀) (ω : u₀ ＝ u₂) (e₂ : a x₂ ＝ u₂)
    {c₀ c₂ : B} (p₀ : b x₀ ＝ c₀) (ω' : c₀ ＝ c₂) (p₂ : b x₂ ＝ c₂) →
    ap a l ∙ e₂ ＝ e₀ ∙ ω → ap b l ∙ p₂ ＝ p₀ ∙ ω' →
    ap (λ x → (a x , b x)) l ∙ eq-pair e₂ p₂ ＝
    eq-pair e₀ p₀ ∙ eq-pair ω ω'
  coherence-square-eq-pair-Id a b refl refl refl ._ refl refl ._ refl refl =
    refl

module _
  {l : Level} {U : UU l}
  where

  coherence-base-sheared-map-product-𝕊¹ :
    {y x : U} (a : y ＝ x) {z : 𝕊¹} (c : z ＝ base-𝕊¹) →
    ap (pair y) (right-unit-law-mul-𝕊¹ z) ∙ eq-pair a c ＝
    eq-pair a
      ( ap (λ z' → mul-𝕊¹ z' base-𝕊¹) c ∙ left-unit-law-mul-𝕊¹ base-𝕊¹) ∙
    refl
  coherence-base-sheared-map-product-𝕊¹ {y} refl refl =
    ( right-unit) ∙
    ( compute-ap-pair-eq-pair y (right-unit-law-mul-𝕊¹ base-𝕊¹)) ∙
    ( ap (eq-pair refl) (inv coherence-unit-laws-mul-𝕊¹)) ∙
    ( inv right-unit)

module _
  {l1 l2 : Level} {V : UU l1} {U : UU l2} (g : V → U) (χ : V → 𝕊¹)
  (∂ : 𝕊¹ → V) {v : V} {w : v ＝ v} (E : has-free-loop-map-𝕊¹ ∂ (v , w))
  {x : U} {ω : x ＝ x} (e : g v ＝ x) (sg : ap g w ∙ e ＝ e ∙ ω)
  {ω' : base-𝕊¹ ＝ base-𝕊¹} (p : χ v ＝ base-𝕊¹) (sχ : ap χ w ∙ p ＝ p ∙ ω')
  (let
    Eg =
      has-free-loop-concat-map-𝕊¹
        ( g ∘ ∂)
        ( has-free-loop-comp-map-𝕊¹ g ∂ E)
        ( e)
        ( sg))
  (let
    Eχ =
      has-free-loop-concat-map-𝕊¹
        ( χ ∘ ∂)
        ( has-free-loop-comp-map-𝕊¹ χ ∂ E)
        ( p)
        ( sχ))
  where

  Eq-pair-of-loops-sheared-map-product-𝕊¹ :
    Eq-pair-of-loops-map-torus
      ( sheared-map-product-𝕊¹ g χ ∘ map-product ∂ id)
      ( x , base-𝕊¹)
      ( eq-pair ω ω')
      ( eq-pair refl loop-𝕊¹)
  Eq-pair-of-loops-sheared-map-product-𝕊¹ =
    Eq-pair-of-loops-map-torus-htpy
      ( sheared-map-product-𝕊¹ g χ ∘ map-product ∂ id)
      ( λ u → (g (∂ u) , χ (∂ u)))
      ( λ t → (x , t))
      ( λ u → ap (pair (g (∂ u))) (right-unit-law-mul-𝕊¹ (χ (∂ u))))
      ( λ t →
        eq-pair
          ( pr1 Eg)
          ( ap (λ z → mul-𝕊¹ z t) (pr1 Eχ) ∙ left-unit-law-mul-𝕊¹ t))
      ( eq-pair (pr1 Eg) (pr1 Eχ))
      ( refl)
      ( coherence-square-eq-pair-Id
        ( g ∘ ∂)
        ( χ ∘ ∂)
        ( loop-𝕊¹)
        ( pr1 Eg)
        ( ω)
        ( pr1 Eg)
        ( pr1 Eχ)
        ( ω')
        ( pr1 Eχ)
        ( pr2 Eg)
        ( pr2 Eχ))
      ( right-unit ∙ compute-ap-pair-eq-pair x loop-𝕊¹)
      ( coherence-base-sheared-map-product-𝕊¹ (pr1 Eg) (pr1 Eχ))
```
