# The fiber-cofiber construction

```agda
module synthetic-homotopy-theory.fiber-cofiber-construction where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositions
open import foundation.span-diagrams
open import foundation.subuniverse-of-truncated-types
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.cofibers-of-maps
open import synthetic-homotopy-theory.descent-data-pushouts
open import synthetic-homotopy-theory.descent-pushouts
open import synthetic-homotopy-theory.flattening-lemma-pushouts
open import synthetic-homotopy-theory.joins-of-types
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a map `κ : T → B` and a point `b : B`, and write `F` for the
[fiber](foundation-core.fibers-of-maps.md) of `κ` at `b`, consisting of pairs
`(t , p)` with `p : b ＝ κ t`. The
{{#concept "fiber-cofiber construction" Agda=family-fiber-cofiber-construction}}
is the type family over the
[cofiber](synthetic-homotopy-theory.cofibers-of-maps.md) of the inclusion
`F → T` given by the
[descent data](synthetic-homotopy-theory.descent-data-pushouts.md) consisting
of

- the family `t ↦ (b ＝ κ t)` over `T`,
- the type `b ＝ b` over the point, and
- the equivalence `p' ↦ p' ∙ p⁻¹` from `b ＝ κ t` to `b ＝ b` at `(t , p) : F`.

Its total space is the [join](synthetic-homotopy-theory.joins-of-types.md)
`F * (b ＝ b)`. Indeed, by the
[flattening lemma](synthetic-homotopy-theory.flattening-lemma-pushouts.md) the
total space is the pushout of the span

```text
  F <----- Σ ((t , p) : F), (b ＝ κ t) -----> (b ＝ b),
```

and the equivalence `((t , p') , q) ↦ ((t , q⁻¹ ∙ p') , p')` from
`F × (b ＝ b)` to the middle type turns the two maps of this span into the two
projections.

This is the type theoretic form of Ganea's theorem that the fiber of the
induced map from the cofiber of `F → T` to `B` is the join of `F` and the loop
space of `B`.

## Definitions

### The descent data of the fiber-cofiber construction

```agda
module _
  {l1 l2 : Level} {T : UU l1} {B : UU l2} (κ : T → B) (b : B)
  where

  span-diagram-cofiber-inclusion-fiber' : span-diagram l1 lzero (l1 ⊔ l2)
  span-diagram-cofiber-inclusion-fiber' =
    make-span-diagram
      ( inclusion-fiber' κ {b})
      ( terminal-map (fiber' κ b))

  descent-data-fiber-cofiber-construction :
    descent-data-pushout span-diagram-cofiber-inclusion-fiber' l2 l2
  pr1 descent-data-fiber-cofiber-construction t = (b ＝ κ t)
  pr1 (pr2 descent-data-fiber-cofiber-construction) _ = (b ＝ b)
  pr2 (pr2 descent-data-fiber-cofiber-construction) (t , p) =
    equiv-concat' b (inv p)
```

### The family of the fiber-cofiber construction

```agda
  family-fiber-cofiber-construction :
    cofiber (inclusion-fiber' κ {b}) → UU l2
  family-fiber-cofiber-construction =
    family-cocone-descent-data-pushout
      ( universal-property-cofiber (inclusion-fiber' κ {b}))
      ( descent-data-fiber-cofiber-construction)

  compute-inl-family-fiber-cofiber-construction :
    (t : T) →
    family-fiber-cofiber-construction (inl-cofiber (inclusion-fiber' κ) t) ≃
    (b ＝ κ t)
  compute-inl-family-fiber-cofiber-construction =
    compute-left-family-cocone-descent-data-pushout
      ( universal-property-cofiber (inclusion-fiber' κ {b}))
      ( descent-data-fiber-cofiber-construction)

  compute-point-family-fiber-cofiber-construction :
    family-fiber-cofiber-construction (point-cofiber (inclusion-fiber' κ)) ≃
    (b ＝ b)
  compute-point-family-fiber-cofiber-construction =
    compute-right-family-cocone-descent-data-pushout
      ( universal-property-cofiber (inclusion-fiber' κ {b}))
      ( descent-data-fiber-cofiber-construction)
      ( star)
```

## Properties

### Lemmas on identifications

```agda
module _
  {l : Level} {B : UU l}
  where

  is-section-concat-inv-concat-inv :
    {x y : B} (q : x ＝ x) (p' : x ＝ y) → p' ∙ inv (inv q ∙ p') ＝ q
  is-section-concat-inv-concat-inv q refl = ap inv right-unit ∙ inv-inv q

  is-retraction-concat-inv-concat-inv :
    {x y : B} (p p' : x ＝ y) → inv (p' ∙ inv p) ∙ p' ＝ p
  is-retraction-concat-inv-concat-inv p refl = right-unit ∙ inv-inv p
```

### The total space of the fiber-cofiber construction is the join of the fiber and the loop space

```agda
module _
  {l1 l2 : Level} {T : UU l1} {B : UU l2} (κ : T → B) (b : B)
  where

  map-shear-fiber-cofiber-construction :
    fiber' κ b × (b ＝ b) →
    Σ (fiber' κ b) (λ s → b ＝ κ (inclusion-fiber' κ s))
  map-shear-fiber-cofiber-construction ((t , p') , q) = ((t , inv q ∙ p') , p')

  map-inv-shear-fiber-cofiber-construction :
    Σ (fiber' κ b) (λ s → b ＝ κ (inclusion-fiber' κ s)) →
    fiber' κ b × (b ＝ b)
  map-inv-shear-fiber-cofiber-construction ((t , p) , p') =
    ((t , p') , p' ∙ inv p)

  is-section-map-inv-shear-fiber-cofiber-construction :
    map-shear-fiber-cofiber-construction ∘
    map-inv-shear-fiber-cofiber-construction ~
    id
  is-section-map-inv-shear-fiber-cofiber-construction ((t , p) , p') =
    ap (λ r → ((t , r) , p')) (is-retraction-concat-inv-concat-inv p p')

  is-retraction-map-inv-shear-fiber-cofiber-construction :
    map-inv-shear-fiber-cofiber-construction ∘
    map-shear-fiber-cofiber-construction ~
    id
  is-retraction-map-inv-shear-fiber-cofiber-construction ((t , p') , q) =
    ap (pair (t , p')) (is-section-concat-inv-concat-inv q p')

  is-equiv-map-shear-fiber-cofiber-construction :
    is-equiv map-shear-fiber-cofiber-construction
  is-equiv-map-shear-fiber-cofiber-construction =
    is-equiv-is-invertible
      ( map-inv-shear-fiber-cofiber-construction)
      ( is-section-map-inv-shear-fiber-cofiber-construction)
      ( is-retraction-map-inv-shear-fiber-cofiber-construction)

  coherence-right-shear-fiber-cofiber-construction :
    coherence-square-maps
      ( pr2)
      ( map-shear-fiber-cofiber-construction)
      ( pair star)
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-fiber-cofiber-construction κ b))
  coherence-right-shear-fiber-cofiber-construction ((t , p') , q) =
    ap (pair star) (is-section-concat-inv-concat-inv q p')

  cocone-join-total-space-fiber-cofiber-construction :
    cocone
      ( pr1 {A = fiber' κ b} {B = λ _ → b ＝ b})
      ( pr2)
      ( Σ ( cofiber (inclusion-fiber' κ {b}))
          ( family-fiber-cofiber-construction κ b))
  cocone-join-total-space-fiber-cofiber-construction =
    comp-cocone-hom-span
      ( vertical-map-span-flattening-descent-data-pushout
        ( descent-data-fiber-cofiber-construction κ b))
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-fiber-cofiber-construction κ b))
      ( pr1)
      ( pr2)
      ( id)
      ( pair star)
      ( map-shear-fiber-cofiber-construction)
      ( cocone-flattening-descent-data-pushout
        ( inclusion-fiber' κ)
        ( terminal-map (fiber' κ b))
        ( cocone-cofiber (inclusion-fiber' κ))
        ( descent-data-fiber-cofiber-construction κ b)
        ( family-fiber-cofiber-construction κ b)
        ( inv-equiv-family-cocone-descent-data-pushout
          ( universal-property-cofiber (inclusion-fiber' κ {b}))
          ( descent-data-fiber-cofiber-construction κ b)))
      ( refl-htpy)
      ( coherence-right-shear-fiber-cofiber-construction)

  abstract
    up-cocone-join-total-space-fiber-cofiber-construction :
      universal-property-pushout
        ( pr1 {A = fiber' κ b} {B = λ _ → b ＝ b})
        ( pr2)
        ( cocone-join-total-space-fiber-cofiber-construction)
    up-cocone-join-total-space-fiber-cofiber-construction =
      universal-property-pushout-extended-by-equivalences
        ( vertical-map-span-flattening-descent-data-pushout
          ( descent-data-fiber-cofiber-construction κ b))
        ( horizontal-map-span-flattening-descent-data-pushout
          ( descent-data-fiber-cofiber-construction κ b))
        ( pr1)
        ( pr2)
        ( id)
        ( pair star)
        ( map-shear-fiber-cofiber-construction)
        ( cocone-flattening-descent-data-pushout
          ( inclusion-fiber' κ)
          ( terminal-map (fiber' κ b))
          ( cocone-cofiber (inclusion-fiber' κ))
          ( descent-data-fiber-cofiber-construction κ b)
          ( family-fiber-cofiber-construction κ b)
          ( inv-equiv-family-cocone-descent-data-pushout
            ( universal-property-cofiber (inclusion-fiber' κ {b}))
            ( descent-data-fiber-cofiber-construction κ b)))
        ( flattening-lemma-descent-data-pushout
          ( inclusion-fiber' κ)
          ( terminal-map (fiber' κ b))
          ( cocone-cofiber (inclusion-fiber' κ))
          ( descent-data-fiber-cofiber-construction κ b)
          ( family-fiber-cofiber-construction κ b)
          ( inv-equiv-family-cocone-descent-data-pushout
            ( universal-property-cofiber (inclusion-fiber' κ {b}))
            ( descent-data-fiber-cofiber-construction κ b))
          ( universal-property-cofiber (inclusion-fiber' κ {b})))
        ( refl-htpy)
        ( coherence-right-shear-fiber-cofiber-construction)
        ( is-equiv-id)
        ( is-equiv-is-invertible pr2 refl-htpy refl-htpy)
        ( is-equiv-map-shear-fiber-cofiber-construction)

  map-compute-total-space-fiber-cofiber-construction :
    fiber' κ b * (b ＝ b) →
    Σ ( cofiber (inclusion-fiber' κ {b}))
      ( family-fiber-cofiber-construction κ b)
  map-compute-total-space-fiber-cofiber-construction =
    cogap-join _ cocone-join-total-space-fiber-cofiber-construction

  abstract
    is-equiv-map-compute-total-space-fiber-cofiber-construction :
      is-equiv map-compute-total-space-fiber-cofiber-construction
    is-equiv-map-compute-total-space-fiber-cofiber-construction =
      is-equiv-up-pushout-up-pushout pr1 pr2
        ( cocone-join)
        ( cocone-join-total-space-fiber-cofiber-construction)
        ( map-compute-total-space-fiber-cofiber-construction)
        ( htpy-compute-cogap pr1 pr2
          ( cocone-join-total-space-fiber-cofiber-construction))
        ( up-join)
        ( up-cocone-join-total-space-fiber-cofiber-construction)

  compute-total-space-fiber-cofiber-construction :
    fiber' κ b * (b ＝ b) ≃
    Σ ( cofiber (inclusion-fiber' κ {b}))
      ( family-fiber-cofiber-construction κ b)
  compute-total-space-fiber-cofiber-construction =
    ( map-compute-total-space-fiber-cofiber-construction ,
      is-equiv-map-compute-total-space-fiber-cofiber-construction)
```

### If `B` is `k+1`-truncated, then the family of the fiber-cofiber construction is `k`-truncated

```agda
module _
  {l1 l2 : Level} {T : UU l1} {B : UU l2} (κ : T → B) (b : B)
  (k : 𝕋) (H : is-trunc (succ-𝕋 k) B)
  where

  abstract
    is-trunc-family-fiber-cofiber-construction :
      (x : cofiber (inclusion-fiber' κ {b})) →
      is-trunc k (family-fiber-cofiber-construction κ b x)
    is-trunc-family-fiber-cofiber-construction =
      dependent-cogap-cofiber
        ( inclusion-fiber' κ)
        ( ( λ t →
            is-trunc-equiv k
              ( b ＝ κ t)
              ( compute-inl-family-fiber-cofiber-construction κ b t)
              ( H b (κ t))) ,
          ( λ _ →
            is-trunc-equiv k
              ( b ＝ b)
              ( compute-point-family-fiber-cofiber-construction κ b)
              ( H b b)) ,
          ( λ s → eq-is-prop (is-property-is-trunc k _)))
```
