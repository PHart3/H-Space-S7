# The Hopf construction

```agda
module synthetic-homotopy-theory.hopf-construction where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.span-diagrams
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.descent-data-pushouts
open import synthetic-homotopy-theory.descent-pushouts
open import synthetic-homotopy-theory.flattening-lemma-pushouts
open import synthetic-homotopy-theory.joins-of-types
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.suspensions-of-types
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a type `A` equipped with a binary operation `μ` such that the maps
`μ a` and `x ↦ μ x b` are [equivalences](foundation-core.equivalences.md) for
all `a b : A`. The
{{#concept "Hopf construction" Agda=family-hopf-construction}} is the type
family over the [suspension](synthetic-homotopy-theory.suspensions-of-types.md)
of `A` given by the
[descent data](synthetic-homotopy-theory.descent-data-pushouts.md) consisting
of the type `A` over both poles and the equivalence `μ a` over the meridian of
`a`. Its total space is the
[join](synthetic-homotopy-theory.joins-of-types.md) `A * A`. Indeed, by the
[flattening lemma](synthetic-homotopy-theory.flattening-lemma-pushouts.md) the
total space is the pushout of the span

```text
         pr2            (a , x) ↦ μ a x
    A <------- A × A -------------------> A,
```

and the equivalence `(a , x) ↦ (x , μ a x)` of `A × A` turns the two maps of
this span into the two projections.

## Definitions

### The descent data of the Hopf construction

```agda
module _
  {l : Level} {A : UU l} (μ : A → A → A)
  (L : (a : A) → is-equiv (μ a))
  where

  descent-data-hopf-construction :
    descent-data-pushout
      ( make-span-diagram (terminal-map A) (terminal-map A))
      ( l)
      ( l)
  pr1 descent-data-hopf-construction _ = A
  pr1 (pr2 descent-data-hopf-construction) _ = A
  pr2 (pr2 descent-data-hopf-construction) a = (μ a , L a)
```

### The family of the Hopf construction

```agda
  family-hopf-construction : suspension A → UU l
  family-hopf-construction =
    family-cocone-descent-data-pushout
      ( up-suspension' A)
      ( descent-data-hopf-construction)

  compute-north-family-hopf-construction :
    family-hopf-construction north-suspension ≃ A
  compute-north-family-hopf-construction =
    compute-left-family-cocone-descent-data-pushout
      ( up-suspension' A)
      ( descent-data-hopf-construction)
      ( star)

  compute-south-family-hopf-construction :
    family-hopf-construction south-suspension ≃ A
  compute-south-family-hopf-construction =
    compute-right-family-cocone-descent-data-pushout
      ( up-suspension' A)
      ( descent-data-hopf-construction)
      ( star)
```

## Properties

### The total space of the Hopf construction is the join `A * A`

```agda
module _
  {l : Level} {A : UU l} (μ : A → A → A)
  (L : (a : A) → is-equiv (μ a))
  (R : (b : A) → is-equiv (λ x → μ x b))
  where

  map-shear-hopf-construction : A × A → Σ A (λ _ → A)
  map-shear-hopf-construction (u , v) = (map-inv-is-equiv (R u) v , u)

  map-inv-shear-hopf-construction : Σ A (λ _ → A) → A × A
  map-inv-shear-hopf-construction (a , x) = (x , μ a x)

  is-section-map-inv-shear-hopf-construction :
    map-shear-hopf-construction ∘ map-inv-shear-hopf-construction ~ id
  is-section-map-inv-shear-hopf-construction (a , x) =
    ap (λ t → (t , x)) (is-retraction-map-inv-is-equiv (R x) a)

  is-retraction-map-inv-shear-hopf-construction :
    map-inv-shear-hopf-construction ∘ map-shear-hopf-construction ~ id
  is-retraction-map-inv-shear-hopf-construction (u , v) =
    ap (pair u) (is-section-map-inv-is-equiv (R u) v)

  is-equiv-map-shear-hopf-construction : is-equiv map-shear-hopf-construction
  is-equiv-map-shear-hopf-construction =
    is-equiv-is-invertible
      ( map-inv-shear-hopf-construction)
      ( is-section-map-inv-shear-hopf-construction)
      ( is-retraction-map-inv-shear-hopf-construction)

  coherence-right-shear-hopf-construction :
    coherence-square-maps
      ( pr2)
      ( map-shear-hopf-construction)
      ( pair star)
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-hopf-construction μ L))
  coherence-right-shear-hopf-construction (u , v) =
    ap (pair star) (is-section-map-inv-is-equiv (R u) v)

  cocone-join-total-space-hopf-construction :
    cocone
      ( pr1 {A = A} {B = λ _ → A})
      ( pr2)
      ( Σ (suspension A) (family-hopf-construction μ L))
  cocone-join-total-space-hopf-construction =
    comp-cocone-hom-span
      ( vertical-map-span-flattening-descent-data-pushout
        ( descent-data-hopf-construction μ L))
      ( horizontal-map-span-flattening-descent-data-pushout
        ( descent-data-hopf-construction μ L))
      ( pr1)
      ( pr2)
      ( pair star)
      ( pair star)
      ( map-shear-hopf-construction)
      ( cocone-flattening-descent-data-pushout
        ( terminal-map A)
        ( terminal-map A)
        ( cocone-suspension A)
        ( descent-data-hopf-construction μ L)
        ( family-hopf-construction μ L)
        ( inv-equiv-family-cocone-descent-data-pushout
          ( up-suspension' A)
          ( descent-data-hopf-construction μ L)))
      ( refl-htpy)
      ( coherence-right-shear-hopf-construction)

  abstract
    up-cocone-join-total-space-hopf-construction :
      universal-property-pushout
        ( pr1 {A = A} {B = λ _ → A})
        ( pr2)
        ( cocone-join-total-space-hopf-construction)
    up-cocone-join-total-space-hopf-construction =
      universal-property-pushout-extended-by-equivalences
        ( vertical-map-span-flattening-descent-data-pushout
          ( descent-data-hopf-construction μ L))
        ( horizontal-map-span-flattening-descent-data-pushout
          ( descent-data-hopf-construction μ L))
        ( pr1)
        ( pr2)
        ( pair star)
        ( pair star)
        ( map-shear-hopf-construction)
        ( cocone-flattening-descent-data-pushout
          ( terminal-map A)
          ( terminal-map A)
          ( cocone-suspension A)
          ( descent-data-hopf-construction μ L)
          ( family-hopf-construction μ L)
          ( inv-equiv-family-cocone-descent-data-pushout
            ( up-suspension' A)
            ( descent-data-hopf-construction μ L)))
        ( flattening-lemma-descent-data-pushout
          ( terminal-map A)
          ( terminal-map A)
          ( cocone-suspension A)
          ( descent-data-hopf-construction μ L)
          ( family-hopf-construction μ L)
          ( inv-equiv-family-cocone-descent-data-pushout
            ( up-suspension' A)
            ( descent-data-hopf-construction μ L))
          ( up-suspension' A))
        ( refl-htpy)
        ( coherence-right-shear-hopf-construction)
        ( is-equiv-is-invertible pr2 refl-htpy refl-htpy)
        ( is-equiv-is-invertible pr2 refl-htpy refl-htpy)
        ( is-equiv-map-shear-hopf-construction)

  map-compute-total-space-hopf-construction :
    A * A → Σ (suspension A) (family-hopf-construction μ L)
  map-compute-total-space-hopf-construction =
    cogap-join _ cocone-join-total-space-hopf-construction

  abstract
    is-equiv-map-compute-total-space-hopf-construction :
      is-equiv map-compute-total-space-hopf-construction
    is-equiv-map-compute-total-space-hopf-construction =
      is-equiv-up-pushout-up-pushout pr1 pr2
        ( cocone-join)
        ( cocone-join-total-space-hopf-construction)
        ( map-compute-total-space-hopf-construction)
        ( htpy-compute-cogap pr1 pr2
          ( cocone-join-total-space-hopf-construction))
        ( up-join)
        ( up-cocone-join-total-space-hopf-construction)

  compute-total-space-hopf-construction :
    A * A ≃ Σ (suspension A) (family-hopf-construction μ L)
  compute-total-space-hopf-construction =
    ( map-compute-total-space-hopf-construction ,
      is-equiv-map-compute-total-space-hopf-construction)
```
