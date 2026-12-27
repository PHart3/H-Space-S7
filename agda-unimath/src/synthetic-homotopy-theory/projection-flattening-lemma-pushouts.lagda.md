# The projection of the flattening lemma for pushouts

```agda
module synthetic-homotopy-theory.projection-flattening-lemma-pushouts where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.span-diagrams
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.descent-data-pushouts
open import synthetic-homotopy-theory.equivalences-descent-data-pushouts
open import synthetic-homotopy-theory.families-descent-data-pushouts
open import synthetic-homotopy-theory.flattening-lemma-pushouts
```

</details>

## Idea

Consider a cocone `c` with vertex `X` under a span `A <- S -> B`, a type family
`Q` over `X` and
[descent data](synthetic-homotopy-theory.descent-data-pushouts.md) `P` for `Q`.
The
[flattening lemma](synthetic-homotopy-theory.flattening-lemma-pushouts.md)
equips the total space `Σ X Q` with a cocone under the span

```text
  Σ A PA <----- Σ S (PA ∘ f) -----> Σ B PB.
```

The projection `pr1 : Σ X Q → X` is the map of cocones induced by the three
projections, which form a morphism of spans. More generally, consider a
morphism of spans `(i , j , k)` from a span `A' <- S' -> B'` into the span
above. Then the composite of the cocone on `Σ X Q` with `(i , j , k)`,
followed by the projection `pr1`, is the composite of the cocone `c` with the
morphism of spans `(pr1 ∘ i , pr1 ∘ j , pr1 ∘ k)`.

## Lemma

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level}
  {A : UU l1} {PA : A → UU l2} {B : UU l3} {PB : B → UU l4}
  {X : UU l5} (Q : X → UU l6)
  (h : A → X) (k : B → X)
  (φ : (a : A) → PA a → Q (h a)) (ψ : (b : B) → PB b → Q (k b))
  where

  compute-ap-pr1-concat-ap-map-Σ :
    {x₁ x₂ : Σ A PA} (a : x₁ ＝ x₂) {y₁ y₂ : Σ B PB} (b : y₁ ＝ y₂)
    (γ : map-Σ Q h φ x₂ ＝ map-Σ Q k ψ y₁)
    (γ₀ : h (pr1 x₂) ＝ k (pr1 y₁)) → ap pr1 γ ＝ γ₀ →
    ap pr1 ((ap (map-Σ Q h φ) a ∙ γ) ∙ ap (map-Σ Q k ψ) b) ＝
    (ap h (ap pr1 a) ∙ γ₀) ∙ ap k (ap pr1 b)
  compute-ap-pr1-concat-ap-map-Σ refl refl γ γ₀ δ =
    ap (ap pr1) right-unit ∙ δ ∙ inv right-unit
```

## Theorem

```agda
module _
  {l1 l2 l3 l4 l5 l6 l7 : Level}
  {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X)
  (P : descent-data-pushout (make-span-diagram f g) l5 l6)
  (Q : X → UU l7)
  (e :
    equiv-descent-data-pushout P (descent-data-family-cocone-span-diagram c Q))
  where

  compute-ap-pr1-coherence-square-cocone-flattening-descent-data-pushout :
    (x :
      Σ S (left-family-descent-data-pushout P ∘ f)) →
    ap pr1
      ( coherence-square-cocone-flattening-descent-data-pushout f g c P Q e x) ＝
    coherence-square-cocone f g c (pr1 x)
  compute-ap-pr1-coherence-square-cocone-flattening-descent-data-pushout
    ( s , t) =
    ap-pr1-eq-pair-Σ (coherence-square-cocone f g c s) _

module _
  {l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : Level}
  {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X)
  (P : descent-data-pushout (make-span-diagram f g) l5 l6)
  (Q : X → UU l7)
  (e :
    equiv-descent-data-pushout P (descent-data-family-cocone-span-diagram c Q))
  {S' : UU l8} {A' : UU l9} {B' : UU l10}
  (f' : S' → A') (g' : S' → B')
  (i : A' → Σ A (left-family-descent-data-pushout P))
  (j : B' → Σ B (right-family-descent-data-pushout P))
  (k : S' → Σ S (left-family-descent-data-pushout P ∘ f))
  (coh-l :
    coherence-square-maps k f'
      ( vertical-map-span-flattening-descent-data-pushout P)
      ( i))
  (coh-r :
    coherence-square-maps g' k j
      ( horizontal-map-span-flattening-descent-data-pushout P))
  where

  htpy-cocone-map-pr1-comp-cocone-hom-span-flattening-descent-data-pushout :
    htpy-cocone f' g'
      ( cocone-map f' g'
        ( comp-cocone-hom-span
          ( vertical-map-span-flattening-descent-data-pushout P)
          ( horizontal-map-span-flattening-descent-data-pushout P)
          ( f')
          ( g')
          ( i)
          ( j)
          ( k)
          ( cocone-flattening-descent-data-pushout f g c P Q e)
          ( coh-l)
          ( coh-r))
        ( pr1))
      ( comp-cocone-hom-span f g f' g'
        ( pr1 ∘ i)
        ( pr1 ∘ j)
        ( pr1 ∘ k)
        ( c)
        ( pr1 ·l coh-l)
        ( pr1 ·l coh-r))
  pr1
    htpy-cocone-map-pr1-comp-cocone-hom-span-flattening-descent-data-pushout =
    refl-htpy
  pr1
    ( pr2
      htpy-cocone-map-pr1-comp-cocone-hom-span-flattening-descent-data-pushout) =
    refl-htpy
  pr2
    ( pr2
      htpy-cocone-map-pr1-comp-cocone-hom-span-flattening-descent-data-pushout)
    s' =
    ( right-unit) ∙
    ( compute-ap-pr1-concat-ap-map-Σ Q
      ( horizontal-map-cocone f g c)
      ( vertical-map-cocone f g c)
      ( left-map-equiv-descent-data-pushout P
        ( descent-data-family-cocone-span-diagram c Q)
        ( e))
      ( right-map-equiv-descent-data-pushout P
        ( descent-data-family-cocone-span-diagram c Q)
        ( e))
      ( coh-l s')
      ( coh-r s')
      ( coherence-square-cocone-flattening-descent-data-pushout f g c P Q e
        ( k s'))
      ( coherence-square-cocone f g c (pr1 (k s')))
      ( compute-ap-pr1-coherence-square-cocone-flattening-descent-data-pushout
        f g c P Q e (k s')))
```
