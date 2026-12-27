# Pushouts of coproducts of spans

```agda
module synthetic-homotopy-theory.pushouts-of-coproducts-of-spans where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-coproduct-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.universal-property-coproduct-types
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a [span](foundation.spans.md) of the form

```text
          f               g₁ + g₂
  X <--------- S₁ + S₂ -----------> Y₁ + Y₂,
```

and write `f₁ := f ∘ inl` and `f₂ := f ∘ inr`. The
[pushout](synthetic-homotopy-theory.pushouts.md) of this span is obtained by
attaching `Y₁` and `Y₂` to `X` one at a time. More precisely, consider a pushout
`P` of the span

```text
       f₁        g₁
  X <------ S₁ ------> Y₁
```

with inclusions `i : X → P` and `j₁ : Y₁ → P`, and a pushout `Q` of the span

```text
      i ∘ f₂        g₂
  P <-------- S₂ ------> Y₂
```

with inclusions `k : P → Q` and `j₂ : Y₂ → Q`. Then `Q` is a pushout of the
coproduct span, with inclusions `k ∘ i` and `[k ∘ j₁ , j₂]`.

Conversely, every pushout `Q` of the coproduct span is obtained in this way from
any pushout `P` of the first span: the operation that sends a
[cocone](synthetic-homotopy-theory.cocones-under-spans.md) `(k , j₂)` under the
second span to the cocone `(k ∘ i , [k ∘ j₁ , j₂])` under the coproduct span is
an [equivalence](foundation-core.equivalences.md), and it reflects the
[universal property of pushouts](synthetic-homotopy-theory.universal-property-pushouts.md).

By iterating this, the pushout of a span `X ← S₁ + ⋯ + Sₙ → Y₁ + ⋯ + Yₙ` is
obtained by attaching the types `Yᵢ` one at a time.

## Definitions

### The cocone under the coproduct span

```agda
module _
  {l1 l2 l3 l4 l5 l6 l7 : Level}
  {X : UU l1} {S₁ : UU l2} {Y₁ : UU l3} {S₂ : UU l4} {Y₂ : UU l5}
  {P : UU l6} {Q : UU l7}
  (f : S₁ + S₂ → X) (g₁ : S₁ → Y₁) (g₂ : S₂ → Y₂)
  (c₁ : cocone (f ∘ inl) g₁ P)
  (c₂ : cocone (horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr) g₂ Q)
  where

  horizontal-map-cocone-coproduct-span : X → Q
  horizontal-map-cocone-coproduct-span =
    horizontal-map-cocone
      ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
      ( g₂)
      ( c₂) ∘
    horizontal-map-cocone (f ∘ inl) g₁ c₁

  vertical-map-cocone-coproduct-span : Y₁ + Y₂ → Q
  vertical-map-cocone-coproduct-span =
    rec-coproduct
      ( horizontal-map-cocone
          ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
          ( g₂)
          ( c₂) ∘
        vertical-map-cocone (f ∘ inl) g₁ c₁)
      ( vertical-map-cocone
        ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
        ( g₂)
        ( c₂))

  coherence-square-cocone-coproduct-span :
    horizontal-map-cocone-coproduct-span ∘ f ~
    vertical-map-cocone-coproduct-span ∘ map-coproduct g₁ g₂
  coherence-square-cocone-coproduct-span (inl s) =
    ap
      ( horizontal-map-cocone
        ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
        ( g₂)
        ( c₂))
      ( coherence-square-cocone (f ∘ inl) g₁ c₁ s)
  coherence-square-cocone-coproduct-span (inr s) =
    coherence-square-cocone
      ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
      ( g₂)
      ( c₂)
      ( s)

  cocone-coproduct-span : cocone f (map-coproduct g₁ g₂) Q
  cocone-coproduct-span =
    ( horizontal-map-cocone-coproduct-span ,
      vertical-map-cocone-coproduct-span ,
      coherence-square-cocone-coproduct-span)
```

## Properties

### Cocones under a coproduct span are pairs of cocones

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level}
  {X : UU l1} {S₁ : UU l2} {Y₁ : UU l3} {S₂ : UU l4} {Y₂ : UU l5}
  (f : S₁ + S₂ → X) (g₁ : S₁ → Y₁) (g₂ : S₂ → Y₂)
  (Z : UU l6)
  where

  extension-cocone-coproduct-span :
    cocone (f ∘ inl) g₁ Z → UU (l4 ⊔ l5 ⊔ l6)
  extension-cocone-coproduct-span c =
    Σ ( Y₂ → Z)
      ( λ y₂ → horizontal-map-cocone (f ∘ inl) g₁ c ∘ f ∘ inr ~ y₂ ∘ g₂)

  map-split-cocone-coproduct-span :
    cocone f (map-coproduct g₁ g₂) Z →
    Σ (cocone (f ∘ inl) g₁ Z) extension-cocone-coproduct-span
  map-split-cocone-coproduct-span (x , y , K) =
    ( (x , y ∘ inl , K ∘ inl) , (y ∘ inr , K ∘ inr))

  abstract
    is-equiv-map-split-cocone-coproduct-span :
      is-equiv map-split-cocone-coproduct-span
    is-equiv-map-split-cocone-coproduct-span =
      is-equiv-comp
        ( λ (x , (y₁ , y₂) , (K₁ , K₂)) → ((x , y₁ , K₁) , (y₂ , K₂)))
        ( tot
          ( λ x →
            map-Σ
              ( λ y →
                (x ∘ f ∘ inl ~ pr1 y ∘ g₁) × (x ∘ f ∘ inr ~ pr2 y ∘ g₂))
              ( ev-inl-inr (λ _ → Z))
              ( λ y →
                ev-inl-inr
                  ( λ s → x (f s) ＝ y (map-coproduct g₁ g₂ s)))))
        ( is-equiv-tot-is-fiberwise-equiv
          ( λ x →
            is-equiv-map-Σ
              ( λ y →
                (x ∘ f ∘ inl ~ pr1 y ∘ g₁) × (x ∘ f ∘ inr ~ pr2 y ∘ g₂))
              ( universal-property-coproduct Z)
              ( λ y →
                dependent-universal-property-coproduct
                  ( λ s → x (f s) ＝ y (map-coproduct g₁ g₂ s)))))
        ( is-equiv-is-invertible
          ( λ ((x , y₁ , K₁) , (y₂ , K₂)) → (x , (y₁ , y₂) , (K₁ , K₂)))
          ( refl-htpy)
          ( refl-htpy))
```

### The cocone under the coproduct span is a pushout if and only if the second cocone is a pushout

```agda
module _
  {l1 l2 l3 l4 l5 l6 l7 : Level}
  {X : UU l1} {S₁ : UU l2} {Y₁ : UU l3} {S₂ : UU l4} {Y₂ : UU l5}
  {P : UU l6} {Q : UU l7}
  (f : S₁ + S₂ → X) (g₁ : S₁ → Y₁) (g₂ : S₂ → Y₂)
  (c₁ : cocone (f ∘ inl) g₁ P)
  (c₂ : cocone (horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr) g₂ Q)
  where

  htpy-map-split-cocone-map-cocone-coproduct-span :
    {l : Level} (Z : UU l) →
    ( map-split-cocone-coproduct-span f g₁ g₂ Z) ∘
    ( cocone-map
      ( f)
      ( map-coproduct g₁ g₂)
      ( cocone-coproduct-span f g₁ g₂ c₁ c₂)) ~
    ( map-Σ-map-base
      ( cocone-map (f ∘ inl) g₁ c₁)
      ( extension-cocone-coproduct-span f g₁ g₂ Z)) ∘
    ( cocone-map (horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr) g₂ c₂)
  htpy-map-split-cocone-map-cocone-coproduct-span Z m =
    ap
      ( λ K →
        ( ( ( m) ∘
            ( horizontal-map-cocone-coproduct-span f g₁ g₂ c₁ c₂) ,
            ( m) ∘
            ( vertical-map-cocone-coproduct-span f g₁ g₂ c₁ c₂) ∘
            ( inl) ,
            ( K)) ,
          ( ( m) ∘
            ( vertical-map-cocone
              ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
              ( g₂)
              ( c₂)) ,
            ( m) ·l
            ( coherence-square-cocone
              ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
              ( g₂)
              ( c₂)))))
      ( eq-htpy
        ( λ s →
          inv
            ( ap-comp m
              ( horizontal-map-cocone
                ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
                ( g₂)
                ( c₂))
              ( coherence-square-cocone (f ∘ inl) g₁ c₁ s))))

  abstract
    up-cocone-coproduct-span :
      universal-property-pushout (f ∘ inl) g₁ c₁ →
      universal-property-pushout
        ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
        ( g₂)
        ( c₂) →
      universal-property-pushout
        ( f)
        ( map-coproduct g₁ g₂)
        ( cocone-coproduct-span f g₁ g₂ c₁ c₂)
    up-cocone-coproduct-span up-c₁ up-c₂ Z =
      is-equiv-right-factor
        ( map-split-cocone-coproduct-span f g₁ g₂ Z)
        ( cocone-map
          ( f)
          ( map-coproduct g₁ g₂)
          ( cocone-coproduct-span f g₁ g₂ c₁ c₂))
        ( is-equiv-map-split-cocone-coproduct-span f g₁ g₂ Z)
        ( is-equiv-htpy
          ( ( map-Σ-map-base
              ( cocone-map (f ∘ inl) g₁ c₁)
              ( extension-cocone-coproduct-span f g₁ g₂ Z)) ∘
            ( cocone-map
              ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
              ( g₂)
              ( c₂)))
          ( htpy-map-split-cocone-map-cocone-coproduct-span Z)
          ( is-equiv-comp
            ( map-Σ-map-base
              ( cocone-map (f ∘ inl) g₁ c₁)
              ( extension-cocone-coproduct-span f g₁ g₂ Z))
            ( cocone-map
              ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
              ( g₂)
              ( c₂))
            ( up-c₂ Z)
            ( is-equiv-map-Σ-map-base
              ( cocone-map (f ∘ inl) g₁ c₁)
              ( extension-cocone-coproduct-span f g₁ g₂ Z)
              ( up-c₁ Z))))

    up-right-summand-cocone-coproduct-span :
      universal-property-pushout (f ∘ inl) g₁ c₁ →
      universal-property-pushout
        ( f)
        ( map-coproduct g₁ g₂)
        ( cocone-coproduct-span f g₁ g₂ c₁ c₂) →
      universal-property-pushout
        ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
        ( g₂)
        ( c₂)
    up-right-summand-cocone-coproduct-span up-c₁ up-c Z =
      is-equiv-right-factor
        ( map-Σ-map-base
          ( cocone-map (f ∘ inl) g₁ c₁)
          ( extension-cocone-coproduct-span f g₁ g₂ Z))
        ( cocone-map
          ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
          ( g₂)
          ( c₂))
        ( is-equiv-map-Σ-map-base
          ( cocone-map (f ∘ inl) g₁ c₁)
          ( extension-cocone-coproduct-span f g₁ g₂ Z)
          ( up-c₁ Z))
        ( is-equiv-htpy'
          ( ( map-split-cocone-coproduct-span f g₁ g₂ Z) ∘
            ( cocone-map
              ( f)
              ( map-coproduct g₁ g₂)
              ( cocone-coproduct-span f g₁ g₂ c₁ c₂)))
          ( htpy-map-split-cocone-map-cocone-coproduct-span Z)
          ( is-equiv-comp
            ( map-split-cocone-coproduct-span f g₁ g₂ Z)
            ( cocone-map
              ( f)
              ( map-coproduct g₁ g₂)
              ( cocone-coproduct-span f g₁ g₂ c₁ c₂))
            ( up-c Z)
            ( is-equiv-map-split-cocone-coproduct-span f g₁ g₂ Z)))
```

### Every cocone under the coproduct span is obtained from a unique cocone under the second span

```agda
module _
  {l1 l2 l3 l4 l5 l6 l7 : Level}
  {X : UU l1} {S₁ : UU l2} {Y₁ : UU l3} {S₂ : UU l4} {Y₂ : UU l5}
  {P : UU l6}
  (f : S₁ + S₂ → X) (g₁ : S₁ → Y₁) (g₂ : S₂ → Y₂)
  (c₁ : cocone (f ∘ inl) g₁ P)
  (up-c₁ : universal-property-pushout (f ∘ inl) g₁ c₁)
  (Q : UU l7)
  where

  abstract
    is-equiv-cocone-coproduct-span :
      is-equiv (cocone-coproduct-span {Q = Q} f g₁ g₂ c₁)
    is-equiv-cocone-coproduct-span =
      is-equiv-right-factor
        ( map-split-cocone-coproduct-span f g₁ g₂ Q)
        ( cocone-coproduct-span f g₁ g₂ c₁)
        ( is-equiv-map-split-cocone-coproduct-span f g₁ g₂ Q)
        ( is-equiv-comp
          ( map-Σ-map-base
            ( cocone-map (f ∘ inl) g₁ c₁)
            ( extension-cocone-coproduct-span f g₁ g₂ Q))
          ( λ (k , y₂ , K) → (k , (y₂ , K)))
          ( is-equiv-is-invertible
            ( λ (k , (y₂ , K)) → (k , y₂ , K))
            ( refl-htpy)
            ( refl-htpy))
          ( is-equiv-map-Σ-map-base
            ( cocone-map (f ∘ inl) g₁ c₁)
            ( extension-cocone-coproduct-span f g₁ g₂ Q)
            ( up-c₁ Q)))

  module _
    (c : cocone f (map-coproduct g₁ g₂) Q)
    where

    right-summand-cocone-coproduct-span :
      cocone (horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr) g₂ Q
    right-summand-cocone-coproduct-span =
      map-inv-is-equiv is-equiv-cocone-coproduct-span c

    eq-cocone-coproduct-span-right-summand-cocone-coproduct-span :
      cocone-coproduct-span f g₁ g₂ c₁ right-summand-cocone-coproduct-span ＝ c
    eq-cocone-coproduct-span-right-summand-cocone-coproduct-span =
      is-section-map-inv-is-equiv is-equiv-cocone-coproduct-span c

    htpy-vertical-map-right-summand-cocone-coproduct-span :
      vertical-map-cocone
        ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
        ( g₂)
        ( right-summand-cocone-coproduct-span) ~
      vertical-map-cocone f (map-coproduct g₁ g₂) c ∘ inr
    htpy-vertical-map-right-summand-cocone-coproduct-span =
      htpy-eq
        ( ap
          ( λ d → vertical-map-cocone f (map-coproduct g₁ g₂) d ∘ inr)
          ( eq-cocone-coproduct-span-right-summand-cocone-coproduct-span))

    up-right-summand-cocone-coproduct-span-eq :
      (c₂ : cocone (horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr) g₂ Q) →
      cocone-coproduct-span f g₁ g₂ c₁ c₂ ＝ c →
      universal-property-pushout f (map-coproduct g₁ g₂) c →
      universal-property-pushout
        ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
        ( g₂)
        ( c₂)
    up-right-summand-cocone-coproduct-span-eq c₂ refl =
      up-right-summand-cocone-coproduct-span f g₁ g₂ c₁ c₂ up-c₁

    up-right-summand-cocone-coproduct-span' :
      universal-property-pushout f (map-coproduct g₁ g₂) c →
      universal-property-pushout
        ( horizontal-map-cocone (f ∘ inl) g₁ c₁ ∘ f ∘ inr)
        ( g₂)
        ( right-summand-cocone-coproduct-span)
    up-right-summand-cocone-coproduct-span' =
      up-right-summand-cocone-coproduct-span-eq
        ( right-summand-cocone-coproduct-span)
        ( eq-cocone-coproduct-span-right-summand-cocone-coproduct-span)
```
