# The flattening lemma for the circle

```agda
module synthetic-homotopy-theory.flattening-lemma-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-dependent-functions
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

Consider a type family `P` over the
[circle](synthetic-homotopy-theory.circle.md). The
{{#concept "flattening lemma" Disambiguation="circle" Agda=is-equiv-ev-flattening-𝕊¹}}
for the circle states that a map out of the total space `Σ 𝕊¹ P` into a type
`Z` is the same as a map `f : P base → Z` equipped with a
[homotopy](foundation-core.homotopies.md)

```text
  f ~ f ∘ tr P loop.
```

In other words, `Σ 𝕊¹ P` is the
[coequalizer](synthetic-homotopy-theory.coequalizers.md) of the identity map
and the transport along the loop on `P base`.

## Definitions

### Evaluating a map out of the total space of a family over the circle

```agda
module _
  {l1 l2 : Level} (P : 𝕊¹ → UU l1) (Z : UU l2)
  where

  fixed-map-tr-loop-𝕊¹ : UU (l1 ⊔ l2)
  fixed-map-tr-loop-𝕊¹ =
    Σ (P base-𝕊¹ → Z) (λ f → f ~ f ∘ tr P loop-𝕊¹)

  ev-flattening-𝕊¹ : (Σ 𝕊¹ P → Z) → fixed-map-tr-loop-𝕊¹
  pr1 (ev-flattening-𝕊¹ k) v = k (base-𝕊¹ , v)
  pr2 (ev-flattening-𝕊¹ k) v = ap k (eq-pair-Σ loop-𝕊¹ refl)
```

## Properties

### Dependent identifications in families of function types out of a type family

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} (P : A → UU l2) (Z : UU l3)
  where

  htpy-tr-eq-tr-function-type :
    {a a' : A} (p : a ＝ a') (f : P a → Z) (f' : P a' → Z) →
    tr (λ t → P t → Z) p f ＝ f' → f ~ f' ∘ tr P p
  htpy-tr-eq-tr-function-type refl f f' = htpy-eq

  is-equiv-htpy-tr-eq-tr-function-type :
    {a a' : A} (p : a ＝ a') (f : P a → Z) (f' : P a' → Z) →
    is-equiv (htpy-tr-eq-tr-function-type p f f')
  is-equiv-htpy-tr-eq-tr-function-type refl f f' = funext f f'

  compute-htpy-tr-eq-tr-function-type-apd :
    (h : (t : A) → P t → Z) {a a' : A} (p : a ＝ a') (v : P a) →
    htpy-tr-eq-tr-function-type p (h a) (h a') (apd h p) v ＝
    ap (ind-Σ h) (eq-pair-Σ p refl)
  compute-htpy-tr-eq-tr-function-type-apd h refl v = refl
```

### The flattening lemma for the circle

```agda
module _
  {l1 l2 : Level} (P : 𝕊¹ → UU l1) (Z : UU l2)
  where

  htpy-ev-flattening-𝕊¹ :
    ( ( tot
        ( λ f →
          htpy-tr-eq-tr-function-type P Z loop-𝕊¹ f f)) ∘
      ( ev-free-loop-Π free-loop-𝕊¹ (λ t → P t → Z)) ∘
      ( ev-pair)) ~
    ev-flattening-𝕊¹ P Z
  htpy-ev-flattening-𝕊¹ k =
    eq-pair-eq-fiber
      ( eq-htpy
        ( compute-htpy-tr-eq-tr-function-type-apd P Z (ev-pair k) loop-𝕊¹))

  abstract
    is-equiv-ev-flattening-𝕊¹ : is-equiv (ev-flattening-𝕊¹ P Z)
    is-equiv-ev-flattening-𝕊¹ =
      is-equiv-htpy' _
        ( htpy-ev-flattening-𝕊¹)
        ( is-equiv-comp _ _
          ( is-equiv-ev-pair)
          ( is-equiv-comp _ _
            ( dependent-universal-property-𝕊¹ (λ t → P t → Z))
            ( is-equiv-tot-is-fiberwise-equiv
              ( λ f →
                is-equiv-htpy-tr-eq-tr-function-type P Z loop-𝕊¹ f f))))
```
