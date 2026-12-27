# Null-homotopic maps out of pushouts

```agda
module synthetic-homotopy-theory.null-homotopic-maps-out-of-pushouts where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.connected-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.dependent-universal-property-pushouts
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a [pushout](synthetic-homotopy-theory.universal-property-pushouts.md)
square

```text
        g
    S -----> B
    |        |
  f |        | j
    ∨      ⌜ ∨
    A -----> X
        i
```

and a map `φ : X → D`. Homotopies `K : φ ∘ i ~ const d` and
`L : φ ∘ j ~ const d` such that `K (f s) ＝ ap φ (H s) ∙ L (g s)` for every
`s : S` determine a homotopy `φ ~ const d`. This gives two criteria for `φ` to
be [null-homotopic](foundation.null-homotopic-maps.md):

- If `f` is a `k`-[connected map](foundation.connected-maps.md) and `D` is
  `(k+1)`-[truncated](foundation-core.truncated-types.md), then `φ` is
  null-homotopic as soon as `φ ∘ j` is. Indeed, the type of `K a` is
  `k`-truncated for every `a : A`, so `K` can be defined on the elements `f s`
  by the equation above.
- If `S` is a [0-connected type](foundation.0-connected-types.md) with an
  element `s₀` and `D` is a [1-type](foundation-core.1-types.md), then `φ` is
  null-homotopic as soon as `φ ∘ i` and `φ ∘ j` are. Indeed, the equation
  above is a [proposition](foundation-core.propositions.md), and it holds at
  `s₀` after `L` is concatenated with a suitable identification.

## Properties

### Null-homotopies of maps out of pushouts

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  {D : UU l5} (φ : X → D) (d : D)
  where

  compute-tr-eq-value-map :
    {x x' : X} (p : x ＝ x') (u : φ x ＝ d) (v : φ x' ＝ d) →
    u ＝ ap φ p ∙ v → tr (λ y → φ y ＝ d) p u ＝ v
  compute-tr-eq-value-map refl u .u refl = refl

  htpy-const-map-cocone :
    (K : (a : A) → φ (horizontal-map-cocone f g c a) ＝ d)
    (L : (b : B) → φ (vertical-map-cocone f g c b) ＝ d) →
    ( (s : S) →
      K (f s) ＝ ap φ (coherence-square-cocone f g c s) ∙ L (g s)) →
    (x : X) → φ x ＝ d
  htpy-const-map-cocone K L M =
    map-inv-is-equiv
      ( dependent-universal-property-universal-property-pushout f g c
        ( up-c)
        ( λ x → φ x ＝ d))
      ( K ,
        L ,
        λ s →
        compute-tr-eq-value-map
          ( coherence-square-cocone f g c s)
          ( K (f s))
          ( L (g s))
          ( M s))
```

### Maps out of pushouts of connected maps

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  (k : 𝕋) (F : is-connected-map k f)
  {D : UU l5} (T : is-trunc (succ-𝕋 k) D) (φ : X → D)
  where

  is-null-homotopic-map-cocone-is-connected-left-map :
    is-null-homotopic-map (φ ∘ vertical-map-cocone f g c) →
    is-null-homotopic-map φ
  pr1 (is-null-homotopic-map-cocone-is-connected-left-map (d , L)) = d
  pr2 (is-null-homotopic-map-cocone-is-connected-left-map (d , L)) =
    htpy-const-map-cocone f g c up-c φ d
      ( ind-is-connected-map F
        ( λ a →
          Id-Truncated-Type (D , T) (φ (horizontal-map-cocone f g c a)) d)
        ( λ s → ap φ (coherence-square-cocone f g c s) ∙ L (g s)))
      ( L)
      ( compute-ind-is-connected-map F
        ( λ a →
          Id-Truncated-Type (D , T) (φ (horizontal-map-cocone f g c a)) d)
        ( λ s → ap φ (coherence-square-cocone f g c s) ∙ L (g s)))
```

### Maps out of pushouts of 0-connected types into 1-types

```agda
module _
  {l : Level} {D : UU l}
  where

  coherence-concat-inv-concat-Id :
    {x y z w : D} (u : x ＝ w) (h : x ＝ y) (v : y ＝ z) →
    u ＝ h ∙ (v ∙ (inv v ∙ (inv h ∙ u)))
  coherence-concat-inv-concat-Id u refl refl = refl

module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  (s₀ : S) (C : is-0-connected S)
  {D : UU l5} (T : is-1-type D) (φ : X → D)
  where

  is-null-homotopic-map-cocone-is-0-connected :
    is-null-homotopic-map (φ ∘ horizontal-map-cocone f g c) →
    is-null-homotopic-map (φ ∘ vertical-map-cocone f g c) →
    is-null-homotopic-map φ
  pr1 (is-null-homotopic-map-cocone-is-0-connected (d , K) (d' , L)) = d
  pr2 (is-null-homotopic-map-cocone-is-0-connected (d , K) (d' , L)) =
    htpy-const-map-cocone f g c up-c φ d
      ( K)
      ( λ b → L b ∙ ω)
      ( apply-dependent-universal-property-is-0-connected s₀ C
        ( λ s →
          Id-Prop
            ( ( φ (horizontal-map-cocone f g c (f s)) ＝ d) ,
              ( T (φ (horizontal-map-cocone f g c (f s))) d))
            ( K (f s))
            ( ap φ (coherence-square-cocone f g c s) ∙ (L (g s) ∙ ω)))
        ( coherence-concat-inv-concat-Id
          ( K (f s₀))
          ( ap φ (coherence-square-cocone f g c s₀))
          ( L (g s₀))))
    where
    ω : d' ＝ d
    ω =
      ( inv (L (g s₀))) ∙
      ( inv (ap φ (coherence-square-cocone f g c s₀)) ∙ K (f s₀))
```
