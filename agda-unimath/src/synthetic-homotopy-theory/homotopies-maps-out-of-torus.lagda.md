# Homotopies of maps out of the torus into 1-types

```agda
module synthetic-homotopy-theory.homotopies-maps-out-of-torus where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.homotopies
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.connected-double-covers-circle
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
```

</details>

## Idea

Two maps `F G : 𝕊¹ × 𝕊¹ → Z` into a [1-type](foundation-core.1-types.md) are
[homotopic](foundation-core.homotopies.md) as soon as they have the same
[pair of loops](synthetic-homotopy-theory.maps-out-of-torus.md) `(ω₁ , ω₂)` at
a point `z : Z`. Indeed, the maps `u ↦ F (u , base)` and `u ↦ G (u , base)`
have the same
[free loop](synthetic-homotopy-theory.free-loops-of-maps-out-of-circle.md), so
they are homotopic by a homotopy `h`. For every `u`, the maps `t ↦ F (u , t)`
and `t ↦ G (u , t)` are homotopic as soon as the square

```text
                ap (t ↦ F (u , t)) loop
    F (u , base) -----------------------> F (u , base)
         |                                     |
     h u |                                     | h u
         ∨                                     ∨
    G (u , base) -----------------------> G (u , base)
                ap (t ↦ G (u , t)) loop
```

commutes. This is a [proposition](foundation-core.propositions.md), which
holds at the base point because both maps have the loop `ω₂`.

## Theorem

```agda
module _
  {l : Level} {Z : UU l} (H : is-1-type Z) (F G : 𝕊¹ × 𝕊¹ → Z)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  (EF : Eq-pair-of-loops-map-torus F z ω₁ ω₂)
  (EG : Eq-pair-of-loops-map-torus G z ω₁ ω₂)
  where

  htpy-left-circle-Eq-pair-of-loops-map-torus :
    left-circle-map-torus F ~ left-circle-map-torus G
  htpy-left-circle-Eq-pair-of-loops-map-torus =
    htpy-has-free-loop-map-𝕊¹
      ( left-circle-map-torus F)
      ( left-circle-map-torus G)
      ( z , ω₁)
      ( pr1 EF , pr1 (pr2 EF))
      ( pr1 EG , pr1 (pr2 EG))

  abstract
    coherence-square-htpy-left-circle-Eq-pair-of-loops-map-torus :
      (u : 𝕊¹) →
      ap (λ t → F (u , t)) loop-𝕊¹ ∙
      htpy-left-circle-Eq-pair-of-loops-map-torus u ＝
      htpy-left-circle-Eq-pair-of-loops-map-torus u ∙
      ap (λ t → G (u , t)) loop-𝕊¹
    coherence-square-htpy-left-circle-Eq-pair-of-loops-map-torus =
      apply-dependent-universal-property-is-0-connected
        ( base-𝕊¹)
        ( is-0-connected-𝕊¹)
        ( λ u →
          Id-Prop
            ( ( F (u , base-𝕊¹) ＝ G (u , base-𝕊¹)) ,
              ( H (F (u , base-𝕊¹)) (G (u , base-𝕊¹))))
            ( ap (λ t → F (u , t)) loop-𝕊¹ ∙
              htpy-left-circle-Eq-pair-of-loops-map-torus u)
            ( htpy-left-circle-Eq-pair-of-loops-map-torus u ∙
              ap (λ t → G (u , t)) loop-𝕊¹))
        ( inv-tr
          ( λ p →
            ap (right-circle-map-torus F) loop-𝕊¹ ∙ p ＝
            p ∙ ap (right-circle-map-torus G) loop-𝕊¹)
          ( compute-base-htpy-has-free-loop-map-𝕊¹
            ( left-circle-map-torus F)
            ( left-circle-map-torus G)
            ( z , ω₁)
            ( pr1 EF , pr1 (pr2 EF))
            ( pr1 EG , pr1 (pr2 EG)))
          ( concat-inv-coherence-square-Id
            ( ap (right-circle-map-torus F) loop-𝕊¹)
            ( ap (right-circle-map-torus G) loop-𝕊¹)
            ( pr1 EF)
            ( pr1 EG)
            ( ω₂)
            ( pr2 (pr2 EF))
            ( pr2 (pr2 EG))))

  htpy-Eq-pair-of-loops-map-torus : F ~ G
  htpy-Eq-pair-of-loops-map-torus (u , t) =
    map-inv-equiv
      ( equiv-Eq-free-loop-htpy-𝕊¹ (λ t' → F (u , t')) (λ t' → G (u , t')))
      ( htpy-left-circle-Eq-pair-of-loops-map-torus u ,
        coherence-square-htpy-left-circle-Eq-pair-of-loops-map-torus u)
      ( t)
```

### The pair of loops of a null-homotopic map out of the torus is trivial

```agda
module _
  {l : Level} {Z : UU l} (F : 𝕊¹ × 𝕊¹ → Z)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  (E : Eq-pair-of-loops-map-torus F z ω₁ ω₂)
  (N : is-null-homotopic-map F)
  where

  is-refl-left-loop-is-null-homotopic-map-torus : ω₁ ＝ refl
  is-refl-left-loop-is-null-homotopic-map-torus =
    map-equiv
      ( equiv-eq-refl-coherence-square-Id
        ( pr1 E)
        ( ap (left-circle-map-torus F) loop-𝕊¹)
        ( ω₁)
        ( pr1 (pr2 E)))
      ( is-refl-ap-loop-is-null-homotopic-map
        ( is-null-homotopic-map-left-comp (λ u → (u , base-𝕊¹)) N)
        ( loop-𝕊¹))

  is-refl-right-loop-is-null-homotopic-map-torus : ω₂ ＝ refl
  is-refl-right-loop-is-null-homotopic-map-torus =
    map-equiv
      ( equiv-eq-refl-coherence-square-Id
        ( pr1 E)
        ( ap (right-circle-map-torus F) loop-𝕊¹)
        ( ω₂)
        ( pr2 (pr2 E)))
      ( is-refl-ap-loop-is-null-homotopic-map
        ( is-null-homotopic-map-left-comp (λ t → (base-𝕊¹ , t)) N)
        ( loop-𝕊¹))
```
