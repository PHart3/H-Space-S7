# Homotopies of maps out of the circle

```agda
module synthetic-homotopy-theory.homotopies-maps-out-of-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.homotopy-induction
open import foundation.identity-types
open import foundation.torsorial-type-families
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

A [homotopy](foundation-core.homotopies.md) `H : f ~ g` between two maps
`f g : 𝕊¹ → X` out of the [circle](synthetic-homotopy-theory.circle.md) is
equivalently an identification `p : f base ＝ g base` such that the square

```text
             ap f loop
    f base ----------> f base
      |                  |
    p |                  | p
      ∨                  ∨
    g base ----------> g base
             ap g loop
```

commutes. In other words, it is an
[identification of free loops](synthetic-homotopy-theory.free-loops.md).

## Definitions

### The identification of free loops of a homotopy of maps out of the circle

```agda
module _
  {l : Level} {X : UU l} (f g : 𝕊¹ → X)
  where

  Eq-free-loop-htpy-𝕊¹ :
    f ~ g →
    Eq-free-loop
      ( ev-free-loop free-loop-𝕊¹ X f)
      ( ev-free-loop free-loop-𝕊¹ X g)
  pr1 (Eq-free-loop-htpy-𝕊¹ H) = H base-𝕊¹
  pr2 (Eq-free-loop-htpy-𝕊¹ H) = inv (nat-htpy H loop-𝕊¹)
```

## Properties

### Homotopies of maps out of the circle are identifications of free loops

```agda
module _
  {l : Level} {X : UU l} (f : 𝕊¹ → X)
  where

  abstract
    is-torsorial-Eq-free-loop-ev-free-loop-𝕊¹ :
      is-torsorial
        ( λ (g : 𝕊¹ → X) →
          Eq-free-loop
            ( ev-free-loop free-loop-𝕊¹ X f)
            ( ev-free-loop free-loop-𝕊¹ X g))
    is-torsorial-Eq-free-loop-ev-free-loop-𝕊¹ =
      is-contr-equiv
        ( Σ (free-loop X) (Eq-free-loop (ev-free-loop free-loop-𝕊¹ X f)))
        ( equiv-Σ-equiv-base
          ( Eq-free-loop (ev-free-loop free-loop-𝕊¹ X f))
          ( ev-free-loop free-loop-𝕊¹ X , universal-property-𝕊¹ X))
        ( is-torsorial-Eq-free-loop (ev-free-loop free-loop-𝕊¹ X f))

    is-equiv-Eq-free-loop-htpy-𝕊¹ :
      (g : 𝕊¹ → X) → is-equiv (Eq-free-loop-htpy-𝕊¹ f g)
    is-equiv-Eq-free-loop-htpy-𝕊¹ =
      is-fiberwise-equiv-is-equiv-tot
        ( is-equiv-is-contr
          ( tot (Eq-free-loop-htpy-𝕊¹ f))
          ( is-torsorial-htpy f)
          ( is-torsorial-Eq-free-loop-ev-free-loop-𝕊¹))

  equiv-Eq-free-loop-htpy-𝕊¹ :
    (g : 𝕊¹ → X) →
    (f ~ g) ≃
    Eq-free-loop
      ( ev-free-loop free-loop-𝕊¹ X f)
      ( ev-free-loop free-loop-𝕊¹ X g)
  equiv-Eq-free-loop-htpy-𝕊¹ g =
    ( Eq-free-loop-htpy-𝕊¹ f g , is-equiv-Eq-free-loop-htpy-𝕊¹ g)
```

### Pointed maps out of the circle that agree on the loop are homotopic

```agda
module _
  {l : Level} {X : UU l}
  where

  coherence-square-eq-tr-type-Ω :
    {x y w : X} (u : x ＝ x) (v : y ＝ y) (a : x ＝ w) (c : y ＝ w) →
    tr-type-Ω a u ＝ tr-type-Ω c v → u ∙ (a ∙ inv c) ＝ (a ∙ inv c) ∙ v
  coherence-square-eq-tr-type-Ω u v refl refl α = right-unit ∙ α

module _
  {l : Level} {X : Pointed-Type l} (f g : 𝕊¹-Pointed-Type →∗ X)
  where

  htpy-eq-map-Ω-loop-𝕊¹ :
    map-Ω f loop-𝕊¹ ＝ map-Ω g loop-𝕊¹ → map-pointed-map f ~ map-pointed-map g
  htpy-eq-map-Ω-loop-𝕊¹ α =
    map-inv-equiv
      ( equiv-Eq-free-loop-htpy-𝕊¹ (map-pointed-map f) (map-pointed-map g))
      ( ( preserves-point-pointed-map f ∙ inv (preserves-point-pointed-map g)) ,
        ( coherence-square-eq-tr-type-Ω
          ( ap (map-pointed-map f) loop-𝕊¹)
          ( ap (map-pointed-map g) loop-𝕊¹)
          ( preserves-point-pointed-map f)
          ( preserves-point-pointed-map g)
          ( α)))
```
