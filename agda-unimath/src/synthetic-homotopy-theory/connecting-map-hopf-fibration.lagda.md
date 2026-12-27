# The connecting map of the Hopf fibration

```agda
module synthetic-homotopy-theory.connecting-map-hopf-fibration where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.identity-types
open import foundation.propositional-truncations

open import structured-types.pointed-maps

open import synthetic-homotopy-theory.0-connected-double-loop-spaces-families-of-circles
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.connecting-maps-loop-spaces-dependent-pair-types
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.hopf-fibration
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

The
[connecting map](synthetic-homotopy-theory.connecting-maps-loop-spaces-dependent-pair-types.md)
of the [Hopf fibration](synthetic-homotopy-theory.hopf-fibration.md) is a
[pointed map](structured-types.pointed-maps.md)

```text
  ∂ : Ω S² →∗ 𝕊¹
```

from the [loop space](synthetic-homotopy-theory.loop-spaces.md) of the
[2-sphere](synthetic-homotopy-theory.spheres.md) to the
[circle](synthetic-homotopy-theory.circle.md). The fiber at `refl` of its action
on loops is the double loop space of the total space of the Hopf fibration,
i.e., of the 3-sphere, which is
[0-connected](foundation.0-connected-types.md). Hence every double loop `α` of
the 2-sphere with `Ω ∂ α ＝ refl` is
[merely equal](foundation.mere-equality.md) to the constant double loop. In
other words, `Ω ∂` induces an injective map from the second homotopy group of
the 2-sphere to the integers.

## Definitions

```agda
point-north-hopf-fibration : hopf-fibration (north-sphere 2)
point-north-hopf-fibration =
  map-inv-equiv compute-north-hopf-fibration base-𝕊¹

connecting-map-hopf-fibration :
  (north-sphere 2 ＝ north-sphere 2) → hopf-fibration (north-sphere 2)
connecting-map-hopf-fibration =
  connecting-map-Ω-Σ
    ( hopf-fibration)
    ( north-sphere 2)
    ( point-north-hopf-fibration)

pointed-map-connecting-map-hopf-fibration :
  Ω (sphere 2 , north-sphere 2) →∗ 𝕊¹-Pointed-Type
pr1 pointed-map-connecting-map-hopf-fibration =
  map-equiv compute-north-hopf-fibration ∘ connecting-map-hopf-fibration
pr2 pointed-map-connecting-map-hopf-fibration =
  is-section-map-inv-equiv compute-north-hopf-fibration base-𝕊¹
```

## Properties

### The double loop space of the total space of the Hopf fibration is 0-connected

```agda
is-0-connected-Ω²-total-space-hopf-fibration :
  is-0-connected
    ( Id
      { A =
        Id
          { A = Σ (sphere 2) hopf-fibration}
          ( north-sphere 2 , point-north-hopf-fibration)
          ( north-sphere 2 , point-north-hopf-fibration)}
      ( refl)
      ( refl))
is-0-connected-Ω²-total-space-hopf-fibration =
  is-connected-eq-is-connected
    ( is-connected-eq-is-connected
      ( is-connected-equiv'
        ( compute-total-space-hopf-fibration)
        ( is-connected-sphere 3)))
```

### Double loops of the 2-sphere in the kernel of the connecting map are merely constant

```agda
is-mere-eq-refl-is-refl-map-Ω-connecting-map-hopf-fibration :
  (α : refl {x = north-sphere 2} ＝ refl) →
  map-Ω pointed-map-connecting-map-hopf-fibration α ＝ refl →
  type-trunc-Prop (α ＝ refl)
is-mere-eq-refl-is-refl-map-Ω-connecting-map-hopf-fibration α r =
  is-mere-eq-refl-is-refl-ap-connecting-map-is-0-connected-Ω²-Σ
    ( hopf-fibration)
    ( north-sphere 2)
    ( point-north-hopf-fibration)
    ( is-0-connected-Ω²-total-space-hopf-fibration)
    ( α)
    ( is-refl-is-refl-tr-ap-equiv
      ( compute-north-hopf-fibration)
      ( is-section-map-inv-equiv compute-north-hopf-fibration base-𝕊¹)
      ( ap connecting-map-hopf-fibration α)
      ( ( ap
          ( tr-type-Ω
            ( is-section-map-inv-equiv compute-north-hopf-fibration base-𝕊¹))
          ( inv
            ( ap-comp
              ( map-equiv compute-north-hopf-fibration)
              ( connecting-map-hopf-fibration)
              ( α)))) ∙
        ( r)))
```
