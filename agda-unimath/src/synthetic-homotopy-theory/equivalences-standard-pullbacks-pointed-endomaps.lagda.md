# Equivalences of standard pullbacks of pointed endomaps

```agda
module synthetic-homotopy-theory.equivalences-standard-pullbacks-pointed-endomaps where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-pairs-of-endomaps
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositional-truncations
open import foundation.retractions
open import foundation.standard-pullbacks
open import foundation.universe-levels

open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types
open import structured-types.standard-pullbacks-pointed-maps

open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-standard-pullbacks
```

</details>

## Idea

Let `f`, `g`, `f'`, `g'`, `α` and `β` be
[pointed](structured-types.pointed-maps.md) endomaps of a
[pointed type](structured-types.pointed-types.md) `X`, and consider a map `τ`
of [standard pullbacks](foundation.standard-pullbacks.md) that lies over `α` and
`β`, as in the diagram

```text
  X <----- X ×_X X -----> X
  |           |           |
  | α         | τ         | β
  ∨           ∨           ∨
  X <----- X ×_X X -----> X,
```

where the upper pullback is that of `f` and `g` and the lower pullback is that
of `f'` and `g'`. No condition is imposed on the action of `τ` on the third
component of the standard pullback.

Suppose that both standard pullbacks are
[0-connected](foundation.0-connected-types.md), that the identity types of `X`
are 0-connected, that `Ω f` and `Ω g` form a
[cartesian pair](foundation.cartesian-pairs-of-endomaps.md), that `Ω f'` and
`Ω g'` form a retractive cartesian pair with retraction `r`, and that
`Ω α ∘ Ω g ~ Ω g'` and `Ω β ∘ Ω f ~ Ω f'`. Then `τ` is an
[equivalence](foundation-core.equivalences.md).

Indeed, it suffices to show that `τ` induces an equivalence on
[loop spaces](synthetic-homotopy-theory.loop-spaces.md). The loop space of the
lower pullback is the
[standard pullback of `Ω f'` and `Ω g'`](synthetic-homotopy-theory.loop-spaces-standard-pullbacks.md),
so `(u , v , p) ↦ r (u , v)` is an equivalence from it to `Ω X`. Its composite
with `Ω τ` is `(u , v , p) ↦ r (Ω α u , Ω β v)`, which is an equivalence for the
same reason, since `(u , v) ↦ r (Ω α u , Ω β v)` is a retraction of
`w ↦ (Ω g w , Ω f w)`.

## Theorem

### The map `τ` is an equivalence on loop spaces, for any identification of the base points over the given ones

```agda
module _
  {l : Level} {X : Pointed-Type l} (f g f' g' α β : X →∗ X)
  (τ :
    type-standard-pullback-pointed-map f g →
    type-standard-pullback-pointed-map f' g')
  (h :
    vertical-map-standard-pullback ∘ τ ~
    map-pointed-map α ∘ vertical-map-standard-pullback)
  (h' :
    horizontal-map-standard-pullback ∘ τ ~
    map-pointed-map β ∘ horizontal-map-standard-pullback)
  (K : is-cartesian-pair-endomaps (map-Ω f) (map-Ω g))
  (K' : retractive-cartesian-pair-endomaps (map-Ω f') (map-Ω g'))
  (c : map-Ω α ∘ map-Ω g ~ map-Ω g')
  (c' : map-Ω β ∘ map-Ω f ~ map-Ω f')
  (γ :
    coherence-Eq-standard-pullback
      ( map-pointed-map f')
      ( map-pointed-map g')
      ( τ (point-standard-pullback-pointed-map f g))
      ( point-standard-pullback-pointed-map f' g')
      ( h (point-standard-pullback-pointed-map f g) ∙
        preserves-point-pointed-map α)
      ( h' (point-standard-pullback-pointed-map f g) ∙
        preserves-point-pointed-map β))
  where

  Eq-preserves-point-map-standard-pullback-pointed-endomap :
    Eq-standard-pullback
      ( map-pointed-map f')
      ( map-pointed-map g')
      ( τ (point-standard-pullback-pointed-map f g))
      ( point-standard-pullback-pointed-map f' g')
  Eq-preserves-point-map-standard-pullback-pointed-endomap =
    ( ( h (point-standard-pullback-pointed-map f g) ∙
        preserves-point-pointed-map α) ,
      ( h' (point-standard-pullback-pointed-map f g) ∙
        preserves-point-pointed-map β) ,
      ( γ))

  preserves-point-map-standard-pullback-pointed-endomap :
    τ (point-standard-pullback-pointed-map f g) ＝
    point-standard-pullback-pointed-map f' g'
  preserves-point-map-standard-pullback-pointed-endomap =
    map-inv-is-equiv
      ( is-equiv-Eq-eq-standard-pullback
        ( map-pointed-map f')
        ( map-pointed-map g')
        ( τ (point-standard-pullback-pointed-map f g))
        ( point-standard-pullback-pointed-map f' g'))
      ( Eq-preserves-point-map-standard-pullback-pointed-endomap)

  is-section-preserves-point-map-standard-pullback-pointed-endomap :
    Eq-eq-standard-pullback
      ( map-pointed-map f')
      ( map-pointed-map g')
      ( τ (point-standard-pullback-pointed-map f g))
      ( point-standard-pullback-pointed-map f' g')
      ( preserves-point-map-standard-pullback-pointed-endomap) ＝
    Eq-preserves-point-map-standard-pullback-pointed-endomap
  is-section-preserves-point-map-standard-pullback-pointed-endomap =
    is-section-map-inv-is-equiv
      ( is-equiv-Eq-eq-standard-pullback
        ( map-pointed-map f')
        ( map-pointed-map g')
        ( τ (point-standard-pullback-pointed-map f g))
        ( point-standard-pullback-pointed-map f' g'))
      ( Eq-preserves-point-map-standard-pullback-pointed-endomap)

  pointed-map-standard-pullback-pointed-endomap :
    standard-pullback-pointed-map f g →∗ standard-pullback-pointed-map f' g'
  pr1 pointed-map-standard-pullback-pointed-endomap = τ
  pr2 pointed-map-standard-pullback-pointed-endomap =
    preserves-point-map-standard-pullback-pointed-endomap

  vertical-pointed-htpy-map-standard-pullback-pointed-endomap :
    ( vertical-pointed-map-standard-pullback-pointed-map f' g' ∘∗
      pointed-map-standard-pullback-pointed-endomap) ~∗
    ( α ∘∗ vertical-pointed-map-standard-pullback-pointed-map f g)
  pr1 vertical-pointed-htpy-map-standard-pullback-pointed-endomap = h
  pr2 vertical-pointed-htpy-map-standard-pullback-pointed-endomap =
    ( right-unit) ∙
    ( inv
      ( compute-vertical-map-Eq-eq-standard-pullback
        ( map-pointed-map f')
        ( map-pointed-map g')
        ( τ (point-standard-pullback-pointed-map f g))
        ( point-standard-pullback-pointed-map f' g')
        ( preserves-point-map-standard-pullback-pointed-endomap))) ∙
    ( ap pr1 is-section-preserves-point-map-standard-pullback-pointed-endomap)

  horizontal-pointed-htpy-map-standard-pullback-pointed-endomap :
    ( horizontal-pointed-map-standard-pullback-pointed-map f' g' ∘∗
      pointed-map-standard-pullback-pointed-endomap) ~∗
    ( β ∘∗ horizontal-pointed-map-standard-pullback-pointed-map f g)
  pr1 horizontal-pointed-htpy-map-standard-pullback-pointed-endomap = h'
  pr2 horizontal-pointed-htpy-map-standard-pullback-pointed-endomap =
    ( right-unit) ∙
    ( inv
      ( compute-horizontal-map-Eq-eq-standard-pullback
        ( map-pointed-map f')
        ( map-pointed-map g')
        ( τ (point-standard-pullback-pointed-map f g))
        ( point-standard-pullback-pointed-map f' g')
        ( preserves-point-map-standard-pullback-pointed-endomap))) ∙
    ( ap
      ( pr1 ∘ pr2)
      ( is-section-preserves-point-map-standard-pullback-pointed-endomap))

  compute-vertical-map-Ω-map-standard-pullback-pointed-endomap :
    (ω : type-Ω (standard-pullback-pointed-map f g)) →
    ap
      ( vertical-map-standard-pullback)
      ( map-Ω pointed-map-standard-pullback-pointed-endomap ω) ＝
    map-Ω α (ap vertical-map-standard-pullback ω)
  compute-vertical-map-Ω-map-standard-pullback-pointed-endomap ω =
    ( inv
      ( preserves-comp-map-Ω
        ( vertical-pointed-map-standard-pullback-pointed-map f' g')
        ( pointed-map-standard-pullback-pointed-endomap)
        ( ω))) ∙
    ( htpy-map-Ω
      ( vertical-pointed-map-standard-pullback-pointed-map f' g' ∘∗
        pointed-map-standard-pullback-pointed-endomap)
      ( α ∘∗ vertical-pointed-map-standard-pullback-pointed-map f g)
      ( vertical-pointed-htpy-map-standard-pullback-pointed-endomap)
      ( ω)) ∙
    ( preserves-comp-map-Ω
      ( α)
      ( vertical-pointed-map-standard-pullback-pointed-map f g)
      ( ω))

  compute-horizontal-map-Ω-map-standard-pullback-pointed-endomap :
    (ω : type-Ω (standard-pullback-pointed-map f g)) →
    ap
      ( horizontal-map-standard-pullback)
      ( map-Ω pointed-map-standard-pullback-pointed-endomap ω) ＝
    map-Ω β (ap horizontal-map-standard-pullback ω)
  compute-horizontal-map-Ω-map-standard-pullback-pointed-endomap ω =
    ( inv
      ( preserves-comp-map-Ω
        ( horizontal-pointed-map-standard-pullback-pointed-map f' g')
        ( pointed-map-standard-pullback-pointed-endomap)
        ( ω))) ∙
    ( htpy-map-Ω
      ( horizontal-pointed-map-standard-pullback-pointed-map f' g' ∘∗
        pointed-map-standard-pullback-pointed-endomap)
      ( β ∘∗ horizontal-pointed-map-standard-pullback-pointed-map f g)
      ( horizontal-pointed-htpy-map-standard-pullback-pointed-endomap)
      ( ω)) ∙
    ( preserves-comp-map-Ω
      ( β)
      ( horizontal-pointed-map-standard-pullback-pointed-map f g)
      ( ω))

  retraction-map-pair-map-Ω-standard-pullback-pointed-endomap :
    retraction (map-pair-endomaps (map-Ω f) (map-Ω g))
  pr1 retraction-map-pair-map-Ω-standard-pullback-pointed-endomap (u , v) =
    map-retraction
      ( map-pair-endomaps (map-Ω f') (map-Ω g'))
      ( pr2 K')
      ( map-Ω α u , map-Ω β v)
  pr2 retraction-map-pair-map-Ω-standard-pullback-pointed-endomap w =
    ( ap
      ( map-retraction (map-pair-endomaps (map-Ω f') (map-Ω g')) (pr2 K'))
      ( eq-pair (c w) (c' w))) ∙
    ( is-retraction-map-retraction
      ( map-pair-endomaps (map-Ω f') (map-Ω g'))
      ( pr2 K')
      ( w))

  map-Ω-domain-standard-pullback-pointed-endomap :
    type-Ω (standard-pullback-pointed-map f g) → type-Ω X
  map-Ω-domain-standard-pullback-pointed-endomap =
    ( map-standard-pullback-retraction-map-pair-endomaps
      ( map-Ω f)
      ( map-Ω g)
      ( retraction-map-pair-map-Ω-standard-pullback-pointed-endomap)) ∘
    ( map-Ω-standard-pullback-pointed-map f g)

  is-equiv-map-Ω-domain-standard-pullback-pointed-endomap :
    is-equiv map-Ω-domain-standard-pullback-pointed-endomap
  is-equiv-map-Ω-domain-standard-pullback-pointed-endomap =
    is-equiv-comp _ _
      ( is-equiv-map-Ω-standard-pullback-pointed-map f g)
      ( is-equiv-map-standard-pullback-retraction-map-pair-endomaps
        ( map-Ω f)
        ( map-Ω g)
        ( retraction-map-pair-map-Ω-standard-pullback-pointed-endomap)
        ( K))

  map-Ω-codomain-standard-pullback-pointed-endomap :
    type-Ω (standard-pullback-pointed-map f' g') → type-Ω X
  map-Ω-codomain-standard-pullback-pointed-endomap =
    ( map-standard-pullback-retraction-map-pair-endomaps
      ( map-Ω f')
      ( map-Ω g')
      ( pr2 K')) ∘
    ( map-Ω-standard-pullback-pointed-map f' g')

  is-equiv-map-Ω-codomain-standard-pullback-pointed-endomap :
    is-equiv map-Ω-codomain-standard-pullback-pointed-endomap
  is-equiv-map-Ω-codomain-standard-pullback-pointed-endomap =
    is-equiv-comp _ _
      ( is-equiv-map-Ω-standard-pullback-pointed-map f' g')
      ( is-equiv-map-standard-pullback-retraction-map-pair-endomaps
        ( map-Ω f')
        ( map-Ω g')
        ( pr2 K')
        ( pr1 K'))

  coherence-triangle-map-Ω-standard-pullback-pointed-endomap :
    map-Ω-codomain-standard-pullback-pointed-endomap ∘
    map-Ω pointed-map-standard-pullback-pointed-endomap ~
    map-Ω-domain-standard-pullback-pointed-endomap
  coherence-triangle-map-Ω-standard-pullback-pointed-endomap ω =
    ap
      ( map-retraction (map-pair-endomaps (map-Ω f') (map-Ω g')) (pr2 K'))
      ( eq-pair
        ( ( compute-vertical-map-Ω-standard-pullback-pointed-map f' g'
            ( map-Ω pointed-map-standard-pullback-pointed-endomap ω)) ∙
          ( compute-vertical-map-Ω-map-standard-pullback-pointed-endomap ω) ∙
          ( ap
            ( map-Ω α)
            ( inv
              ( compute-vertical-map-Ω-standard-pullback-pointed-map f g ω))))
        ( ( compute-horizontal-map-Ω-standard-pullback-pointed-map f' g'
            ( map-Ω pointed-map-standard-pullback-pointed-endomap ω)) ∙
          ( compute-horizontal-map-Ω-map-standard-pullback-pointed-endomap ω) ∙
          ( ap
            ( map-Ω β)
            ( inv
              ( compute-horizontal-map-Ω-standard-pullback-pointed-map f g
                ( ω))))))

  is-equiv-map-Ω-map-standard-pullback-pointed-endomap :
    is-equiv (map-Ω pointed-map-standard-pullback-pointed-endomap)
  is-equiv-map-Ω-map-standard-pullback-pointed-endomap =
    is-equiv-right-factor
      ( map-Ω-codomain-standard-pullback-pointed-endomap)
      ( map-Ω pointed-map-standard-pullback-pointed-endomap)
      ( is-equiv-map-Ω-codomain-standard-pullback-pointed-endomap)
      ( is-equiv-htpy
        ( map-Ω-domain-standard-pullback-pointed-endomap)
        ( coherence-triangle-map-Ω-standard-pullback-pointed-endomap)
        ( is-equiv-map-Ω-domain-standard-pullback-pointed-endomap))

  is-equiv-ap-map-standard-pullback-pointed-endomap :
    is-equiv
      ( ap τ
        { point-standard-pullback-pointed-map f g}
        { point-standard-pullback-pointed-map f g})
  is-equiv-ap-map-standard-pullback-pointed-endomap =
    is-equiv-right-factor
      ( tr-type-Ω preserves-point-map-standard-pullback-pointed-endomap)
      ( ap τ)
      ( is-equiv-tr-type-Ω
        ( preserves-point-map-standard-pullback-pointed-endomap))
      ( is-equiv-map-Ω-map-standard-pullback-pointed-endomap)
```

### The map `τ` is an equivalence

```agda
module _
  {l : Level} {X : Pointed-Type l} (f g f' g' α β : X →∗ X)
  (τ :
    type-standard-pullback-pointed-map f g →
    type-standard-pullback-pointed-map f' g')
  (h :
    vertical-map-standard-pullback ∘ τ ~
    map-pointed-map α ∘ vertical-map-standard-pullback)
  (h' :
    horizontal-map-standard-pullback ∘ τ ~
    map-pointed-map β ∘ horizontal-map-standard-pullback)
  (K : is-cartesian-pair-endomaps (map-Ω f) (map-Ω g))
  (K' : retractive-cartesian-pair-endomaps (map-Ω f') (map-Ω g'))
  (c : map-Ω α ∘ map-Ω g ~ map-Ω g')
  (c' : map-Ω β ∘ map-Ω f ~ map-Ω f')
  (H : is-0-connected (type-standard-pullback-pointed-map f g))
  (H' : is-0-connected (type-standard-pullback-pointed-map f' g'))
  (L : (x y : type-Pointed-Type X) → is-0-connected (x ＝ y))
  where

  abstract
    is-equiv-map-standard-pullback-pointed-endomap : is-equiv τ
    is-equiv-map-standard-pullback-pointed-endomap =
      apply-universal-property-trunc-Prop
        ( mere-eq-is-0-connected (L _ _) _ _)
        ( is-equiv-Prop τ)
        ( λ γ →
          is-equiv-is-equiv-ap-is-0-connected τ H H'
            ( point-standard-pullback-pointed-map f g)
            ( is-equiv-ap-map-standard-pullback-pointed-endomap
              f g f' g' α β τ h h' K K' c c' γ))
```
