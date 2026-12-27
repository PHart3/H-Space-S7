# Truncated maps on connected types

```agda
module foundation.truncated-maps-on-connected-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.cones-over-cospan-diagrams
open import foundation.connected-maps
open import foundation.connected-types
open import foundation.equivalences-contractible-types
open import foundation.families-of-equivalences
open import foundation.functoriality-dependent-pair-types
open import foundation.functoriality-fibers-of-maps
open import foundation.propositional-truncations
open import foundation.truncated-types
open import foundation.dependent-pair-types
open import foundation.functoriality-truncation
open import foundation.identity-types
open import foundation.truncations
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.universe-levels

open import foundation-core.contractible-maps
open import foundation-core.subuniverse-of-contractible-types
open import foundation-core.equivalences
open import foundation-core.fibers-of-maps
open import foundation-core.function-types
open import foundation-core.homotopies
open import foundation-core.truncated-maps
open import foundation-core.truncation-levels
```

</details>

## Idea

Let `f : A → B` be a
[`k`-truncated map](foundation-core.truncated-maps.md) on a
[`(k+1)`-connected type](foundation.connected-types.md) `A` with a point `a`.
Then the [fiber](foundation-core.fibers-of-maps.md) of `f` at `b` is the
[`k`-truncation](foundation.truncations.md) of `f a ＝ b`. Indeed, the type
`f a ＝ b` is the total space of the family `(x , p) ↦ (a ＝ x)` over the fiber
of `f` at `b`, and the `k`-truncations of the types `a ＝ x` are contractible.

Consequently, `A` is the fiber of the unit of the `(k+1)`-truncation of `B` at
`f a`: the map `f` is the `(k+1)`-connected cover of `B` at `f a`.

## Properties

### The identity type `f a ＝ b` as a total space over the fiber of `f` at `b`

```agda
module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (f : A → B) (a : A) (b : B)
  where

  map-equiv-total-Id-fiber :
    Σ (fiber f b) (λ t → a ＝ pr1 t) → f a ＝ b
  map-equiv-total-Id-fiber ((x , p) , refl) = p

  map-inv-equiv-total-Id-fiber :
    f a ＝ b → Σ (fiber f b) (λ t → a ＝ pr1 t)
  map-inv-equiv-total-Id-fiber p = ((a , p) , refl)

  is-retraction-map-inv-equiv-total-Id-fiber :
    map-inv-equiv-total-Id-fiber ∘ map-equiv-total-Id-fiber ~ id
  is-retraction-map-inv-equiv-total-Id-fiber ((x , p) , refl) = refl

  equiv-total-Id-fiber :
    Σ (fiber f b) (λ t → a ＝ pr1 t) ≃ (f a ＝ b)
  pr1 equiv-total-Id-fiber = map-equiv-total-Id-fiber
  pr2 equiv-total-Id-fiber =
    is-equiv-is-invertible
      ( map-inv-equiv-total-Id-fiber)
      ( refl-htpy)
      ( is-retraction-map-inv-equiv-total-Id-fiber)
```

### The fibers of a `k`-truncated map on a `(k+1)`-connected type

```agda
module _
  {l1 l2 : Level} (k : 𝕋) {A : UU l1} {B : UU l2} (f : A → B) (a : A)
  (H : is-trunc-map k f) (K : is-connected (succ-𝕋 k) A)
  where

  equiv-trunc-Id-fiber-is-trunc-map-is-connected :
    (b : B) → fiber f b ≃ type-trunc k (f a ＝ b)
  equiv-trunc-Id-fiber-is-trunc-map-is-connected b =
    ( equiv-trunc k (equiv-total-Id-fiber f a b)) ∘e
    ( inv-equiv (equiv-trunc-Σ k)) ∘e
    ( equiv-trunc k
      ( inv-equiv (equiv-pr1 (λ t → is-connected-eq-is-connected K)))) ∘e
    ( equiv-unit-trunc (fiber f b , H b))

  equiv-fiber-unit-trunc-is-trunc-map-is-connected :
    A ≃ fiber (unit-trunc {k = succ-𝕋 k}) (unit-trunc (f a))
  equiv-fiber-unit-trunc-is-trunc-map-is-connected =
    ( equiv-tot
      ( λ b →
        ( equiv-inv (unit-trunc (f a)) (unit-trunc b)) ∘e
        ( effectiveness-trunc k (f a) b) ∘e
        ( equiv-trunc-Id-fiber-is-trunc-map-is-connected b))) ∘e
    ( inv-equiv (equiv-total-fiber f))
```

### A `k`-truncated map between `(k+1)`-connected types is an equivalence

```agda
module _
  {l1 l2 : Level} (k : 𝕋) {A : UU l1} {B : UU l2} (f : A → B)
  (H : is-trunc-map k f)
  (K : is-connected (succ-𝕋 k) A) (L : is-connected (succ-𝕋 k) B)
  where

  abstract
    is-equiv-is-trunc-map-is-connected : is-equiv f
    is-equiv-is-trunc-map-is-connected =
      is-equiv-is-contr-map
        ( λ b →
          apply-universal-property-trunc-Prop
            ( is-inhabited-is-connected K)
            ( is-contr-Prop (fiber f b))
            ( λ a →
              is-contr-equiv
                ( type-trunc k (f a ＝ b))
                ( equiv-trunc-Id-fiber-is-trunc-map-is-connected k f a H K b)
                ( is-connected-eq-is-connected L)))
```

### Squares of connected maps over a truncated map are cartesian

Consider a commuting square

```text
        q
    C -----> B
    |        |
  p |        | g
    ∨        ∨
    A -----> X
        f
```

in which `p` and `g` are `(k+1)`-connected maps, `q` is a `k`-truncated map and
`A` and `X` are `(k+1)`-truncated types. Then the induced maps from the fibers
of `p` to the fibers of `g` are equivalences. Indeed, they are `k`-truncated
maps between `(k+1)`-connected types.

In particular, for a `k`-truncated map `q : C → B` the fibers of the unit of the
`(k+1)`-truncation of `C` are the fibers of the unit of the `(k+1)`-truncation
of `B`.

```agda
module _
  {l1 l2 l3 l4 : Level} (k : 𝕋)
  {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4}
  (f : A → X) (g : B → X) (c : cone f g C)
  (is-trunc-A : is-trunc (succ-𝕋 k) A) (is-trunc-X : is-trunc (succ-𝕋 k) X)
  (H : is-trunc-map k (horizontal-map-cone f g c))
  (K : is-connected-map (succ-𝕋 k) (vertical-map-cone f g c))
  (L : is-connected-map (succ-𝕋 k) g)
  where

  abstract
    is-trunc-map-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone :
      (a : A) → is-trunc-map k (map-fiber-vertical-map-cone f g c a)
    is-trunc-map-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone a =
      is-trunc-map-map-Σ k
        ( λ b → g b ＝ f a)
        ( H)
        ( λ z →
          is-trunc-map-is-trunc-domain-codomain k
            ( is-trunc-A (vertical-map-cone f g c z) a)
            ( is-trunc-X (g (horizontal-map-cone f g c z)) (f a)))

    is-fiberwise-equiv-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone :
      is-fiberwise-equiv (map-fiber-vertical-map-cone f g c)
    is-fiberwise-equiv-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone
      a =
      is-equiv-is-trunc-map-is-connected k
        ( map-fiber-vertical-map-cone f g c a)
        ( is-trunc-map-map-fiber-vertical-map-cone-is-trunc-horizontal-map-cone
          ( a))
        ( K a)
        ( L (f a))
```
