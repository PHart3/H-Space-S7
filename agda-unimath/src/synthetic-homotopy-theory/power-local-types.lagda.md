# Power-local types

```agda
module synthetic-homotopy-theory.power-local-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.cones-over-cospan-diagrams
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.embeddings
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.morphisms-arrows
open import foundation.precomposition-functions
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.pullbacks
open import foundation.retractions
open import foundation.sections
open import foundation.surjective-maps
open import foundation.transport-along-identifications
open import foundation.unit-type
open import foundation.universe-levels

open import orthogonal-factorization-systems.orthogonal-maps
open import orthogonal-factorization-systems.types-local-at-maps

open import structured-types.pointed-types

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.iterated-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-unital-pointed-multiplications
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

Let `m` be a [natural number](elementary-number-theory.natural-numbers.md). A
type `Z` is
{{#concept "`m`-power-local" Disambiguation="type" Agda=is-power-local}}, or
`m`-local for short, if for every `z : Z` the
[power map](synthetic-homotopy-theory.powers-of-loops.md) `q ↦ qᵐ` is an
[equivalence](foundation-core.equivalences.md) on the
[loop space](synthetic-homotopy-theory.loop-spaces.md) of `Z` at `z`.

Equivalently, `Z` is
[local](orthogonal-factorization-systems.types-local-at-maps.md) at the
[power map](synthetic-homotopy-theory.power-maps-circle.md) `z ↦ zᵐ` of the
[circle](synthetic-homotopy-theory.circle.md). Indeed, a map `𝕊¹ → Z` is a
[free loop](synthetic-homotopy-theory.free-loops.md) `(z , q)` in `Z`, and
precomposition by the power map of the circle sends it to the free loop
`(z , qᵐ)`. It follows that `m`-local types are closed under dependent
products, pullbacks and equivalences.

## Definitions

### Power-local types

```agda
module _
  (m : ℕ) {l : Level} (Z : UU l)
  where

  is-power-local-Prop : Prop l
  is-power-local-Prop =
    Π-Prop Z (λ z → is-equiv-Prop (power-nat-Ω m (Z , z)))

  is-power-local : UU l
  is-power-local = type-Prop is-power-local-Prop
```

## Properties

### A type is power-local if and only if it is local at a map of the circle that sends the loop to its power

```agda
module _
  (m : ℕ) (d : 𝕊¹ → 𝕊¹) (p : d base-𝕊¹ ＝ base-𝕊¹)
  (s : ap d loop-𝕊¹ ∙ p ＝ p ∙ power-nat-Ω m 𝕊¹-Pointed-Type loop-𝕊¹)
  {l : Level} (Z : UU l)
  where

  power-free-loop : free-loop Z → free-loop Z
  power-free-loop = tot (λ z → power-nat-Ω m (Z , z))

  Eq-coherence-square-ev-free-loop-precomp-power-free-loop :
    (f : 𝕊¹ → Z) →
    Eq-free-loop
      ( ev-free-loop free-loop-𝕊¹ Z (f ∘ d))
      ( power-free-loop (ev-free-loop free-loop-𝕊¹ Z f))
  pr1 (Eq-coherence-square-ev-free-loop-precomp-power-free-loop f) = ap f p
  pr2 (Eq-coherence-square-ev-free-loop-precomp-power-free-loop f) =
    ( map-coherence-square-ap-Id f loop-𝕊¹ p p
      ( power-nat-Ω m 𝕊¹-Pointed-Type loop-𝕊¹)
      ( s)) ∙
    ( ap (ap f p ∙_) (map-power-nat-Ω m (f , refl) loop-𝕊¹))

  coherence-square-ev-free-loop-precomp-power-free-loop :
    ev-free-loop free-loop-𝕊¹ Z ∘ precomp d Z ~
    power-free-loop ∘ ev-free-loop free-loop-𝕊¹ Z
  coherence-square-ev-free-loop-precomp-power-free-loop f =
    map-inv-is-equiv
      ( is-equiv-Eq-eq-free-loop
        ( ev-free-loop free-loop-𝕊¹ Z (f ∘ d))
        ( power-free-loop (ev-free-loop free-loop-𝕊¹ Z f)))
      ( Eq-coherence-square-ev-free-loop-precomp-power-free-loop f)

  is-power-local-is-local-map-𝕊¹ : is-local d Z → is-power-local m Z
  is-power-local-is-local-map-𝕊¹ H =
    is-fiberwise-equiv-is-equiv-tot
      ( is-equiv-left-factor
        ( power-free-loop)
        ( ev-free-loop free-loop-𝕊¹ Z)
        ( is-equiv-htpy'
          ( ev-free-loop free-loop-𝕊¹ Z ∘ precomp d Z)
          ( coherence-square-ev-free-loop-precomp-power-free-loop)
          ( is-equiv-comp
            ( ev-free-loop free-loop-𝕊¹ Z)
            ( precomp d Z)
            ( H)
            ( universal-property-𝕊¹ Z)))
        ( universal-property-𝕊¹ Z))

  is-local-map-𝕊¹-is-power-local : is-power-local m Z → is-local d Z
  is-local-map-𝕊¹-is-power-local H =
    is-equiv-right-factor
      ( ev-free-loop free-loop-𝕊¹ Z)
      ( precomp d Z)
      ( universal-property-𝕊¹ Z)
      ( is-equiv-htpy
        ( power-free-loop ∘ ev-free-loop free-loop-𝕊¹ Z)
        ( coherence-square-ev-free-loop-precomp-power-free-loop)
        ( is-equiv-comp
          ( power-free-loop)
          ( ev-free-loop free-loop-𝕊¹ Z)
          ( universal-property-𝕊¹ Z)
          ( is-equiv-tot-is-fiberwise-equiv H)))
```

### A type is power-local if and only if it is local at the power map of the circle

```agda
module _
  (m : ℕ) {l : Level} (Z : UU l)
  where

  compute-loop-power-nat-𝕊¹ :
    ap (power-int-𝕊¹ (int-ℕ m)) loop-𝕊¹ ∙
    compute-base-power-int-𝕊¹ (int-ℕ m) ＝
    compute-base-power-int-𝕊¹ (int-ℕ m) ∙
    power-nat-Ω m 𝕊¹-Pointed-Type loop-𝕊¹
  compute-loop-power-nat-𝕊¹ =
    ( compute-loop-power-int-𝕊¹ (int-ℕ m)) ∙
    ( ap
      ( compute-base-power-int-𝕊¹ (int-ℕ m) ∙_)
      ( compute-power-int-ℕ-Ω m 𝕊¹-Pointed-Type loop-𝕊¹))

  is-power-local-is-local-power-𝕊¹ :
    is-local (power-int-𝕊¹ (int-ℕ m)) Z → is-power-local m Z
  is-power-local-is-local-power-𝕊¹ =
    is-power-local-is-local-map-𝕊¹ m
      ( power-int-𝕊¹ (int-ℕ m))
      ( compute-base-power-int-𝕊¹ (int-ℕ m))
      ( compute-loop-power-nat-𝕊¹)
      ( Z)

  is-local-power-𝕊¹-is-power-local :
    is-power-local m Z → is-local (power-int-𝕊¹ (int-ℕ m)) Z
  is-local-power-𝕊¹-is-power-local =
    is-local-map-𝕊¹-is-power-local m
      ( power-int-𝕊¹ (int-ℕ m))
      ( compute-base-power-int-𝕊¹ (int-ℕ m))
      ( compute-loop-power-nat-𝕊¹)
      ( Z)
```

### Power-local types are closed under equivalences

```agda
module _
  (m : ℕ) {l1 l2 : Level} {A : UU l1} {B : UU l2}
  where

  is-power-local-equiv : A ≃ B → is-power-local m B → is-power-local m A
  is-power-local-equiv e H =
    is-power-local-is-local-power-𝕊¹ m A
      ( is-local-equiv
        ( power-int-𝕊¹ (int-ℕ m))
        ( e)
        ( is-local-power-𝕊¹-is-power-local m B H))
```

### Power-local types are closed under dependent products

```agda
module _
  (m : ℕ) {l1 l2 : Level} {A : UU l1} (B : A → UU l2)
  where

  is-power-local-Π :
    ((a : A) → is-power-local m (B a)) → is-power-local m ((a : A) → B a)
  is-power-local-Π H =
    is-power-local-is-local-power-𝕊¹ m ((a : A) → B a)
      ( distributive-Π-is-local
        ( power-int-𝕊¹ (int-ℕ m))
        ( B)
        ( λ a → is-local-power-𝕊¹-is-power-local m (B a) (H a)))

is-power-local-function-type :
  (m : ℕ) {l1 l2 : Level} (A : UU l1) {B : UU l2} →
  is-power-local m B → is-power-local m (A → B)
is-power-local-function-type m A {B} H = is-power-local-Π m (λ _ → B) (λ _ → H)
```

### Power-local types are closed under pullbacks

```agda
module _
  (m : ℕ) {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4}
  (f : A → C) (g : B → C) (c : cone f g X) (is-pullback-c : is-pullback f g c)
  where

  is-power-local-is-pullback :
    is-power-local m A → is-power-local m B → is-power-local m C →
    is-power-local m X
  is-power-local-is-pullback HA HB HC =
    is-power-local-is-local-power-𝕊¹ m X
      ( is-local-domain-is-orthogonal-pullback-condition-is-local-codomain
        ( power-int-𝕊¹ (int-ℕ m))
        ( vertical-map-cone f g c)
        ( is-local-power-𝕊¹-is-power-local m A HA)
        ( is-orthogonal-pullback-condition-right-base-change
          ( power-int-𝕊¹ (int-ℕ m))
          ( g)
          ( vertical-map-cone f g c)
          ( hom-arrow-cone f g c , is-pullback-c)
          ( is-orthogonal-pullback-condition-is-local-domain-is-local-codomain
            ( power-int-𝕊¹ (int-ℕ m))
            ( g)
            ( is-local-power-𝕊¹-is-power-local m C HC)
            ( is-local-power-𝕊¹-is-power-local m B HB))))
```

### Contractible types are power-local

```agda
is-power-local-is-contr :
  (m : ℕ) {l : Level} {Z : UU l} → is-contr Z → is-power-local m Z
is-power-local-is-contr m {Z = Z} H z =
  is-equiv-is-contr
    ( power-nat-Ω m (Z , z))
    ( is-prop-is-contr H z z)
    ( is-prop-is-contr H z z)
```

### Identity types of power-local types are power-local

```agda
is-power-local-Id :
  (m : ℕ) {l : Level} {Z : UU l} (x y : Z) →
  is-power-local m Z → is-power-local m (x ＝ y)
is-power-local-Id m x y H =
  is-power-local-is-pullback m
    ( point x)
    ( point y)
    ( cone-Id x y)
    ( is-pullback-Id x y)
    ( is-power-local-is-contr m is-contr-unit)
    ( is-power-local-is-contr m is-contr-unit)
    ( H)
```

### Iterated loop spaces of power-local types are power-local

```agda
is-power-local-iterated-loop-space' :
  (m n : ℕ) {l : Level} (X : Pointed-Type l) →
  is-power-local m (type-Pointed-Type X) →
  is-power-local m (type-iterated-loop-space' n X)
is-power-local-iterated-loop-space' m zero-ℕ X H = H
is-power-local-iterated-loop-space' m (succ-ℕ n) X H =
  is-power-local-iterated-loop-space' m n
    ( Ω X)
    ( is-power-local-Id m (point-Pointed-Type X) (point-Pointed-Type X) H)
```

### Fibers of maps between power-local types are power-local

```agda
is-power-local-fiber :
  (m : ℕ) {l1 l2 : Level} {A : UU l1} {B : UU l2} (f : A → B) (b : B) →
  is-power-local m A → is-power-local m B → is-power-local m (fiber f b)
is-power-local-fiber m f b H K =
  is-power-local-is-pullback m
    ( f)
    ( point b)
    ( cone-fiber f b)
    ( is-pullback-cone-fiber f b)
    ( H)
    ( is-power-local-is-contr m is-contr-unit)
    ( K)
```

### Types that are `m · n`-local are `m`-local and `n`-local

Indeed, the `m · n`-th power map is the composite of the `m`-th and the `n`-th
power maps, in either order.

```agda
module _
  (m n : ℕ) {l : Level} (Z : UU l)
  where

  is-power-local-left-factor-mul :
    is-power-local (m *ℕ n) Z → is-power-local m Z
  pr1 (is-power-local-left-factor-mul H z) =
    section-right-map-triangle
      ( power-nat-Ω (m *ℕ n) (Z , z))
      ( power-nat-Ω m (Z , z))
      ( power-nat-Ω n (Z , z))
      ( power-nat-mul-Ω m n (Z , z))
      ( section-is-equiv (H z))
  pr2 (is-power-local-left-factor-mul H z) =
    retraction-top-map-triangle
      ( power-nat-Ω (m *ℕ n) (Z , z))
      ( power-nat-Ω n (Z , z))
      ( power-nat-Ω m (Z , z))
      ( power-nat-mul-Ω' m n (Z , z))
      ( retraction-is-equiv (H z))

is-power-local-right-factor-mul :
  (m n : ℕ) {l : Level} (Z : UU l) →
  is-power-local (m *ℕ n) Z → is-power-local n Z
is-power-local-right-factor-mul m n Z H =
  is-power-local-left-factor-mul n m Z
    ( tr (λ k → is-power-local k Z) (commutative-mul-ℕ m n) H)
```

### A connected type is power-local if the power map is an equivalence on one of its loop spaces

```agda
module _
  (m : ℕ) {l : Level} {Z : UU l} (H : is-0-connected Z) (z₀ : Z)
  where

  is-power-local-is-equiv-power-nat-Ω-is-0-connected :
    is-equiv (power-nat-Ω m (Z , z₀)) → is-power-local m Z
  is-power-local-is-equiv-power-nat-Ω-is-0-connected K z =
    apply-universal-property-trunc-Prop
      ( mere-eq-is-0-connected H z₀ z)
      ( is-equiv-Prop (power-nat-Ω m (Z , z)))
      ( λ where refl → K)
```

### A simply connected type is power-local if the power map is an equivalence on one of its double loop spaces

```agda
module _
  (m : ℕ) {l : Level} {Z : UU l} (H : is-0-connected Z) (z₀ : Z)
  (K : is-0-connected (type-Ω (Z , z₀)))
  (L : is-equiv (power-nat-Ω m (Ω (Z , z₀))))
  where

  is-equiv-ap-power-nat-Ω-refl-is-equiv-power-nat-Ω² :
    is-equiv (ap (power-nat-Ω m (Z , z₀)) {refl} {refl})
  is-equiv-ap-power-nat-Ω-refl-is-equiv-power-nat-Ω² =
    is-equiv-right-factor
      ( tr-type-Ω (power-nat-refl-Ω m (Z , z₀)))
      ( ap (power-nat-Ω m (Z , z₀)))
      ( is-equiv-tr-type-Ω (power-nat-refl-Ω m (Z , z₀)))
      ( is-equiv-htpy
        ( power-nat-Ω m (Ω (Z , z₀)))
        ( compute-map-Ω-power-nat-Ω (Z , z₀) m)
        ( L))

  is-emb-power-nat-Ω-is-equiv-power-nat-Ω² :
    is-emb (power-nat-Ω m (Z , z₀))
  is-emb-power-nat-Ω-is-equiv-power-nat-Ω² ω ω' =
    apply-twice-universal-property-trunc-Prop
      ( mere-eq-is-0-connected K refl ω)
      ( mere-eq-is-0-connected K refl ω')
      ( is-equiv-Prop (ap (power-nat-Ω m (Z , z₀)) {ω} {ω'}))
      ( λ where
        refl refl → is-equiv-ap-power-nat-Ω-refl-is-equiv-power-nat-Ω²)

  is-surjective-power-nat-Ω-is-0-connected-Ω :
    is-surjective (power-nat-Ω m (Z , z₀))
  is-surjective-power-nat-Ω-is-0-connected-Ω ω =
    apply-universal-property-trunc-Prop
      ( mere-eq-is-0-connected K refl ω)
      ( trunc-Prop (fiber (power-nat-Ω m (Z , z₀)) ω))
      ( λ where refl → unit-trunc-Prop (refl , power-nat-refl-Ω m (Z , z₀)))

  is-power-local-is-equiv-power-nat-Ω²-is-0-connected-Ω : is-power-local m Z
  is-power-local-is-equiv-power-nat-Ω²-is-0-connected-Ω =
    is-power-local-is-equiv-power-nat-Ω-is-0-connected m H z₀
      ( is-equiv-is-emb-is-surjective
        ( is-surjective-power-nat-Ω-is-0-connected-Ω)
        ( is-emb-power-nat-Ω-is-equiv-power-nat-Ω²))
```

### Maps that are equivalences on loop spaces reflect invertibility of the power map

```agda
module _
  (m : ℕ) {l1 l2 : Level} {Z : UU l1} {W : UU l2} (f : Z → W) (z : Z)
  (H : is-equiv (ap f {z} {z}))
  where

  is-equiv-power-nat-Ω-is-equiv-ap :
    is-equiv (power-nat-Ω m (W , f z)) → is-equiv (power-nat-Ω m (Z , z))
  is-equiv-power-nat-Ω-is-equiv-ap K =
    is-equiv-right-factor
      ( ap f)
      ( power-nat-Ω m (Z , z))
      ( H)
      ( is-equiv-htpy
        ( power-nat-Ω m (W , f z) ∘ ap f)
        ( map-power-nat-Ω m {A = (Z , z)} {B = (W , f z)} (f , refl))
        ( is-equiv-comp (power-nat-Ω m (W , f z)) (ap f) H K))

is-power-local-is-emb :
  (m : ℕ) {l1 l2 : Level} {Z : UU l1} {W : UU l2} (f : Z → W) → is-emb f →
  is-power-local m W → is-power-local m Z
is-power-local-is-emb m f H K z =
  is-equiv-power-nat-Ω-is-equiv-ap m f z (H z z) (K (f z))
```
