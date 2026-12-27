# Null-homotopic maps into power-local types

```agda
module synthetic-homotopy-theory.null-homotopic-maps-into-power-local-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.action-on-identifications-units-of-truncations
open import foundation.connected-maps
open import foundation.connected-types
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.projectivity-for-connected-types
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.transposition-identifications-along-equivalences
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.multiples-of-elements-abelian-groups

open import structured-types.pointed-equivalences
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-connected-truncated-types
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.truncations-of-power-local-types
```

</details>

## Idea

Consider a natural number `m` and a type `X` such that

1. every map from `X` into a [1-type](foundation-core.1-types.md) is merely
   [null-homotopic](foundation.null-homotopic-maps.md),
2. the
   [cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
   `Hᵏ⁺²(X ; A)` are trivial for all `k < n` and every
   [abelian group](group-theory.abelian-groups.md) `A` on which multiplication
   by `m` is an [equivalence](foundation-core.equivalences.md), and
3. `X` is
   [projective for `n`-connected types](foundation.projectivity-for-connected-types.md).

Then every map from `X` into an
[`m`-power-local type](synthetic-homotopy-theory.power-local-types.md) `Z` is
merely null-homotopic, and evaluation at any point of `X` is an equivalence
`(X → Z) ≃ Z`.

Indeed, by induction on `k ≤ n` every map `g` from `X` into a `k+1`-truncated
`m`-power-local type `W` is merely null-homotopic: the composite of `g` with the
unit of the `k`-[truncation](foundation.truncations.md) of `W` is merely
null-homotopic, since
[truncations of power-local types are power-local](synthetic-homotopy-theory.truncations-of-power-local-types.md),
so that `g` factors through a fiber of the unit. This fiber is
[an Eilenberg–Mac Lane space](synthetic-homotopy-theory.eilenberg-mac-lane-spaces-connected-truncated-types.md)
`K(A , k+1)` of a group `A` on which multiplication by `m` is an equivalence. A
null-homotopy of the composite of a map `f : X → Z` with the unit of the
`n+1`-truncation of `Z` is a section of a family of identity types of `║Z║ₙ₊₁`,
and it lifts to a null-homotopy of `f`, since the
[action on identifications of the unit](foundation.action-on-identifications-units-of-truncations.md)
is `n`-connected. Finally, the map `x ↦ (f ↦ f x)` from `X` into the
`m`-power-local type `(X → Z) → Z` is merely null-homotopic, so that every map
`f : X → Z` is constant.

## Properties

### Maps into connected truncated power-local types are merely null-homotopic

```agda
module _
  (m n : ℕ) {l1 l2 : Level} (X : UU l1) (F : Pointed-Type l2)
  (H : is-connected (truncation-level-ℕ (succ-ℕ n)) (type-Pointed-Type F))
  (K : is-trunc (truncation-level-ℕ (succ-ℕ (succ-ℕ n))) (type-Pointed-Type F))
  (L : is-power-local m (type-Pointed-Type F))
  (V :
    (A : Ab l2) → is-equiv (multiple-Ab A m) →
    is-contr (type-cohomology-Ab X A (succ-ℕ (succ-ℕ n))))
  (g : X → type-Pointed-Type F)
  where

  abstract
    is-merely-null-homotopic-map-is-connected-is-trunc-is-power-local :
      type-trunc-Prop (is-null-homotopic-map g)
    is-merely-null-homotopic-map-is-connected-is-trunc-is-power-local =
      map-trunc-Prop
        ( ε)
        ( is-merely-null-homotopic-map-is-contr-cohomology-Ab-succ X
          ( ab-trunc-Ω-iterated-loop-space'-succ n F)
          ( succ-ℕ n)
          ( V ( ab-trunc-Ω-iterated-loop-space'-succ n F)
              ( is-equiv-multiple-ab-trunc-Ω-iterated-loop-space'-succ n F m L))
          ( map-pointed-equiv
            ( pointed-equiv-eilenberg-mac-lane-space-is-connected-is-trunc
              ( n)
              ( F)
              ( H)
              ( K)) ∘
            g))
      where
      ε :
        is-null-homotopic-map
          ( map-pointed-equiv
            ( pointed-equiv-eilenberg-mac-lane-space-is-connected-is-trunc
              ( n)
              ( F)
              ( H)
              ( K)) ∘
            g) →
        is-null-homotopic-map g
      pr1 (ε (c , h)) =
        map-inv-pointed-equiv
          ( pointed-equiv-eilenberg-mac-lane-space-is-connected-is-trunc
            ( n)
            ( F)
            ( H)
            ( K))
          ( c)
      pr2 (ε (c , h)) x =
        map-eq-transpose-equiv
          ( equiv-pointed-equiv
            ( pointed-equiv-eilenberg-mac-lane-space-is-connected-is-trunc
              ( n)
              ( F)
              ( H)
              ( K)))
          ( h x)
```

### Maps into `n+2`-truncated power-local types are merely null-homotopic if maps into `n+1`-truncated ones are

```agda
module _
  (m n : ℕ) {l1 : Level} (l2 : Level) (X : UU l1)
  (N :
    (W : UU l2) → is-trunc (truncation-level-ℕ (succ-ℕ n)) W →
    is-power-local m W → (g : X → W) →
    type-trunc-Prop (is-null-homotopic-map g))
  (V :
    (A : Ab l2) → is-equiv (multiple-Ab A m) →
    is-contr (type-cohomology-Ab X A (succ-ℕ (succ-ℕ n))))
  (W : UU l2) (T : is-trunc (truncation-level-ℕ (succ-ℕ (succ-ℕ n))) W)
  (L : is-power-local m W) (g : X → W)
  where

  abstract
    is-merely-null-homotopic-map-is-trunc-succ-is-power-local-htpy-unit-trunc :
      (w : W) →
      ( (x : X) →
        unit-trunc {k = truncation-level-ℕ (succ-ℕ n)} (g x) ＝ unit-trunc w) →
      type-trunc-Prop (is-null-homotopic-map g)
    is-merely-null-homotopic-map-is-trunc-succ-is-power-local-htpy-unit-trunc
      w h =
      map-trunc-Prop
        ( λ k → (pr1 (pr1 k) , λ x → ap pr1 (pr2 k x)))
        ( is-merely-null-homotopic-map-is-connected-is-trunc-is-power-local
          ( m)
          ( n)
          ( X)
          ( fiber unit-trunc (unit-trunc w) , (w , refl))
          ( is-connected-map-unit-trunc
            ( truncation-level-ℕ (succ-ℕ n))
            ( unit-trunc w))
          ( is-trunc-Σ T
            ( λ v →
              is-trunc-succ-is-trunc
                ( truncation-level-ℕ (succ-ℕ n))
                ( is-trunc-succ-is-trunc
                  ( truncation-level-ℕ (succ-ℕ n))
                  ( is-trunc-type-trunc)
                  ( unit-trunc v)
                  ( unit-trunc w))))
          ( is-power-local-fiber m
            ( unit-trunc)
            ( unit-trunc w)
            ( L)
            ( is-power-local-type-trunc-succ m (truncation-level-ℕ n) L))
          ( V)
          ( λ x → (g x , h x)))

    is-merely-null-homotopic-map-is-trunc-succ-is-power-local :
      type-trunc-Prop (is-null-homotopic-map g)
    is-merely-null-homotopic-map-is-trunc-succ-is-power-local =
      apply-universal-property-trunc-Prop
        ( N ( type-trunc (truncation-level-ℕ (succ-ℕ n)) W)
            ( is-trunc-type-trunc)
            ( is-power-local-type-trunc-succ m (truncation-level-ℕ n) L)
            ( unit-trunc ∘ g))
        ( trunc-Prop (is-null-homotopic-map g))
        ( λ k →
          function-dependent-universal-property-trunc
            ( λ y →
              truncated-type-Prop
                ( truncation-level-ℕ n)
                ( function-Prop
                  ( (x : X) → unit-trunc (g x) ＝ y)
                  ( trunc-Prop (is-null-homotopic-map g))))
            ( is-merely-null-homotopic-map-is-trunc-succ-is-power-local-htpy-unit-trunc)
            ( pr1 k)
            ( pr2 k))
```

### Maps into truncated power-local types are merely null-homotopic

```agda
module _
  (m : ℕ) {l1 : Level} (l2 : Level) (X : UU l1)
  (N :
    (W : UU l2) → is-1-type W → (g : X → W) →
    type-trunc-Prop (is-null-homotopic-map g))
  where

  is-merely-null-homotopic-map-is-trunc-is-power-local :
    (n : ℕ) →
    ( (k : ℕ) → leq-ℕ (succ-ℕ k) n →
      (A : Ab l2) → is-equiv (multiple-Ab A m) →
      is-contr (type-cohomology-Ab X A (succ-ℕ (succ-ℕ k)))) →
    (W : UU l2) → is-trunc (truncation-level-ℕ (succ-ℕ n)) W →
    is-power-local m W → (g : X → W) →
    type-trunc-Prop (is-null-homotopic-map g)
  is-merely-null-homotopic-map-is-trunc-is-power-local zero-ℕ V W T L = N W T
  is-merely-null-homotopic-map-is-trunc-is-power-local (succ-ℕ n) V =
    is-merely-null-homotopic-map-is-trunc-succ-is-power-local m n l2 X
      ( is-merely-null-homotopic-map-is-trunc-is-power-local n
        ( λ k p → V k (preserves-leq-succ-ℕ (succ-ℕ k) n p)))
      ( V n (refl-leq-ℕ n))
```

### Maps into power-local types are merely null-homotopic

```agda
module _
  (m n : ℕ) {l1 : Level} (l2 : Level) (X : UU l1)
  (N :
    (W : UU l2) → is-1-type W → (g : X → W) →
    type-trunc-Prop (is-null-homotopic-map g))
  (V :
    (k : ℕ) → leq-ℕ (succ-ℕ k) n →
    (A : Ab l2) → is-equiv (multiple-Ab A m) →
    is-contr (type-cohomology-Ab X A (succ-ℕ (succ-ℕ k))))
  (D : is-projective-connected-types-Level l2 (truncation-level-ℕ n) X)
  (Z : UU l2) (L : is-power-local m Z) (f : X → Z)
  where

  abstract
    is-merely-null-homotopic-map-is-power-local-htpy-unit-trunc :
      (z : Z) →
      ( (x : X) →
        unit-trunc {k = truncation-level-ℕ (succ-ℕ n)} (f x) ＝ unit-trunc z) →
      type-trunc-Prop (is-null-homotopic-map f)
    is-merely-null-homotopic-map-is-power-local-htpy-unit-trunc z h =
      map-trunc-Prop
        ( λ s → (z , λ x → pr1 (s x)))
        ( D ( λ x → fiber (ap unit-trunc {f x} {z}) (h x))
            ( λ x →
              is-connected-map-ap-unit-trunc
                ( truncation-level-ℕ n)
                ( f x)
                ( z)
                ( h x)))

    is-merely-null-homotopic-map-is-power-local :
      type-trunc-Prop (is-null-homotopic-map f)
    is-merely-null-homotopic-map-is-power-local =
      apply-universal-property-trunc-Prop
        ( is-merely-null-homotopic-map-is-trunc-is-power-local m l2 X N n V
          ( type-trunc (truncation-level-ℕ (succ-ℕ n)) Z)
          ( is-trunc-type-trunc)
          ( is-power-local-type-trunc-succ m (truncation-level-ℕ n) L)
          ( unit-trunc ∘ f))
        ( trunc-Prop (is-null-homotopic-map f))
        ( λ k →
          function-dependent-universal-property-trunc
            ( λ y →
              truncated-type-Prop
                ( truncation-level-ℕ n)
                ( function-Prop
                  ( (x : X) → unit-trunc (f x) ＝ y)
                  ( trunc-Prop (is-null-homotopic-map f))))
            ( is-merely-null-homotopic-map-is-power-local-htpy-unit-trunc)
            ( pr1 k)
            ( pr2 k))
```

### Evaluation at a point is an equivalence on maps into power-local types

```agda
module _
  (m n : ℕ) {l1 l2 : Level} (X : UU l1) (x₀ : X)
  (N :
    (W : UU (l1 ⊔ l2)) → is-1-type W → (g : X → W) →
    type-trunc-Prop (is-null-homotopic-map g))
  (V :
    (k : ℕ) → leq-ℕ (succ-ℕ k) n →
    (A : Ab (l1 ⊔ l2)) → is-equiv (multiple-Ab A m) →
    is-contr (type-cohomology-Ab X A (succ-ℕ (succ-ℕ k))))
  (D : is-projective-connected-types-Level (l1 ⊔ l2) (truncation-level-ℕ n) X)
  (Z : UU l2) (L : is-power-local m Z)
  where

  abstract
    is-equiv-ev-point-is-power-local : is-equiv (ev-point' x₀ {Z})
    is-equiv-ev-point-is-power-local =
      apply-universal-property-trunc-Prop
        ( is-merely-null-homotopic-map-is-power-local m n (l1 ⊔ l2) X N V D
          ( (X → Z) → Z)
          ( is-power-local-function-type m (X → Z) L)
          ( λ x f → f x))
        ( is-equiv-Prop (ev-point' x₀ {Z}))
        ( λ k →
          is-equiv-is-invertible
            ( λ z _ → z)
            ( refl-htpy)
            ( λ f →
              eq-htpy (λ x → htpy-eq (pr2 k x₀ ∙ inv (pr2 k x)) f)))
```
