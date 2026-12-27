# The group laws of multiplication on the circle

```agda
module synthetic-homotopy-theory.group-laws-multiplication-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.1-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.inversion-mapping-torus-circle
open import synthetic-homotopy-theory.loop-homotopy-circle
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.universal-cover-circle
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

The [multiplication](synthetic-homotopy-theory.multiplication-circle.md) on the
[circle](synthetic-homotopy-theory.circle.md) is associative, and the map
`inv-𝕊¹`, which sends the loop of the circle to its inverse, gives right
inverses. Both laws are proved by constructing a
[homotopy of maps out of the circle](synthetic-homotopy-theory.homotopies-maps-out-of-circle.md).
Since the circle is a [1-type](foundation-core.1-types.md), the commuting
squares that such homotopies require are
[propositions](foundation-core.propositions.md), so it suffices to verify them
at the base point.

## Properties

### The circle is a 1-type

```agda
abstract
  is-set-Id-base-𝕊¹ : (x : 𝕊¹) → is-set (base-𝕊¹ ＝ x)
  is-set-Id-base-𝕊¹ x =
    is-set-equiv
      ( universal-cover-circle free-loop-𝕊¹ dependent-universal-property-𝕊¹ x)
      ( equiv-universal-cover-circle
        ( free-loop-𝕊¹)
        ( dependent-universal-property-𝕊¹)
        ( x))
      ( is-set-universal-cover-circle
        ( free-loop-𝕊¹)
        ( dependent-universal-property-𝕊¹)
        ( x))

  is-1-type-𝕊¹ : is-1-type 𝕊¹
  is-1-type-𝕊¹ =
    is-connected-circle'
      ( free-loop-𝕊¹)
      ( dependent-universal-property-𝕊¹)
      ( λ x → (y : 𝕊¹) → is-set (x ＝ y))
      ( λ x → is-prop-Π (λ y → is-prop-is-set (x ＝ y)))
      ( is-set-Id-base-𝕊¹)
```

### Multiplication by the loop of the circle

For every `y : 𝕊¹`, the function `x ↦ mul-𝕊¹ x y` sends the loop of the circle
to the loop `loop-htpy-𝕊¹ y` at `y`, up to the left unit law.

```agda
compute-ap-mul-loop-𝕊¹ :
  (y : 𝕊¹) →
  ap (λ x → mul-𝕊¹ x y) loop-𝕊¹ ∙ left-unit-law-mul-𝕊¹ y ＝
  left-unit-law-mul-𝕊¹ y ∙ loop-htpy-𝕊¹ y
compute-ap-mul-loop-𝕊¹ =
  is-connected-circle'
    ( free-loop-𝕊¹)
    ( dependent-universal-property-𝕊¹)
    ( λ y →
      ap (λ x → mul-𝕊¹ x y) loop-𝕊¹ ∙ left-unit-law-mul-𝕊¹ y ＝
      left-unit-law-mul-𝕊¹ y ∙ loop-htpy-𝕊¹ y)
    ( λ y → is-1-type-𝕊¹ _ _ _ _)
    ( tr
      ( λ r →
        ap (λ x → mul-𝕊¹ x base-𝕊¹) loop-𝕊¹ ∙ r ＝
        r ∙ loop-htpy-𝕊¹ base-𝕊¹)
      ( inv coherence-unit-laws-mul-𝕊¹)
      ( ( inv (nat-htpy right-unit-law-mul-𝕊¹ loop-𝕊¹)) ∙
        ( ap
          ( right-unit-law-mul-𝕊¹ base-𝕊¹ ∙_)
          ( ap-id loop-𝕊¹ ∙ inv compute-base-loop-htpy-𝕊¹))))
```

### Multiplication on the circle is associative

Consider a binary operation `μ` with unit `e` and unit laws that agree at `e`.
Then the associator `μ (μ e e) z ＝ μ e (μ e z)` given by the left unit laws
and the associator `μ (μ x y) e ＝ μ x (μ y e)` given by the right unit laws
agree at `x = y = z = e`. Since the first is natural in `z`, the second commutes
with every loop at `e`.

```agda
module _
  {l : Level} {X : UU l} (μ : X → X → X) (e : X)
  (left-unit : (x : X) → μ e x ＝ x) (right-unit : (x : X) → μ x e ＝ x)
  (coh : left-unit e ＝ right-unit e)
  where

  left-unit-associator-unital-binary-operation :
    (z : X) → μ (μ e e) z ＝ μ e (μ e z)
  left-unit-associator-unital-binary-operation z =
    ap (λ t → μ t z) (left-unit e) ∙ inv (left-unit (μ e z))

  right-unit-associator-unital-binary-operation :
    (x y : X) → μ (μ x y) e ＝ μ x (μ y e)
  right-unit-associator-unital-binary-operation x y =
    right-unit (μ x y) ∙ inv (ap (μ x) (right-unit y))

  compute-unit-left-unit-associator-unital-binary-operation :
    left-unit-associator-unital-binary-operation e ＝
    right-unit-associator-unital-binary-operation e e
  compute-unit-left-unit-associator-unital-binary-operation =
    ap-binary
      ( λ p q → p ∙ inv q)
      ( ( ap (ap (λ t → μ t e)) coh) ∙
        ( inv (coh-htpy-id right-unit e)))
      ( ( coh-htpy-id left-unit e) ∙
        ( ap (ap (μ e)) coh))

  coherence-loop-right-unit-associator-unital-binary-operation :
    (ω : e ＝ e) →
    ( ap (μ (μ e e)) ω) ∙
    ( right-unit-associator-unital-binary-operation e e) ＝
    ( right-unit-associator-unital-binary-operation e e) ∙
    ( ap (λ z → μ e (μ e z)) ω)
  coherence-loop-right-unit-associator-unital-binary-operation ω =
    inv
      ( tr
        ( λ a → a ∙ ap (λ z → μ e (μ e z)) ω ＝ ap (μ (μ e e)) ω ∙ a)
        ( compute-unit-left-unit-associator-unital-binary-operation)
        ( nat-htpy left-unit-associator-unital-binary-operation ω))

Eq-free-loop-associative-mul-𝕊¹ :
  (x y : 𝕊¹) →
  Eq-free-loop
    ( ev-free-loop free-loop-𝕊¹ 𝕊¹ (mul-𝕊¹ (mul-𝕊¹ x y)))
    ( ev-free-loop free-loop-𝕊¹ 𝕊¹ (λ z → mul-𝕊¹ x (mul-𝕊¹ y z)))
pr1 (Eq-free-loop-associative-mul-𝕊¹ x y) =
  right-unit-associator-unital-binary-operation mul-𝕊¹ base-𝕊¹
    ( left-unit-law-mul-𝕊¹)
    ( right-unit-law-mul-𝕊¹)
    ( coherence-unit-laws-mul-𝕊¹)
    ( x)
    ( y)
pr2 (Eq-free-loop-associative-mul-𝕊¹ x y) =
  is-connected-circle'
    ( free-loop-𝕊¹)
    ( dependent-universal-property-𝕊¹)
    ( λ x' →
      (y' : 𝕊¹) →
      ( ap (mul-𝕊¹ (mul-𝕊¹ x' y')) loop-𝕊¹) ∙
      ( right-unit-associator-unital-binary-operation mul-𝕊¹ base-𝕊¹
        ( left-unit-law-mul-𝕊¹)
        ( right-unit-law-mul-𝕊¹)
        ( coherence-unit-laws-mul-𝕊¹)
        ( x')
        ( y')) ＝
      ( right-unit-associator-unital-binary-operation mul-𝕊¹ base-𝕊¹
        ( left-unit-law-mul-𝕊¹)
        ( right-unit-law-mul-𝕊¹)
        ( coherence-unit-laws-mul-𝕊¹)
        ( x')
        ( y')) ∙
      ( ap (λ z → mul-𝕊¹ x' (mul-𝕊¹ y' z)) loop-𝕊¹))
    ( λ x' → is-prop-Π (λ y' → is-1-type-𝕊¹ _ _ _ _))
    ( is-connected-circle'
      ( free-loop-𝕊¹)
      ( dependent-universal-property-𝕊¹)
      ( λ y' →
        ( ap (mul-𝕊¹ (mul-𝕊¹ base-𝕊¹ y')) loop-𝕊¹) ∙
        ( right-unit-associator-unital-binary-operation mul-𝕊¹ base-𝕊¹
          ( left-unit-law-mul-𝕊¹)
          ( right-unit-law-mul-𝕊¹)
          ( coherence-unit-laws-mul-𝕊¹)
          ( base-𝕊¹)
          ( y')) ＝
        ( right-unit-associator-unital-binary-operation mul-𝕊¹ base-𝕊¹
          ( left-unit-law-mul-𝕊¹)
          ( right-unit-law-mul-𝕊¹)
          ( coherence-unit-laws-mul-𝕊¹)
          ( base-𝕊¹)
          ( y')) ∙
        ( ap (λ z → mul-𝕊¹ base-𝕊¹ (mul-𝕊¹ y' z)) loop-𝕊¹))
      ( λ y' → is-1-type-𝕊¹ _ _ _ _)
      ( coherence-loop-right-unit-associator-unital-binary-operation mul-𝕊¹
        ( base-𝕊¹)
        ( left-unit-law-mul-𝕊¹)
        ( right-unit-law-mul-𝕊¹)
        ( coherence-unit-laws-mul-𝕊¹)
        ( loop-𝕊¹)))
    ( x)
    ( y)

associative-mul-𝕊¹ :
  (x y z : 𝕊¹) → mul-𝕊¹ (mul-𝕊¹ x y) z ＝ mul-𝕊¹ x (mul-𝕊¹ y z)
associative-mul-𝕊¹ x y =
  map-inv-equiv
    ( equiv-Eq-free-loop-htpy-𝕊¹
      ( mul-𝕊¹ (mul-𝕊¹ x y))
      ( λ z → mul-𝕊¹ x (mul-𝕊¹ y z)))
    ( Eq-free-loop-associative-mul-𝕊¹ x y)
```

### The right inverse law of multiplication on the circle

```agda
module _
  {l : Level} {X : UU l}
  where

  coherence-loop-right-inverse-law :
    {s w b : X} (F P M : s ＝ s) (u : s ＝ w) (c : w ＝ b)
    (h q : w ＝ w) (ω : b ＝ b) →
    F ＝ P ∙ M → P ∙ u ＝ u ∙ h → M ∙ u ＝ u ∙ q →
    h ∙ c ＝ c ∙ ω → q ∙ c ＝ c ∙ inv ω →
    F ∙ (u ∙ c) ＝ u ∙ c
  coherence-loop-right-inverse-law ._ P M refl refl ._ ._ ._ refl refl refl refl
    e =
    ( right-unit) ∙
    ( ap
      ( P ∙_)
      ( ( inv right-unit) ∙
        ( inv right-unit) ∙
        ( e) ∙
        ( ap inv (right-unit ∙ right-unit)))) ∙
    ( right-inv P)

  nat-htpy-id-id :
    (H : (x : X) → x ＝ x) {x y : X} (p : x ＝ y) → H x ∙ p ＝ p ∙ H y
  nat-htpy-id-id H refl = right-unit

Eq-free-loop-right-inverse-law-mul-𝕊¹ :
  Eq-free-loop
    ( ev-free-loop free-loop-𝕊¹ 𝕊¹ (λ x → mul-𝕊¹ x (inv-𝕊¹ x)))
    ( ev-free-loop free-loop-𝕊¹ 𝕊¹ (λ x → base-𝕊¹))
pr1 Eq-free-loop-right-inverse-law-mul-𝕊¹ =
  left-unit-law-mul-𝕊¹ (inv-𝕊¹ base-𝕊¹) ∙ compute-base-inv-𝕊¹
pr2 Eq-free-loop-right-inverse-law-mul-𝕊¹ =
  ( coherence-loop-right-inverse-law
    ( ap (λ x → mul-𝕊¹ x (inv-𝕊¹ x)) loop-𝕊¹)
    ( ap (λ x → mul-𝕊¹ x (inv-𝕊¹ base-𝕊¹)) loop-𝕊¹)
    ( ap (mul-𝕊¹ base-𝕊¹) (ap inv-𝕊¹ loop-𝕊¹))
    ( left-unit-law-mul-𝕊¹ (inv-𝕊¹ base-𝕊¹))
    ( compute-base-inv-𝕊¹)
    ( loop-htpy-𝕊¹ (inv-𝕊¹ base-𝕊¹))
    ( ap inv-𝕊¹ loop-𝕊¹)
    ( loop-𝕊¹)
    ( ( ap-binary-comp-diagonal mul-𝕊¹ id inv-𝕊¹ loop-𝕊¹) ∙
      ( ap
        ( λ t →
          ( ap (λ x → mul-𝕊¹ x (inv-𝕊¹ base-𝕊¹)) t) ∙
          ( ap (mul-𝕊¹ base-𝕊¹) (ap inv-𝕊¹ loop-𝕊¹)))
        ( ap-id loop-𝕊¹)))
    ( compute-ap-mul-loop-𝕊¹ (inv-𝕊¹ base-𝕊¹))
    ( ( inv (nat-htpy left-unit-law-mul-𝕊¹ (ap inv-𝕊¹ loop-𝕊¹))) ∙
      ( ap
        ( left-unit-law-mul-𝕊¹ (inv-𝕊¹ base-𝕊¹) ∙_)
        ( ap-id (ap inv-𝕊¹ loop-𝕊¹))))
    ( ( nat-htpy-id-id loop-htpy-𝕊¹ compute-base-inv-𝕊¹) ∙
      ( ap (compute-base-inv-𝕊¹ ∙_) compute-base-loop-htpy-𝕊¹))
    ( compute-loop-inv-𝕊¹)) ∙
  ( inv right-unit) ∙
  ( ap
    ( ( left-unit-law-mul-𝕊¹ (inv-𝕊¹ base-𝕊¹) ∙ compute-base-inv-𝕊¹) ∙_)
    ( inv (ap-const base-𝕊¹ loop-𝕊¹)))

right-inverse-law-mul-𝕊¹ : (x : 𝕊¹) → mul-𝕊¹ x (inv-𝕊¹ x) ＝ base-𝕊¹
right-inverse-law-mul-𝕊¹ =
  map-inv-equiv
    ( equiv-Eq-free-loop-htpy-𝕊¹
      ( λ x → mul-𝕊¹ x (inv-𝕊¹ x))
      ( λ x → base-𝕊¹))
    ( Eq-free-loop-right-inverse-law-mul-𝕊¹)
```
