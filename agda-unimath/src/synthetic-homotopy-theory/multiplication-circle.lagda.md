# The multiplication operation on the circle

```agda
module synthetic-homotopy-theory.multiplication-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.loop-homotopy-circle
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

Classically, the circle can be viewed as the subset of the complex numbers of
absolute value 1. The absolute value of a product of complex numbers is the
product of their absolute values. This implies that when we multiply two complex
numbers on the unit circle, the result is a complex number on the unit circle.
This multiplicative structure carries over to the homotopy type of the
[circle](synthetic-homotopy-theory.circle.md).

## Definitions

### Multiplication on the circle

```agda
Mul-Π-𝕊¹ : 𝕊¹ → UU lzero
Mul-Π-𝕊¹ x = 𝕊¹-Pointed-Type →∗ (𝕊¹ , x)

dependent-identification-Mul-Π-𝕊¹ :
  {x : 𝕊¹} (p : base-𝕊¹ ＝ x) (q : Mul-Π-𝕊¹ base-𝕊¹) (r : Mul-Π-𝕊¹ x) →
  (H : pr1 q ~ pr1 r) →
  pr2 q ∙ p ＝ H base-𝕊¹ ∙ pr2 r →
  tr Mul-Π-𝕊¹ p q ＝ r
dependent-identification-Mul-Π-𝕊¹ refl q r H u =
  eq-pointed-htpy q r (H , inv right-unit ∙ u)

eq-id-id-𝕊¹-Pointed-Type :
  tr Mul-Π-𝕊¹ loop-𝕊¹ id-pointed-map ＝ id-pointed-map
eq-id-id-𝕊¹-Pointed-Type =
  dependent-identification-Mul-Π-𝕊¹ loop-𝕊¹
    ( id-pointed-map)
    ( id-pointed-map)
    ( loop-htpy-𝕊¹)
    ( inv compute-base-loop-htpy-𝕊¹ ∙ inv right-unit)

mul-Π-𝕊¹ : Π-𝕊¹ (Mul-Π-𝕊¹) (id-pointed-map) (eq-id-id-𝕊¹-Pointed-Type)
mul-Π-𝕊¹ =
  apply-dependent-universal-property-𝕊¹
    ( Mul-Π-𝕊¹)
    ( id-pointed-map)
    ( eq-id-id-𝕊¹-Pointed-Type)

mul-𝕊¹ : 𝕊¹ → 𝕊¹ → 𝕊¹
mul-𝕊¹ x = pr1 (pr1 mul-Π-𝕊¹ x)
```

## Properties

### The unit laws of multiplication on the circle

```agda
left-unit-law-mul-𝕊¹ : (x : 𝕊¹) → mul-𝕊¹ base-𝕊¹ x ＝ x
left-unit-law-mul-𝕊¹ = htpy-eq (ap pr1 (pr1 (pr2 mul-Π-𝕊¹)))

right-unit-law-mul-𝕊¹ : (x : 𝕊¹) → mul-𝕊¹ x base-𝕊¹ ＝ x
right-unit-law-mul-𝕊¹ x = pr2 (pr1 mul-Π-𝕊¹ x)
```

### The unit laws of multiplication on the circle agree at the base point

```agda
compute-preserves-point-eq-pointed-map :
  {l1 l2 : Level} {A : Pointed-Type l1} {B : Pointed-Type l2}
  {f g : A →∗ B} (e : f ＝ g) →
  preserves-point-pointed-map f ＝
  htpy-eq (ap map-pointed-map e) (point-Pointed-Type A) ∙
  preserves-point-pointed-map g
compute-preserves-point-eq-pointed-map refl = refl

coherence-unit-laws-mul-𝕊¹ :
  left-unit-law-mul-𝕊¹ base-𝕊¹ ＝ right-unit-law-mul-𝕊¹ base-𝕊¹
coherence-unit-laws-mul-𝕊¹ =
  inv
    ( ( compute-preserves-point-eq-pointed-map (pr1 (pr2 mul-Π-𝕊¹))) ∙
      ( right-unit))
```

### Multiplication by a point of the circle is an equivalence

```agda
abstract
  is-equiv-mul-𝕊¹ : (x : 𝕊¹) → is-equiv (mul-𝕊¹ x)
  is-equiv-mul-𝕊¹ =
    is-connected-circle' free-loop-𝕊¹ dependent-universal-property-𝕊¹
      ( λ x → is-equiv (mul-𝕊¹ x))
      ( λ x → is-property-is-equiv (mul-𝕊¹ x))
      ( is-equiv-htpy id left-unit-law-mul-𝕊¹ is-equiv-id)

  is-equiv-mul-𝕊¹' : (y : 𝕊¹) → is-equiv (λ x → mul-𝕊¹ x y)
  is-equiv-mul-𝕊¹' =
    is-connected-circle' free-loop-𝕊¹ dependent-universal-property-𝕊¹
      ( λ y → is-equiv (λ x → mul-𝕊¹ x y))
      ( λ y → is-property-is-equiv (λ x → mul-𝕊¹ x y))
      ( is-equiv-htpy id right-unit-law-mul-𝕊¹ is-equiv-id)
```
