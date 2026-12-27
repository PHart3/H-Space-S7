# Additive maps from loop spaces to the integers

```agda
module synthetic-homotopy-theory.additive-maps-loop-spaces-integers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.integers
open import elementary-number-theory.linear-maps-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.nonzero-integers

open import foundation.action-on-identifications-functions
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.identity-types
open import foundation.propositional-truncations
open import foundation.universe-levels

open import structured-types.pointed-types

open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

A map `φ : Ω X → ℤ` from a
[loop space](synthetic-homotopy-theory.loop-spaces.md) to the
[integers](elementary-number-theory.integers.md) is
{{#concept "additive" Disambiguation="map from a loop space to the integers" Agda=is-additive-map-Ω-ℤ}}
if `φ (α ∙ β) ＝ φ α + φ β` for all loops `α` and `β`. Such a map sends
[integer powers](synthetic-homotopy-theory.powers-of-loops.md) of loops to
multiples.

Consider two additive maps `φ ψ : Ω X → ℤ`. Suppose that every loop `α` with
`φ α ＝ 0` is [merely equal](foundation.mere-equality.md) to the constant loop,
and that `ψ` is nonzero at some loop `α₁`. Then every loop `α` with `ψ α ＝ 0`
is merely equal to the constant loop. Indeed, the loop

```text
  γ := α ^ (φ α₁) ∙ α₁ ^ (- φ α)
```

satisfies `φ γ ＝ 0`, so it is merely constant. Hence
`0 ＝ ψ γ ＝ - φ α · ψ α₁`, which implies that `φ α ＝ 0`.

## Definitions

```agda
module _
  {l : Level} (X : Pointed-Type l) (φ : type-Ω X → ℤ)
  where

  is-additive-map-Ω-ℤ : UU l
  is-additive-map-Ω-ℤ = (α β : type-Ω X) → φ (α ∙ β) ＝ φ α +ℤ φ β
```

## Properties

### Additive maps preserve the unit and send integer powers to multiples

```agda
module _
  {l : Level} (X : Pointed-Type l) (φ : type-Ω X → ℤ)
  (A : is-additive-map-Ω-ℤ X φ)
  where

  preserves-refl-is-additive-map-Ω-ℤ : φ refl ＝ zero-ℤ
  preserves-refl-is-additive-map-Ω-ℤ =
    inv
      ( is-injective-left-add-ℤ
        ( φ refl)
        ( right-unit-law-add-ℤ (φ refl) ∙ A refl refl))

  compute-power-int-is-additive-map-Ω-ℤ :
    (k : ℤ) (α : type-Ω X) → φ (power-int-Ω k X α) ＝ k *ℤ φ α
  compute-power-int-is-additive-map-Ω-ℤ k α =
    ( compute-linear-map-ℤ
      ( λ k' → φ (power-int-Ω k' X α))
      ( φ α)
      ( λ k' →
        ( ap
          ( λ m → φ (power-int-Ω m X α))
          ( is-right-add-one-succ-ℤ k')) ∙
        ( ap φ (power-int-add-Ω X α k' one-ℤ)) ∙
        ( A α (power-int-Ω k' X α)))
      ( k)) ∙
    ( ap (k *ℤ φ α +ℤ_) preserves-refl-is-additive-map-Ω-ℤ) ∙
    ( right-unit-law-add-ℤ (k *ℤ φ α))
```

### Additive maps with merely trivial kernel

```agda
module _
  {l : Level} (X : Pointed-Type l) (φ ψ : type-Ω X → ℤ)
  (A : is-additive-map-Ω-ℤ X φ) (B : is-additive-map-Ω-ℤ X ψ)
  (K : (α : type-Ω X) → is-zero-ℤ (φ α) → type-trunc-Prop (α ＝ refl))
  (α₁ : type-Ω X) (N : is-nonzero-ℤ (ψ α₁))
  where

  loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ : type-Ω X → type-Ω X
  loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α =
    power-int-Ω (φ α₁) X α ∙ power-int-Ω (neg-ℤ (φ α)) X α₁

  is-zero-loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ :
    (α : type-Ω X) →
    is-zero-ℤ (φ (loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α))
  is-zero-loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α =
    ( A (power-int-Ω (φ α₁) X α) (power-int-Ω (neg-ℤ (φ α)) X α₁)) ∙
    ( ap-add-ℤ
      ( ( compute-power-int-is-additive-map-Ω-ℤ X φ A (φ α₁) α) ∙
        ( commutative-mul-ℤ (φ α₁) (φ α)))
      ( ( compute-power-int-is-additive-map-Ω-ℤ X φ A (neg-ℤ (φ α)) α₁) ∙
        ( left-negative-law-mul-ℤ (φ α) (φ α₁)))) ∙
    ( right-inverse-law-add-ℤ (φ α *ℤ φ α₁))

  compute-loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ :
    (α : type-Ω X) → is-zero-ℤ (ψ α) →
    ψ (loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α) ＝
    neg-ℤ (φ α) *ℤ ψ α₁
  compute-loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α H =
    ( B (power-int-Ω (φ α₁) X α) (power-int-Ω (neg-ℤ (φ α)) X α₁)) ∙
    ( ap-add-ℤ
      ( ( compute-power-int-is-additive-map-Ω-ℤ X ψ B (φ α₁) α) ∙
        ( ap (φ α₁ *ℤ_) H) ∙
        ( right-zero-law-mul-ℤ (φ α₁)))
      ( compute-power-int-is-additive-map-Ω-ℤ X ψ B (neg-ℤ (φ α)) α₁))

  is-zero-is-zero-is-additive-map-Ω-ℤ :
    (α : type-Ω X) → is-zero-ℤ (ψ α) →
    loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α ＝ refl →
    is-zero-ℤ (φ α)
  is-zero-is-zero-is-additive-map-Ω-ℤ α H r =
    rec-coproduct
      ( λ z → inv (neg-neg-ℤ (φ α)) ∙ ap neg-ℤ z)
      ( λ z → ex-falso (N z))
      ( is-zero-is-zero-mul-ℤ
        ( neg-ℤ (φ α))
        ( ψ α₁)
        ( ( inv
            ( compute-loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α H)) ∙
          ( ap ψ r) ∙
          ( preserves-refl-is-additive-map-Ω-ℤ X ψ B)))

  is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ :
    (α : type-Ω X) → is-zero-ℤ (ψ α) → type-trunc-Prop (α ＝ refl)
  is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α H =
    apply-universal-property-trunc-Prop
      ( K ( loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α)
          ( is-zero-loop-is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ α))
      ( trunc-Prop (α ＝ refl))
      ( λ r → K α (is-zero-is-zero-is-additive-map-Ω-ℤ α H r))
```
