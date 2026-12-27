# Winding numbers of loops of the circle

```agda
module synthetic-homotopy-theory.winding-numbers-loops-circle where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.integers
open import elementary-number-theory.linear-maps-integers

open import foundation.action-on-identifications-functions
open import foundation.equivalences
open import foundation.function-types
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.transport-along-identifications

open import synthetic-homotopy-theory.additive-maps-loop-spaces-integers
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.loop-homotopy-circle
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.universal-cover-circle
```

</details>

## Idea

The
{{#concept "winding number" Disambiguation="of a loop of the circle" Agda=winding-number-Ω-𝕊¹}}
of a loop `ω : base ＝ base` of the
[circle](synthetic-homotopy-theory.circle.md) is the
[integer](elementary-number-theory.integers.md) obtained by
[transporting](foundation-core.transport-along-identifications.md) `0` along `ω`
in the [universal cover](synthetic-homotopy-theory.universal-cover-circle.md)
of the circle. The winding number is an
[equivalence](foundation-core.equivalences.md) from the
[loop space](synthetic-homotopy-theory.loop-spaces.md) of the circle to the
integers, and it is
[additive](synthetic-homotopy-theory.additive-maps-loop-spaces-integers.md):
the winding number of `ω ∙ ν` is the sum of the winding numbers of `ω` and `ν`.

Indeed, transport along a loop `ω` is a map `ℤ → ℤ` that commutes with
transport along the generating loop, because every family of maps over the
circle commutes with transport. Since transport along the generating loop is
the successor function, transport along `ω` is a
[translation](elementary-number-theory.linear-maps-integers.md).

## Definitions

```agda
module _
  (let
    U = universal-cover-circle free-loop-𝕊¹ dependent-universal-property-𝕊¹)
  (let
    e =
      compute-fiber-universal-cover-circle
        ( free-loop-𝕊¹)
        ( dependent-universal-property-𝕊¹))
  where

  translation-Ω-𝕊¹ : type-Ω 𝕊¹-Pointed-Type → ℤ → ℤ
  translation-Ω-𝕊¹ ω k = map-inv-equiv e (tr U ω (map-equiv e k))

  winding-number-Ω-𝕊¹ : type-Ω 𝕊¹-Pointed-Type → ℤ
  winding-number-Ω-𝕊¹ ω = translation-Ω-𝕊¹ ω zero-ℤ
```

## Properties

### The winding number is an equivalence

```agda
  compute-universal-cover-circle-eq-𝕊¹ :
    {x : 𝕊¹} (q : base-𝕊¹ ＝ x) →
    universal-cover-circle-eq
      ( free-loop-𝕊¹)
      ( dependent-universal-property-𝕊¹)
      ( x)
      ( q) ＝
    tr U q (map-equiv e zero-ℤ)
  compute-universal-cover-circle-eq-𝕊¹ refl = refl

  is-equiv-winding-number-Ω-𝕊¹ : is-equiv winding-number-Ω-𝕊¹
  is-equiv-winding-number-Ω-𝕊¹ =
    is-equiv-htpy
      ( map-equiv
        ( compute-loop-space-circle
          ( free-loop-𝕊¹)
          ( dependent-universal-property-𝕊¹)))
      ( λ ω →
        inv (ap (map-inv-equiv e) (compute-universal-cover-circle-eq-𝕊¹ ω)))
      ( is-equiv-map-equiv
        ( compute-loop-space-circle
          ( free-loop-𝕊¹)
          ( dependent-universal-property-𝕊¹)))

  is-injective-winding-number-Ω-𝕊¹ : is-injective winding-number-Ω-𝕊¹
  is-injective-winding-number-Ω-𝕊¹ =
    is-injective-is-equiv is-equiv-winding-number-Ω-𝕊¹
```

### Transport along a loop commutes with transport along the generating loop

```agda
  commutative-tr-loop-htpy-universal-cover-𝕊¹ :
    {x y : 𝕊¹} (q : x ＝ y) (u : U x) →
    tr U q (tr U (loop-htpy-𝕊¹ x) u) ＝ tr U (loop-htpy-𝕊¹ y) (tr U q u)
  commutative-tr-loop-htpy-universal-cover-𝕊¹ refl u = refl

  commutative-tr-loop-universal-cover-𝕊¹ :
    (ω : type-Ω 𝕊¹-Pointed-Type) (u : U base-𝕊¹) →
    tr U ω (tr U loop-𝕊¹ u) ＝ tr U loop-𝕊¹ (tr U ω u)
  commutative-tr-loop-universal-cover-𝕊¹ ω u =
    ( ap (λ l → tr U ω (tr U l u)) (inv compute-base-loop-htpy-𝕊¹)) ∙
    ( commutative-tr-loop-htpy-universal-cover-𝕊¹ ω u) ∙
    ( ap (λ l → tr U l (tr U ω u)) compute-base-loop-htpy-𝕊¹)

  compute-succ-translation-Ω-𝕊¹ :
    (ω : type-Ω 𝕊¹-Pointed-Type) (k : ℤ) →
    translation-Ω-𝕊¹ ω (succ-ℤ k) ＝ succ-ℤ (translation-Ω-𝕊¹ ω k)
  compute-succ-translation-Ω-𝕊¹ ω k =
    ( ap
      ( map-inv-equiv e ∘ tr U ω)
      ( compute-tr-universal-cover-circle
        ( free-loop-𝕊¹)
        ( dependent-universal-property-𝕊¹)
        ( k))) ∙
    ( ap
      ( map-inv-equiv e)
      ( ( commutative-tr-loop-universal-cover-𝕊¹ ω (map-equiv e k)) ∙
        ( ap
          ( tr U loop-𝕊¹)
          ( inv (is-section-map-inv-equiv e (tr U ω (map-equiv e k))))) ∙
        ( inv
          ( compute-tr-universal-cover-circle
            ( free-loop-𝕊¹)
            ( dependent-universal-property-𝕊¹)
            ( translation-Ω-𝕊¹ ω k))))) ∙
    ( is-retraction-map-inv-equiv e (succ-ℤ (translation-Ω-𝕊¹ ω k)))

  compute-translation-Ω-𝕊¹ :
    (ω : type-Ω 𝕊¹-Pointed-Type) (k : ℤ) →
    translation-Ω-𝕊¹ ω k ＝ k +ℤ winding-number-Ω-𝕊¹ ω
  compute-translation-Ω-𝕊¹ ω =
    compute-map-commuting-with-succ-ℤ
      ( translation-Ω-𝕊¹ ω)
      ( compute-succ-translation-Ω-𝕊¹ ω)
```

### The winding number is additive

```agda
  is-additive-winding-number-Ω-𝕊¹ :
    is-additive-map-Ω-ℤ 𝕊¹-Pointed-Type winding-number-Ω-𝕊¹
  is-additive-winding-number-Ω-𝕊¹ ω ν =
    ( ap (map-inv-equiv e) (tr-concat ω ν (map-equiv e zero-ℤ))) ∙
    ( ap
      ( map-inv-equiv e ∘ tr U ν)
      ( inv (is-section-map-inv-equiv e (tr U ω (map-equiv e zero-ℤ))))) ∙
    ( compute-translation-Ω-𝕊¹ ν (winding-number-Ω-𝕊¹ ω))
```

### The winding number of the generating loop is one

```agda
  compute-winding-number-loop-𝕊¹ : winding-number-Ω-𝕊¹ loop-𝕊¹ ＝ one-ℤ
  compute-winding-number-loop-𝕊¹ =
    ( ap
      ( map-inv-equiv e)
      ( inv
        ( compute-tr-universal-cover-circle
          ( free-loop-𝕊¹)
          ( dependent-universal-property-𝕊¹)
          ( zero-ℤ)))) ∙
    ( is-retraction-map-inv-equiv e one-ℤ)
```
