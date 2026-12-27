# Connected double covers of the circle

```agda
module synthetic-homotopy-theory.connected-double-covers-circle where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.dependent-universal-property-equivalences
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.precomposition-dependent-functions
open import foundation.precomposition-functions
open import foundation.transport-along-identifications
open import foundation.universal-property-equivalences
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.flattening-lemma-circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.universal-property-circle

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.universal-property-standard-finite-types
```

</details>

## Idea

Consider a type family `P` over the
[circle](synthetic-homotopy-theory.circle.md) equipped with an
[equivalence](foundation-core.equivalences.md) `e : Fin 2 ≃ P base` such that
the square

```text
            succ
    Fin 2 --------> Fin 2
      |               |
    e |               | e
      ∨               ∨
    P base -------> P base
           tr P loop
```

[commutes](foundation-core.commuting-squares-of-maps.md). Then `P` is a
{{#concept "connected double cover" Disambiguation="of the circle" Agda=universal-property-circle-total-space-connected-double-cover-𝕊¹}}
of the circle: its total space `Σ 𝕊¹ P` has the
[universal property of the circle](synthetic-homotopy-theory.universal-property-circle.md),
and under the resulting equivalence `𝕊¹ ≃ Σ 𝕊¹ P` the projection `Σ 𝕊¹ P → 𝕊¹`
is the [degree two map](synthetic-homotopy-theory.power-maps-circle.md).

Indeed, by the
[flattening lemma for the circle](synthetic-homotopy-theory.flattening-lemma-circle.md)
a map `Σ 𝕊¹ P → Z` is a map `g : Fin 2 → Z` equipped with a homotopy
`g ~ g ∘ succ`. This is a pair of points `z₀` and `z₁` of `Z` with
identifications `z₀ ＝ z₁` and `z₁ ＝ z₀`, which is the same as a
[free loop](synthetic-homotopy-theory.free-loops.md) in `Z`.

## Definitions

### The free loop of a map out of `Fin 2` that is invariant under the successor map

```agda
module _
  {l : Level} (Z : UU l)
  where

  fixed-map-succ-Fin-2 : UU l
  fixed-map-succ-Fin-2 = Σ (Fin 2 → Z) (λ g → g ~ g ∘ succ-Fin 2)

  free-loop-fixed-map-succ-Fin-2 : fixed-map-succ-Fin-2 → free-loop Z
  pr1 (free-loop-fixed-map-succ-Fin-2 (g , K)) = g (zero-Fin 1)
  pr2 (free-loop-fixed-map-succ-Fin-2 (g , K)) = K (zero-Fin 1) ∙ K (one-Fin 1)
```

### The free loop in the total space of a connected double cover of the circle

```agda
module _
  {l1 : Level} (P : 𝕊¹ → UU l1) (e : Fin 2 ≃ P base-𝕊¹)
  (H :
    coherence-square-maps
      ( succ-Fin 2)
      ( map-equiv e)
      ( map-equiv e)
      ( tr P loop-𝕊¹))
  where

  base-total-space-connected-double-cover-𝕊¹ : Σ 𝕊¹ P
  base-total-space-connected-double-cover-𝕊¹ =
    ( base-𝕊¹ , map-equiv e (zero-Fin 1))

  segment-total-space-connected-double-cover-𝕊¹ :
    (x : Fin 2) →
    Id
      { A = Σ 𝕊¹ P}
      ( base-𝕊¹ , map-equiv e x)
      ( base-𝕊¹ , map-equiv e (succ-Fin 2 x))
  segment-total-space-connected-double-cover-𝕊¹ x =
    eq-pair-Σ loop-𝕊¹ refl ∙ ap (pair base-𝕊¹) (H x)

  loop-total-space-connected-double-cover-𝕊¹ :
    base-total-space-connected-double-cover-𝕊¹ ＝
    base-total-space-connected-double-cover-𝕊¹
  loop-total-space-connected-double-cover-𝕊¹ =
    segment-total-space-connected-double-cover-𝕊¹ (zero-Fin 1) ∙
    segment-total-space-connected-double-cover-𝕊¹ (one-Fin 1)

  free-loop-total-space-connected-double-cover-𝕊¹ : free-loop (Σ 𝕊¹ P)
  free-loop-total-space-connected-double-cover-𝕊¹ =
    ( base-total-space-connected-double-cover-𝕊¹ ,
      loop-total-space-connected-double-cover-𝕊¹)
```

## Properties

### Maps out of `Fin 2` that are invariant under the successor map are free loops

```agda
module _
  {l : Level} (Z : UU l)
  where

  pair-of-opposite-identifications : UU l
  pair-of-opposite-identifications =
    Σ (Z × Z) (λ z → (pr1 z ＝ pr2 z) × (pr2 z ＝ pr1 z))

  free-loop-pair-of-opposite-identifications :
    pair-of-opposite-identifications → free-loop Z
  free-loop-pair-of-opposite-identifications ((z , z') , (p , q)) = (z , p ∙ q)

  pair-of-opposite-identifications-free-loop :
    free-loop Z → pair-of-opposite-identifications
  pair-of-opposite-identifications-free-loop (z , l) = ((z , z) , (refl , l))

  is-retraction-pair-of-opposite-identifications-free-loop :
    pair-of-opposite-identifications-free-loop ∘
    free-loop-pair-of-opposite-identifications ~
    id
  is-retraction-pair-of-opposite-identifications-free-loop
    ((z , .z) , (refl , q)) =
    refl

  is-equiv-free-loop-pair-of-opposite-identifications :
    is-equiv free-loop-pair-of-opposite-identifications
  is-equiv-free-loop-pair-of-opposite-identifications =
    is-equiv-is-invertible
      ( pair-of-opposite-identifications-free-loop)
      ( refl-htpy)
      ( is-retraction-pair-of-opposite-identifications-free-loop)

  abstract
    is-equiv-free-loop-fixed-map-succ-Fin-2 :
      is-equiv (free-loop-fixed-map-succ-Fin-2 Z)
    is-equiv-free-loop-fixed-map-succ-Fin-2 =
      is-equiv-comp
        ( free-loop-pair-of-opposite-identifications)
        ( map-Σ
          ( λ z → (pr1 z ＝ pr2 z) × (pr2 z ＝ pr1 z))
          ( ev-zero-one-Fin-2 (λ _ → Z))
          ( λ g → ev-zero-one-Fin-2 (λ x → g x ＝ g (succ-Fin 2 x))))
        ( is-equiv-map-Σ
          ( λ z → (pr1 z ＝ pr2 z) × (pr2 z ＝ pr1 z))
          ( universal-property-Fin-2)
          ( λ g →
            dependent-universal-property-Fin-2
              ( λ x → g x ＝ g (succ-Fin 2 x))))
        ( is-equiv-free-loop-pair-of-opposite-identifications)
```

### The total space of a connected double cover of the circle has the universal property of the circle

```agda
module _
  {l1 : Level} (P : 𝕊¹ → UU l1) (e : Fin 2 ≃ P base-𝕊¹)
  (H :
    coherence-square-maps
      ( succ-Fin 2)
      ( map-equiv e)
      ( map-equiv e)
      ( tr P loop-𝕊¹))
  where

  module _
    {l2 : Level} (Z : UU l2)
    where

    fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ :
      fixed-map-tr-loop-𝕊¹ P Z → fixed-map-succ-Fin-2 Z
    fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ =
      map-Σ
        ( λ g → g ~ g ∘ succ-Fin 2)
        ( precomp (map-equiv e) Z)
        ( λ f K x → K (map-equiv e x) ∙ ap f (H x))

    abstract
      is-equiv-fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ :
        is-equiv fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹
      is-equiv-fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ =
        is-equiv-map-Σ
          ( λ g → g ~ g ∘ succ-Fin 2)
          ( is-equiv-precomp-equiv e Z)
          ( λ f →
            is-equiv-comp
              ( map-Π (λ x → concat' (f (map-equiv e x)) (ap f (H x))))
              ( precomp-Π
                ( map-equiv e)
                ( λ v → f v ＝ f (tr P loop-𝕊¹ v)))
              ( is-equiv-precomp-Π-is-equiv
                ( is-equiv-map-equiv e)
                ( λ v → f v ＝ f (tr P loop-𝕊¹ v)))
              ( is-equiv-map-Π-is-fiberwise-equiv
                ( λ x → is-equiv-concat' (f (map-equiv e x)) (ap f (H x)))))

    compute-ap-segment-total-space-connected-double-cover-𝕊¹ :
      (k : Σ 𝕊¹ P → Z) (x : Fin 2) →
      ap k (segment-total-space-connected-double-cover-𝕊¹ P e H x) ＝
      ap k (eq-pair-Σ loop-𝕊¹ refl) ∙ ap (λ v → k (base-𝕊¹ , v)) (H x)
    compute-ap-segment-total-space-connected-double-cover-𝕊¹ k x =
      ( ap-concat k (eq-pair-Σ loop-𝕊¹ refl) (ap (pair base-𝕊¹) (H x))) ∙
      ( ap
        ( ap k (eq-pair-Σ loop-𝕊¹ refl) ∙_)
        ( inv (ap-comp k (pair base-𝕊¹) (H x))))

    htpy-ev-free-loop-total-space-connected-double-cover-𝕊¹ :
      ev-free-loop (free-loop-total-space-connected-double-cover-𝕊¹ P e H) Z ~
      ( free-loop-fixed-map-succ-Fin-2 Z) ∘
      ( fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹) ∘
      ( ev-flattening-𝕊¹ P Z)
    htpy-ev-free-loop-total-space-connected-double-cover-𝕊¹ k =
      eq-pair-eq-fiber
        ( ( ap-concat k
            ( segment-total-space-connected-double-cover-𝕊¹ P e H (zero-Fin 1))
            ( segment-total-space-connected-double-cover-𝕊¹ P e H
              ( one-Fin 1))) ∙
          ( ap-binary
            ( _∙_)
            ( compute-ap-segment-total-space-connected-double-cover-𝕊¹ k
              ( zero-Fin 1))
            ( compute-ap-segment-total-space-connected-double-cover-𝕊¹ k
              ( one-Fin 1))))

  abstract
    universal-property-circle-total-space-connected-double-cover-𝕊¹ :
      universal-property-circle
        ( free-loop-total-space-connected-double-cover-𝕊¹ P e H)
    universal-property-circle-total-space-connected-double-cover-𝕊¹ Z =
      is-equiv-htpy
        ( ( free-loop-fixed-map-succ-Fin-2 Z) ∘
          ( fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ Z) ∘
          ( ev-flattening-𝕊¹ P Z))
        ( htpy-ev-free-loop-total-space-connected-double-cover-𝕊¹ Z)
        ( is-equiv-comp
          ( free-loop-fixed-map-succ-Fin-2 Z)
          ( fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ Z ∘ ev-flattening-𝕊¹ P Z)
          ( is-equiv-comp
            ( fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ Z)
            ( ev-flattening-𝕊¹ P Z)
            ( is-equiv-ev-flattening-𝕊¹ P Z)
            ( is-equiv-fixed-map-succ-Fin-2-fixed-map-tr-loop-𝕊¹ Z))
          ( is-equiv-free-loop-fixed-map-succ-Fin-2 Z))
```

### The total space of a connected double cover of the circle is the circle

```agda
  map-compute-total-space-connected-double-cover-𝕊¹ : 𝕊¹ → Σ 𝕊¹ P
  map-compute-total-space-connected-double-cover-𝕊¹ =
    map-apply-universal-property-𝕊¹
      ( base-total-space-connected-double-cover-𝕊¹ P e H)
      ( loop-total-space-connected-double-cover-𝕊¹ P e H)

  is-equiv-map-compute-total-space-connected-double-cover-𝕊¹ :
    is-equiv map-compute-total-space-connected-double-cover-𝕊¹
  is-equiv-map-compute-total-space-connected-double-cover-𝕊¹ =
    is-equiv-Eq-ev-free-loop-universal-property-circle
      ( free-loop-𝕊¹)
      ( map-compute-total-space-connected-double-cover-𝕊¹)
      ( universal-property-𝕊¹)
      ( free-loop-total-space-connected-double-cover-𝕊¹ P e H)
      ( pr2
        ( apply-universal-property-𝕊¹
          ( base-total-space-connected-double-cover-𝕊¹ P e H)
          ( loop-total-space-connected-double-cover-𝕊¹ P e H)))
      ( universal-property-circle-total-space-connected-double-cover-𝕊¹)

  compute-total-space-connected-double-cover-𝕊¹ : 𝕊¹ ≃ Σ 𝕊¹ P
  compute-total-space-connected-double-cover-𝕊¹ =
    ( map-compute-total-space-connected-double-cover-𝕊¹ ,
      is-equiv-map-compute-total-space-connected-double-cover-𝕊¹)
```

### The projection of a connected double cover of the circle is the degree two map

```agda
module _
  {l1 l2 : Level} {A : UU l1} {B : A → UU l2}
  where

  compute-ap-pr1-concat-ap-pair :
    {s : Σ A B} {a : A} {y y' : B a} (q : s ＝ (a , y)) (r : y ＝ y') →
    ap pr1 (q ∙ ap (pair a) r) ＝ ap pr1 q
  compute-ap-pr1-concat-ap-pair q refl = ap (ap pr1) right-unit

module _
  {l : Level} {Z : UU l}
  where

  concat-inv-coherence-square-Id :
    {x y z : Z} (u : x ＝ x) (v : y ＝ y) (a : x ＝ z) (c : y ＝ z)
    (ω : z ＝ z) →
    u ∙ a ＝ a ∙ ω → v ∙ c ＝ c ∙ ω → u ∙ (a ∙ inv c) ＝ (a ∙ inv c) ∙ v
  concat-inv-coherence-square-Id u v refl refl ω S T =
    S ∙ inv T ∙ right-unit

module _
  {l1 : Level} (P : 𝕊¹ → UU l1) (e : Fin 2 ≃ P base-𝕊¹)
  (H :
    coherence-square-maps
      ( succ-Fin 2)
      ( map-equiv e)
      ( map-equiv e)
      ( tr P loop-𝕊¹))
  where

  compute-ap-pr1-loop-total-space-connected-double-cover-𝕊¹ :
    ap pr1 (loop-total-space-connected-double-cover-𝕊¹ P e H) ＝
    loop-𝕊¹ ∙ loop-𝕊¹
  compute-ap-pr1-loop-total-space-connected-double-cover-𝕊¹ =
    ( ap-concat pr1
      ( segment-total-space-connected-double-cover-𝕊¹ P e H (zero-Fin 1))
      ( segment-total-space-connected-double-cover-𝕊¹ P e H (one-Fin 1))) ∙
    ( ap-binary
      ( _∙_)
      ( ( compute-ap-pr1-concat-ap-pair
          ( eq-pair-Σ loop-𝕊¹ refl)
          ( H (zero-Fin 1))) ∙
        ( ap-pr1-eq-pair-Σ loop-𝕊¹ refl))
      ( ( compute-ap-pr1-concat-ap-pair
          ( eq-pair-Σ loop-𝕊¹ refl)
          ( H (one-Fin 1))) ∙
        ( ap-pr1-eq-pair-Σ loop-𝕊¹ refl)))

  abstract
    htpy-pr1-map-compute-total-space-connected-double-cover-𝕊¹ :
      pr1 ∘ map-compute-total-space-connected-double-cover-𝕊¹ P e H ~
      power-int-𝕊¹ (int-ℕ 2)
    htpy-pr1-map-compute-total-space-connected-double-cover-𝕊¹ =
      map-inv-equiv
        ( equiv-Eq-free-loop-htpy-𝕊¹
          ( pr1 ∘ map-compute-total-space-connected-double-cover-𝕊¹ P e H)
          ( power-int-𝕊¹ (int-ℕ 2)))
        ( ( ( ap pr1
              ( base-universal-property-𝕊¹
                ( base-total-space-connected-double-cover-𝕊¹ P e H)
                ( loop-total-space-connected-double-cover-𝕊¹ P e H))) ∙
            ( inv (compute-base-power-int-𝕊¹ (int-ℕ 2)))) ,
          ( concat-inv-coherence-square-Id
            ( ap
              ( pr1 ∘ map-compute-total-space-connected-double-cover-𝕊¹ P e H)
              ( loop-𝕊¹))
            ( ap (power-int-𝕊¹ (int-ℕ 2)) loop-𝕊¹)
            ( ap pr1
              ( base-universal-property-𝕊¹
                ( base-total-space-connected-double-cover-𝕊¹ P e H)
                ( loop-total-space-connected-double-cover-𝕊¹ P e H)))
            ( compute-base-power-int-𝕊¹ (int-ℕ 2))
            ( loop-𝕊¹ ∙ loop-𝕊¹)
            ( ( map-coherence-square-ap-Id pr1
                ( loop-𝕊¹)
                ( base-universal-property-𝕊¹
                  ( base-total-space-connected-double-cover-𝕊¹ P e H)
                  ( loop-total-space-connected-double-cover-𝕊¹ P e H))
                ( base-universal-property-𝕊¹
                  ( base-total-space-connected-double-cover-𝕊¹ P e H)
                  ( loop-total-space-connected-double-cover-𝕊¹ P e H))
                ( loop-total-space-connected-double-cover-𝕊¹ P e H)
                ( loop-universal-property-𝕊¹
                  ( base-total-space-connected-double-cover-𝕊¹ P e H)
                  ( loop-total-space-connected-double-cover-𝕊¹ P e H))) ∙
              ( ap
                ( ap pr1
                  ( base-universal-property-𝕊¹
                    ( base-total-space-connected-double-cover-𝕊¹ P e H)
                    ( loop-total-space-connected-double-cover-𝕊¹ P e H)) ∙_)
                ( compute-ap-pr1-loop-total-space-connected-double-cover-𝕊¹)))
            ( compute-loop-power-int-𝕊¹ (int-ℕ 2))))
```
