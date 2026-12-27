# Null-homotopic maps out of the finite Seifert types `M(2 , 3 , r)`

```agda
module synthetic-homotopy-theory.null-homotopic-maps-finite-seifert-types-2-3 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.double-mobius-band
open import synthetic-homotopy-theory.finite-seifert-type-2-2-4
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.homotopies-maps-out-of-torus
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.null-homotopic-maps-out-of-pushouts
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.pushouts
```

</details>

## Idea

Consider an integer `r` and a map `g : M(2 , 3 , r) → D` from the
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2 , 3 , r)` into a [1-type](foundation-core.1-types.md). If the restriction
of `g` to the third filling circle is
[null-homotopic](foundation.null-homotopic-maps.md), then `g` is
null-homotopic.

Indeed, the second filling of `M(2 , 3 , r)` is a pushout of two circles with
loops `x` and `y` and an identification `γ` between their base points such
that `x² ∙ γ ＝ γ ∙ y³`, and the third boundary torus has the
[pair of loops](synthetic-homotopy-theory.maps-out-of-torus.md)
`((x ∙ γ ∙ y ∙ γ⁻¹)⁻¹ , x²)` in the second filling. Since the third filling
circle is glued to this torus, the map `g` sends both loops of the torus to
reflexivity. Write `X`, `Y` and `Γ` for the images of `x`, `y` and `γ` under
`g`. Then `X ∙ Γ ∙ Y ∙ Γ⁻¹`, `X²` and `Y³` are reflexivity. Hence `X` is the
inverse of `Γ ∙ Y ∙ Γ⁻¹`, so that `Y²` is reflexivity, and therefore so are `Y`
and `X`. It follows that `g` is null-homotopic on both circles. Since the
circle and the torus are [0-connected](foundation.0-connected-types.md), `g` is
[null-homotopic on the second filling and on its pushout with the third filling circle](synthetic-homotopy-theory.null-homotopic-maps-out-of-pushouts.md).

## Properties

### Lemmas on identifications

```agda
module _
  {l : Level} {D : UU l} {d : D}
  where

  is-refl-loop-is-refl-square-is-refl-cube-Ω :
    (Y : d ＝ d) → Y ∙ Y ＝ refl → (Y ∙ Y) ∙ Y ＝ refl → Y ＝ refl
  is-refl-loop-is-refl-square-is-refl-cube-Ω Y b c = ap (_∙ Y) (inv b) ∙ c

  is-refl-loops-eq-is-refl-square-is-refl-cube-Ω :
    (X Y : d ＝ d) → X ＝ Y → X ∙ X ＝ refl → (Y ∙ Y) ∙ Y ＝ refl →
    (X ＝ refl) × (Y ＝ refl)
  is-refl-loops-eq-is-refl-square-is-refl-cube-Ω X .X refl b c =
    ( is-refl-loop-is-refl-square-is-refl-cube-Ω X b c ,
      is-refl-loop-is-refl-square-is-refl-cube-Ω X b c)

  is-refl-loops-is-refl-concat-is-refl-square-is-refl-cube-Ω :
    (X Y : d ＝ d) → X ∙ Y ＝ refl → X ∙ X ＝ refl → (Y ∙ Y) ∙ Y ＝ refl →
    (X ＝ refl) × (Y ＝ refl)
  is-refl-loops-is-refl-concat-is-refl-square-is-refl-cube-Ω X Y a b c =
    is-refl-loops-eq-is-refl-square-is-refl-cube-Ω X Y
      ( is-injective-concat X (b ∙ inv a))
      ( b)
      ( c)

module _
  {l1 l2 : Level} {Q : UU l1} {D : UU l2} (ψ : Q → D)
  where

  is-refl-ap-is-refl-ap-inv :
    {a : Q} (p : a ＝ a) → ap ψ (inv p) ＝ refl → ap ψ p ＝ refl
  is-refl-ap-is-refl-ap-inv p k =
    inv (inv-inv (ap ψ p)) ∙ ap inv (inv (ap-inv ψ p) ∙ k)

  is-refl-ap-loops-is-refl-ap-inv-word :
    {a b : Q} (x : a ＝ a) (γ : a ＝ b) (y : b ＝ b)
    (u : a ＝ a) (v : b ＝ b) → u ＝ x ∙ x → v ＝ (y ∙ y) ∙ y →
    u ∙ γ ＝ γ ∙ v →
    ap ψ (inv (x ∙ (γ ∙ (y ∙ inv γ)))) ＝ refl →
    ap ψ u ＝ refl →
    (ap ψ x ＝ refl) × (ap ψ y ＝ refl)
  is-refl-ap-loops-is-refl-ap-inv-word x refl y ._ ._ refl refl s k₁ k₂ =
    is-refl-loops-is-refl-concat-is-refl-square-is-refl-cube-Ω
      ( ap ψ x)
      ( ap ψ y)
      ( ( inv (ap-concat ψ x y)) ∙
        ( ap (λ t → ap ψ (x ∙ t)) (inv right-unit)) ∙
        ( is-refl-ap-is-refl-ap-inv (x ∙ (y ∙ refl)) k₁))
      ( inv (ap-concat ψ x x) ∙ k₂)
      ( ( inv
          ( ( ap-concat ψ (y ∙ y) y) ∙
            ( ap (_∙ ap ψ y) (ap-concat ψ y y)))) ∙
        ( ap (ap ψ) (inv s ∙ right-unit)) ∙
        ( k₂))
```

### The two loops of the second filling of `M(p , q , r)`

The loops `x` and `y` of the two circles in the second filling of
`M(p , q , r)` satisfy `xᵖ ∙ γ ＝ γ ∙ yᑫ`.

```agda
module _
  (p q : ℤ)
  where

  coherence-power-int-loops-second-filling-finite-Seifert-type :
    ap
      ( left-circle-second-filling-finite-Seifert-type p q)
      ( power-int-Ω p 𝕊¹-Pointed-Type loop-𝕊¹) ∙
    glue-base-second-filling-finite-Seifert-type p q ＝
    glue-base-second-filling-finite-Seifert-type p q ∙
    ap
      ( right-circle-second-filling-finite-Seifert-type p q)
      ( power-int-Ω q 𝕊¹-Pointed-Type loop-𝕊¹)
  coherence-power-int-loops-second-filling-finite-Seifert-type =
    coherence-change-of-base-Id
      ( left-map-span-circles-second-filling-finite-Seifert-type p q)
      ( right-map-span-circles-second-filling-finite-Seifert-type p q)
      ( left-circle-second-filling-finite-Seifert-type p q)
      ( right-circle-second-filling-finite-Seifert-type p q)
      ( loop-𝕊¹)
      ( compute-base-unit-map-torus-𝕊¹ p)
      ( compute-base-unit-map-torus-𝕊¹ p)
      ( power-int-Ω p 𝕊¹-Pointed-Type loop-𝕊¹)
      ( compute-loop-right-circle-unit-map-torus-𝕊¹ p)
      ( compute-base-unit-map-torus-𝕊¹ q)
      ( compute-base-unit-map-torus-𝕊¹ q)
      ( power-int-Ω q 𝕊¹-Pointed-Type loop-𝕊¹)
      ( compute-loop-right-circle-unit-map-torus-𝕊¹ q)
      ( coherence-square-cocone
        ( left-map-span-circles-second-filling-finite-Seifert-type p q)
        ( right-map-span-circles-second-filling-finite-Seifert-type p q)
        ( cocone-second-filling-finite-Seifert-type p q)
        ( base-𝕊¹))
      ( coherence-square-cocone
        ( left-map-span-circles-second-filling-finite-Seifert-type p q)
        ( right-map-span-circles-second-filling-finite-Seifert-type p q)
        ( cocone-second-filling-finite-Seifert-type p q)
        ( base-𝕊¹))
      ( inv
        ( nat-htpy
          ( coherence-square-cocone
            ( left-map-span-circles-second-filling-finite-Seifert-type p q)
            ( right-map-span-circles-second-filling-finite-Seifert-type p q)
            ( cocone-second-filling-finite-Seifert-type p q))
          ( loop-𝕊¹)))
```

### Maps out of the third filling of `M(2 , 3 , r)` into 1-types

```agda
module _
  (r : ℤ) {l : Level} {D : UU l} (T : is-1-type D)
  (g : third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r → D)
  (N :
    is-null-homotopic-map
      ( g ∘
        inr-pushout
          ( left-map-span-third-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3)
            ( r))
          ( right-map-span-third-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3)
            ( r))))
  where

  map-second-filling-map-third-filling-finite-Seifert-type-2-3 :
    second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) → D
  map-second-filling-map-third-filling-finite-Seifert-type-2-3 =
    g ∘
    inl-pushout
      ( left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
      ( right-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)

  is-null-homotopic-map-left-map-span-third-filling-finite-Seifert-type-2-3 :
    is-null-homotopic-map
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3 ∘
        left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
  is-null-homotopic-map-left-map-span-third-filling-finite-Seifert-type-2-3 =
    is-null-homotopic-map-htpy
      ( g ·l
        glue-pushout
          ( left-map-span-third-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3)
            ( r))
          ( right-map-span-third-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3)
            ( r)))
      ( is-null-homotopic-map-left-comp
        ( right-map-span-third-filling-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( r))
        ( N))

  Eq-pair-of-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3 :
    Eq-pair-of-loops-map-torus
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3 ∘
        left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3
        ( left-circle-second-filling-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( base-𝕊¹)))
      ( ap
        ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
        ( third-loop-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3)))
      ( ap
        ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
        ( ap
          ( left-circle-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
          ( power-int-Ω (int-ℕ 2) 𝕊¹-Pointed-Type loop-𝕊¹)))
  Eq-pair-of-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3 =
    map-Eq-pair-of-loops-map-torus
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
      ( left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
      ( Eq-pair-of-loops-left-map-span-third-filling-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 3)
        ( r))

  is-refl-ap-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3 :
    ( ap
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
      ( left-loop-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3)) ＝
      refl) ×
    ( ap
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
      ( right-loop-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3)) ＝
      refl)
  is-refl-ap-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3 =
    is-refl-ap-loops-is-refl-ap-inv-word
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
      ( left-loop-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
      ( glue-base-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
      ( right-loop-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
      ( ap
        ( left-circle-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
        ( power-int-Ω (int-ℕ 2) 𝕊¹-Pointed-Type loop-𝕊¹))
      ( ap
        ( right-circle-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
        ( power-int-Ω (int-ℕ 3) 𝕊¹-Pointed-Type loop-𝕊¹))
      ( ap-concat
        ( left-circle-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
        ( loop-𝕊¹)
        ( loop-𝕊¹))
      ( ( ap-concat
          ( right-circle-second-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3))
          ( loop-𝕊¹ ∙ loop-𝕊¹)
          ( loop-𝕊¹)) ∙
        ( ap
          ( _∙ right-loop-second-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3))
          ( ap-concat
            ( right-circle-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 3))
            ( loop-𝕊¹)
            ( loop-𝕊¹))))
      ( coherence-power-int-loops-second-filling-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 3))
      ( is-refl-left-loop-is-null-homotopic-map-torus
        ( map-second-filling-map-third-filling-finite-Seifert-type-2-3 ∘
          left-map-span-third-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3)
            ( r))
        ( Eq-pair-of-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3)
        ( is-null-homotopic-map-left-map-span-third-filling-finite-Seifert-type-2-3))
      ( is-refl-right-loop-is-null-homotopic-map-torus
        ( map-second-filling-map-third-filling-finite-Seifert-type-2-3 ∘
          left-map-span-third-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 3)
            ( r))
        ( Eq-pair-of-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3)
        ( is-null-homotopic-map-left-map-span-third-filling-finite-Seifert-type-2-3))

  is-null-homotopic-map-second-filling-map-third-filling-finite-Seifert-type-2-3 :
    is-null-homotopic-map
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
  is-null-homotopic-map-second-filling-map-third-filling-finite-Seifert-type-2-3 =
    is-null-homotopic-map-cocone-is-0-connected
      ( left-map-span-circles-second-filling-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 3))
      ( right-map-span-circles-second-filling-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 3))
      ( cocone-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
      ( up-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3))
      ( base-𝕊¹)
      ( is-0-connected-𝕊¹)
      ( T)
      ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
      ( map-inv-equiv
        ( equiv-eq-refl-ap-loop-is-null-homotopic-map-𝕊¹
          ( map-second-filling-map-third-filling-finite-Seifert-type-2-3 ∘
            left-circle-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 3)))
        ( ( ap-comp
            ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
            ( left-circle-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 3))
            ( loop-𝕊¹)) ∙
          ( pr1
            is-refl-ap-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3)))
      ( map-inv-equiv
        ( equiv-eq-refl-ap-loop-is-null-homotopic-map-𝕊¹
          ( map-second-filling-map-third-filling-finite-Seifert-type-2-3 ∘
            right-circle-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 3)))
        ( ( ap-comp
            ( map-second-filling-map-third-filling-finite-Seifert-type-2-3)
            ( right-circle-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 3))
            ( loop-𝕊¹)) ∙
          ( pr2
            is-refl-ap-loops-map-second-filling-map-third-filling-finite-Seifert-type-2-3)))

  is-null-homotopic-map-third-filling-finite-Seifert-type-2-3 :
    is-null-homotopic-map g
  is-null-homotopic-map-third-filling-finite-Seifert-type-2-3 =
    is-null-homotopic-map-cocone-is-0-connected
      ( left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
      ( right-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
      ( cocone-pushout
        ( left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
        ( right-map-span-third-filling-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( r)))
      ( up-pushout
        ( left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
        ( right-map-span-third-filling-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( r)))
      ( base-𝕊¹ , base-𝕊¹)
      ( is-0-connected-product 𝕊¹ 𝕊¹ is-0-connected-𝕊¹ is-0-connected-𝕊¹)
      ( T)
      ( g)
      ( is-null-homotopic-map-second-filling-map-third-filling-finite-Seifert-type-2-3)
      ( N)
```

### Maps out of `M(2 , 3 , r)` into 1-types

```agda
module _
  (r : ℤ) {l : Level} {D : UU l} (T : is-1-type D)
  (g : finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r → D)
  (N :
    is-null-homotopic-map
      ( g ∘ inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r ∘ inr))
  where

  is-null-homotopic-map-finite-Seifert-type-2-3 : is-null-homotopic-map g
  is-null-homotopic-map-finite-Seifert-type-2-3 =
    is-null-homotopic-map-htpy
      ( λ x →
        ap
          ( g)
          ( inv
            ( is-retraction-map-inv-equiv
              ( compute-third-filling-finite-Seifert-type
                ( int-ℕ 2)
                ( int-ℕ 3)
                ( r))
              ( x))))
      ( is-null-homotopic-map-left-comp
        ( map-compute-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r)
        ( is-null-homotopic-map-third-filling-finite-Seifert-type-2-3 r T
          ( g ∘
            map-inv-equiv
              ( compute-third-filling-finite-Seifert-type
                ( int-ℕ 2)
                ( int-ℕ 3)
                ( r)))
          ( is-null-homotopic-map-htpy
            ( λ t →
              ap
                ( g)
                ( ( ap
                    ( map-inv-equiv
                      ( compute-third-filling-finite-Seifert-type
                        ( int-ℕ 2)
                        ( int-ℕ 3)
                        ( r)))
                    ( inv
                      ( compute-inr-map-compute-third-filling-finite-Seifert-type
                        ( int-ℕ 2)
                        ( int-ℕ 3)
                        ( r)
                        ( inr t)))) ∙
                  ( is-retraction-map-inv-equiv
                    ( compute-third-filling-finite-Seifert-type
                      ( int-ℕ 2)
                      ( int-ℕ 3)
                      ( r))
                    ( inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) r (inr t)))))
            ( N))))
```
