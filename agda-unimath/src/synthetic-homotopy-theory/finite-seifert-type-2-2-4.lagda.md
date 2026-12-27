# The finite Seifert type `M(2 , 2 , 4)`

```agda
module synthetic-homotopy-theory.finite-seifert-type-2-2-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.difference-integers
open import elementary-number-theory.integers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.double-mobius-band
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.inversion-mapping-torus-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.universal-property-pushouts
open import synthetic-homotopy-theory.wedges-of-pointed-types
```

</details>

## Idea

The
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2 , 2 , 4)` is equivalent to the type obtained from the product of the pants
graph with the [circle](synthetic-homotopy-theory.circle.md) by three
successive fillings. The
first two fillings yield a
[pushout](synthetic-homotopy-theory.pushouts.md) of two circles along two maps
of degree two, which is equivalent to the
[inversion mapping torus](synthetic-homotopy-theory.inversion-mapping-torus-circle.md)
`K` of the circle, i.e., to the Klein bottle. Hence `M(2 , 2 , 4)` is a pushout

```text
           f             g
    K <-------- 𝕊¹ × 𝕊¹ --------> 𝕊¹.
```

After composing with the
[shear map](synthetic-homotopy-theory.maps-out-of-torus.md) of the torus, the
map `f` has the pair of loops `(j ∙ j , r)`, where `j` is the base loop and `r`
is the fiber loop of `K`, and the map `g` has the pair of loops
`(loop⁴ , loop)`.

To see this, we first determine the pair of loops of the third boundary torus
in the second filling of an arbitrary finite Seifert type `M(p , q , r)`. Write
`x` and `y` for the loops of the two circles in the second filling, where `y`
is transported to the base point of `x` along the identification `γ` given by
the pushout. Then the third boundary torus has the pair of loops
`((x ∙ y)⁻¹ , xᵖ)`.

## Properties

### Lemmas on commuting squares of identifications

We state the following lemmas for identifications with arbitrary end points, so
that they can be proven by identification elimination.

```agda
module _
  {l1 l2 : Level} {W : UU l1} {Q : UU l2} (ψ : W → Q)
  where

  coherence-square-ap-inv-word-Id :
    {w₀ w₁ w₂ w₃ w₄ : W}
    (a : w₀ ＝ w₁) (g : w₁ ＝ w₂) (c : w₂ ＝ w₃) (g' : w₄ ＝ w₃)
    {z₀ z₁ z₂ z₃ z₄ : Q}
    (κ₀ : ψ w₀ ＝ z₀) (x : z₀ ＝ z₁) (κ₁ : ψ w₁ ＝ z₁)
    (F1 : ap ψ a ∙ κ₁ ＝ κ₀ ∙ x)
    (γ : z₁ ＝ z₂) (κ₂ : ψ w₂ ＝ z₂) (F2 : ap ψ g ∙ κ₂ ＝ κ₁ ∙ γ)
    (y : z₂ ＝ z₃) (κ₃ : ψ w₃ ＝ z₃) (F3 : ap ψ c ∙ κ₃ ＝ κ₂ ∙ y)
    (κ₄ : ψ w₄ ＝ z₄) (γ' : z₄ ＝ z₃) (F4 : ap ψ g' ∙ κ₃ ＝ κ₄ ∙ γ') →
    ap ψ (inv (a ∙ (g ∙ (c ∙ inv g')))) ∙ κ₀ ＝
    κ₄ ∙ inv (x ∙ (γ ∙ (y ∙ inv γ')))
  coherence-square-ap-inv-word-Id
    refl refl refl refl
    refl refl ._ refl refl ._ refl refl ._ refl refl ._ refl =
    refl

module _
  {l1 l2 l3 l4 : Level} {W : UU l1} {X : UU l2} {P : UU l3} {Q : UU l4}
  (k : W → X) (i : X → P) (j : P → Q)
  where

  coherence-square-glue-pasting-Id :
    {w w' : W} (g : w ＝ w') {a : P} (G₁ : a ＝ i (k w))
    {b : Q} (G₂ : j (i (k w')) ＝ b)
    {z₁ z₂ : Q} (M₁ : j a ＝ z₁) (M₂ : b ＝ z₂) →
    ap (j ∘ i ∘ k) g ∙ (G₂ ∙ M₂) ＝
    ( inv (ap j G₁) ∙ M₁) ∙
    ( inv M₁ ∙ (((ap j (G₁ ∙ ap i (ap k g)) ∙ G₂) ∙ refl) ∙ M₂))
  coherence-square-glue-pasting-Id refl refl refl refl refl = refl
```

### The loops of the two circles in the second filling

```agda
module _
  (p q : ℤ)
  where

  left-circle-second-filling-finite-Seifert-type :
    𝕊¹ → second-filling-finite-Seifert-type p q
  left-circle-second-filling-finite-Seifert-type =
    inl-second-filling-finite-Seifert-type p q ∘
    inl-first-filling-finite-Seifert-type p

  right-circle-second-filling-finite-Seifert-type :
    𝕊¹ → second-filling-finite-Seifert-type p q
  right-circle-second-filling-finite-Seifert-type =
    inr-second-filling-finite-Seifert-type p q

  left-loop-second-filling-finite-Seifert-type :
    left-circle-second-filling-finite-Seifert-type base-𝕊¹ ＝
    left-circle-second-filling-finite-Seifert-type base-𝕊¹
  left-loop-second-filling-finite-Seifert-type =
    ap left-circle-second-filling-finite-Seifert-type loop-𝕊¹

  right-loop-second-filling-finite-Seifert-type :
    right-circle-second-filling-finite-Seifert-type base-𝕊¹ ＝
    right-circle-second-filling-finite-Seifert-type base-𝕊¹
  right-loop-second-filling-finite-Seifert-type =
    ap right-circle-second-filling-finite-Seifert-type loop-𝕊¹

  glue-base-second-filling-finite-Seifert-type :
    left-circle-second-filling-finite-Seifert-type base-𝕊¹ ＝
    right-circle-second-filling-finite-Seifert-type base-𝕊¹
  glue-base-second-filling-finite-Seifert-type =
    change-of-base-Id
      ( left-map-span-circles-second-filling-finite-Seifert-type p q)
      ( right-map-span-circles-second-filling-finite-Seifert-type p q)
      ( left-circle-second-filling-finite-Seifert-type)
      ( right-circle-second-filling-finite-Seifert-type)
      ( compute-base-unit-map-torus-𝕊¹ p)
      ( compute-base-unit-map-torus-𝕊¹ q)
      ( coherence-square-cocone
        ( left-map-span-circles-second-filling-finite-Seifert-type p q)
        ( right-map-span-circles-second-filling-finite-Seifert-type p q)
        ( cocone-second-filling-finite-Seifert-type p q)
        ( base-𝕊¹))

  map-pants-graph-second-filling-finite-Seifert-type :
    pants-graph → second-filling-finite-Seifert-type p q
  map-pants-graph-second-filling-finite-Seifert-type w =
    map-product-pants-graph-second-filling-finite-Seifert-type p q
      ( w , base-𝕊¹)

  htpy-first-boundary-map-second-filling-finite-Seifert-type :
    map-pants-graph-second-filling-finite-Seifert-type ∘
    first-boundary-map-pants-graph ~
    left-circle-second-filling-finite-Seifert-type
  htpy-first-boundary-map-second-filling-finite-Seifert-type u =
    ( inv
      ( ap
        ( inl-second-filling-finite-Seifert-type p q)
        ( glue-first-filling-finite-Seifert-type p (u , base-𝕊¹)))) ∙
    ( ap
      ( left-circle-second-filling-finite-Seifert-type)
      ( compute-left-circle-unit-map-torus-𝕊¹ p u))

  htpy-second-boundary-map-second-filling-finite-Seifert-type :
    map-pants-graph-second-filling-finite-Seifert-type ∘
    second-boundary-map-pants-graph ~
    right-circle-second-filling-finite-Seifert-type
  htpy-second-boundary-map-second-filling-finite-Seifert-type u =
    ( glue-second-filling-finite-Seifert-type p q (u , base-𝕊¹)) ∙
    ( ap
      ( right-circle-second-filling-finite-Seifert-type)
      ( compute-left-circle-unit-map-torus-𝕊¹ q u))

  coherence-glue-base-second-filling-finite-Seifert-type :
    ap
      ( map-pants-graph-second-filling-finite-Seifert-type)
      ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type) ∙
    htpy-second-boundary-map-second-filling-finite-Seifert-type base-𝕊¹ ＝
    htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹ ∙
    glue-base-second-filling-finite-Seifert-type
  coherence-glue-base-second-filling-finite-Seifert-type =
    coherence-square-glue-pasting-Id
      ( λ w → (w , base-𝕊¹))
      ( inr-first-filling-finite-Seifert-type p)
      ( inl-second-filling-finite-Seifert-type p q)
      ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)
      ( glue-first-filling-finite-Seifert-type p (base-𝕊¹ , base-𝕊¹))
      ( glue-second-filling-finite-Seifert-type p q (base-𝕊¹ , base-𝕊¹))
      ( ap
        ( left-circle-second-filling-finite-Seifert-type)
        ( compute-base-unit-map-torus-𝕊¹ p))
      ( ap
        ( right-circle-second-filling-finite-Seifert-type)
        ( compute-base-unit-map-torus-𝕊¹ q))
```

### The pair of loops of the third boundary torus in the second filling

```agda
  third-loop-second-filling-finite-Seifert-type :
    left-circle-second-filling-finite-Seifert-type base-𝕊¹ ＝
    left-circle-second-filling-finite-Seifert-type base-𝕊¹
  third-loop-second-filling-finite-Seifert-type =
    inv
      ( ( left-loop-second-filling-finite-Seifert-type) ∙
        ( ( glue-base-second-filling-finite-Seifert-type) ∙
          ( ( right-loop-second-filling-finite-Seifert-type) ∙
            ( inv glue-base-second-filling-finite-Seifert-type))))

  coherence-third-loop-second-filling-finite-Seifert-type :
    ap map-pants-graph-second-filling-finite-Seifert-type
      ( third-loop-pants-graph) ∙
    htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹ ＝
    htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹ ∙
    third-loop-second-filling-finite-Seifert-type
  coherence-third-loop-second-filling-finite-Seifert-type =
    coherence-square-ap-inv-word-Id
      ( map-pants-graph-second-filling-finite-Seifert-type)
      ( first-loop-pants-graph)
      ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)
      ( ap second-boundary-map-pants-graph loop-𝕊¹)
      ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)
      ( htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹)
      ( left-loop-second-filling-finite-Seifert-type)
      ( htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹)
      ( ( ap
          ( _∙ htpy-first-boundary-map-second-filling-finite-Seifert-type
            ( base-𝕊¹))
          ( inv
            ( ap-comp
              ( map-pants-graph-second-filling-finite-Seifert-type)
              ( first-boundary-map-pants-graph)
              ( loop-𝕊¹)))) ∙
        ( inv
          ( nat-htpy
            ( htpy-first-boundary-map-second-filling-finite-Seifert-type)
            ( loop-𝕊¹))))
      ( glue-base-second-filling-finite-Seifert-type)
      ( htpy-second-boundary-map-second-filling-finite-Seifert-type base-𝕊¹)
      ( coherence-glue-base-second-filling-finite-Seifert-type)
      ( right-loop-second-filling-finite-Seifert-type)
      ( htpy-second-boundary-map-second-filling-finite-Seifert-type base-𝕊¹)
      ( ( ap
          ( _∙ htpy-second-boundary-map-second-filling-finite-Seifert-type
            ( base-𝕊¹))
          ( inv
            ( ap-comp
              ( map-pants-graph-second-filling-finite-Seifert-type)
              ( second-boundary-map-pants-graph)
              ( loop-𝕊¹)))) ∙
        ( inv
          ( nat-htpy
            ( htpy-second-boundary-map-second-filling-finite-Seifert-type)
            ( loop-𝕊¹))))
      ( htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹)
      ( glue-base-second-filling-finite-Seifert-type)
      ( coherence-glue-base-second-filling-finite-Seifert-type)

  Eq-pair-of-loops-left-map-span-third-filling-finite-Seifert-type :
    (r : ℤ) →
    Eq-pair-of-loops-map-torus
      ( left-map-span-third-filling-finite-Seifert-type p q r)
      ( left-circle-second-filling-finite-Seifert-type base-𝕊¹)
      ( third-loop-second-filling-finite-Seifert-type)
      ( ap
        ( left-circle-second-filling-finite-Seifert-type)
        ( power-int-Ω p 𝕊¹-Pointed-Type loop-𝕊¹))
  Eq-pair-of-loops-left-map-span-third-filling-finite-Seifert-type r =
    Eq-pair-of-loops-map-torus-htpy
      ( left-map-span-third-filling-finite-Seifert-type p q r)
      ( map-pants-graph-second-filling-finite-Seifert-type ∘
        third-boundary-map-pants-graph)
      ( left-circle-second-filling-finite-Seifert-type ∘
        left-map-span-circles-second-filling-finite-Seifert-type p q)
      ( refl-htpy)
      ( λ t →
        ( ap
          ( λ w →
            map-product-pants-graph-second-filling-finite-Seifert-type p q
              ( w , t))
          ( compute-base-third-boundary-map-pants-graph)) ∙
        ( inv
          ( ap
            ( inl-second-filling-finite-Seifert-type p q)
            ( glue-first-filling-finite-Seifert-type p (base-𝕊¹ , t)))))
      ( ( ap
          ( map-pants-graph-second-filling-finite-Seifert-type)
          ( compute-base-third-boundary-map-pants-graph)) ∙
        ( htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹))
      ( ap
        ( left-circle-second-filling-finite-Seifert-type)
        ( compute-base-unit-map-torus-𝕊¹ p))
      ( vertical-concat-coherence-square-Id
        ( ap
          ( map-pants-graph-second-filling-finite-Seifert-type ∘
            third-boundary-map-pants-graph)
          ( loop-𝕊¹))
        ( ap
          ( map-pants-graph-second-filling-finite-Seifert-type)
          ( compute-base-third-boundary-map-pants-graph))
        ( ap
          ( map-pants-graph-second-filling-finite-Seifert-type)
          ( compute-base-third-boundary-map-pants-graph))
        ( ap
          ( map-pants-graph-second-filling-finite-Seifert-type)
          ( third-loop-pants-graph))
        ( htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹)
        ( htpy-first-boundary-map-second-filling-finite-Seifert-type base-𝕊¹)
        ( third-loop-second-filling-finite-Seifert-type)
        ( map-coherence-square-ap-Id
          ( map-pants-graph-second-filling-finite-Seifert-type)
          ( loop-𝕊¹)
          ( compute-base-third-boundary-map-pants-graph)
          ( compute-base-third-boundary-map-pants-graph)
          ( third-loop-pants-graph)
          ( compute-loop-third-boundary-map-pants-graph))
        ( coherence-third-loop-second-filling-finite-Seifert-type))
      ( map-coherence-square-ap-Id
        ( left-circle-second-filling-finite-Seifert-type)
        ( loop-𝕊¹)
        ( compute-base-unit-map-torus-𝕊¹ p)
        ( compute-base-unit-map-torus-𝕊¹ p)
        ( power-int-Ω p 𝕊¹-Pointed-Type loop-𝕊¹)
        ( compute-loop-right-circle-unit-map-torus-𝕊¹ p))
      ( inv
        ( assoc
          ( ap
            ( map-pants-graph-second-filling-finite-Seifert-type)
            ( compute-base-third-boundary-map-pants-graph))
          ( inv
            ( ap
              ( inl-second-filling-finite-Seifert-type p q)
              ( glue-first-filling-finite-Seifert-type p
                ( base-𝕊¹ , base-𝕊¹))))
          ( ap
            ( left-circle-second-filling-finite-Seifert-type)
            ( compute-base-unit-map-torus-𝕊¹ p))))
```

### The second filling of `M(2 , 2 , r)` is equivalent to the inversion mapping torus of the circle

```agda
pair-of-free-loops-with-equal-squares-second-filling-finite-Seifert-type-2-2 :
  pair-of-free-loops-with-equal-squares
    ( second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
pair-of-free-loops-with-equal-squares-second-filling-finite-Seifert-type-2-2 =
  pair-of-free-loops-with-equal-squares-cocone
    ( left-map-span-circles-second-filling-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2))
    ( right-map-span-circles-second-filling-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2))
    ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( cocone-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))

map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2 :
  second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) →
  inversion-mapping-torus-𝕊¹
map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2 =
  map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹
    ( left-map-span-circles-second-filling-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2))
    ( right-map-span-circles-second-filling-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2))
    ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( cocone-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
    ( up-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))

is-equiv-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2 :
  is-equiv map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2
is-equiv-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2 =
  is-equiv-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹
    ( left-map-span-circles-second-filling-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2))
    ( right-map-span-circles-second-filling-finite-Seifert-type
      ( int-ℕ 2)
      ( int-ℕ 2))
    ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
    ( cocone-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
    ( up-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))

compute-inverted-free-loop-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2 :
  map-inverted-free-loop
    ( map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)
    ( inverted-free-loop-pair-of-free-loops-with-equal-squares
      ( pair-of-free-loops-with-equal-squares-second-filling-finite-Seifert-type-2-2)) ＝
  inverted-free-loop-inversion-mapping-torus-𝕊¹
compute-inverted-free-loop-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2 =
  ( inv
    ( naturality-inverted-free-loop-pair-of-free-loops-with-equal-squares
      ( map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)
      ( pair-of-free-loops-with-equal-squares-second-filling-finite-Seifert-type-2-2))) ∙
  ( ( ap
      ( inverted-free-loop-pair-of-free-loops-with-equal-squares)
      ( inv
        ( naturality-pair-of-free-loops-with-equal-squares-cocone
          ( left-map-span-circles-second-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 2))
          ( right-map-span-circles-second-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 2))
          ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
          ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
          ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
          ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
          ( cocone-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
          ( map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)))) ∙
    ( compute-inverted-free-loop-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹
      ( left-map-span-circles-second-filling-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2))
      ( right-map-span-circles-second-filling-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2))
      ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( compute-base-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( compute-loop-right-circle-unit-map-torus-𝕊¹ (int-ℕ 2))
      ( cocone-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
      ( up-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))))
```

### The finite Seifert type `M(2 , 2 , 4)` is a pushout of the inversion mapping torus and the circle

```agda
left-map-span-third-filling-finite-Seifert-type-2-2-4 :
  𝕊¹ × 𝕊¹ → second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2)
left-map-span-third-filling-finite-Seifert-type-2-2-4 =
  left-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4)

right-map-span-third-filling-finite-Seifert-type-2-2-4 : 𝕊¹ × 𝕊¹ → 𝕊¹
right-map-span-third-filling-finite-Seifert-type-2-2-4 =
  right-map-span-third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4)

left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 :
  𝕊¹ × 𝕊¹ → inversion-mapping-torus-𝕊¹
left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 =
  ( map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2) ∘
  ( left-map-span-third-filling-finite-Seifert-type-2-2-4) ∘
  ( shear-torus)

right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 :
  𝕊¹ × 𝕊¹ → 𝕊¹
right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 =
  ( right-map-span-third-filling-finite-Seifert-type-2-2-4) ∘
  ( shear-torus)

cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4 :
  cocone
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( third-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4))
cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4 =
  comp-cocone-hom-span
    ( left-map-span-third-filling-finite-Seifert-type-2-2-4)
    ( right-map-span-third-filling-finite-Seifert-type-2-2-4)
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( map-inv-is-equiv
      ( is-equiv-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2))
    ( id)
    ( shear-torus)
    ( cocone-pushout
      ( left-map-span-third-filling-finite-Seifert-type-2-2-4)
      ( right-map-span-third-filling-finite-Seifert-type-2-2-4))
    ( ( is-retraction-map-inv-is-equiv
        ( is-equiv-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)) ·r
      ( ( left-map-span-third-filling-finite-Seifert-type-2-2-4) ∘
        ( shear-torus)))
    ( refl-htpy)

up-inversion-mapping-torus-finite-Seifert-type-2-2-4 :
  universal-property-pushout
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( cocone-inversion-mapping-torus-finite-Seifert-type-2-2-4)
up-inversion-mapping-torus-finite-Seifert-type-2-2-4 =
  universal-property-pushout-extended-by-equivalences
    ( left-map-span-third-filling-finite-Seifert-type-2-2-4)
    ( right-map-span-third-filling-finite-Seifert-type-2-2-4)
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( map-inv-is-equiv
      ( is-equiv-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2))
    ( id)
    ( shear-torus)
    ( cocone-pushout
      ( left-map-span-third-filling-finite-Seifert-type-2-2-4)
      ( right-map-span-third-filling-finite-Seifert-type-2-2-4))
    ( up-pushout
      ( left-map-span-third-filling-finite-Seifert-type-2-2-4)
      ( right-map-span-third-filling-finite-Seifert-type-2-2-4))
    ( ( is-retraction-map-inv-is-equiv
        ( is-equiv-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)) ·r
      ( ( left-map-span-third-filling-finite-Seifert-type-2-2-4) ∘
        ( shear-torus)))
    ( refl-htpy)
    ( is-equiv-map-inv-is-equiv
      ( is-equiv-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2))
    ( is-equiv-id)
    ( is-equiv-shear-torus)
```

### The pairs of loops of the two maps in the span

The left map `𝕊¹ × 𝕊¹ → K` has the pair of loops `(j ∙ j , r)`, where `j` is
the base loop and `r` is the fiber loop of the inversion mapping torus. The
right map `𝕊¹ × 𝕊¹ → 𝕊¹` has the pair of loops `(loop⁴ , loop)`.

```agda
Eq-pair-of-loops-left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 :
  Eq-pair-of-loops-map-torus
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( point-inversion-mapping-torus-𝕊¹)
    ( base-loop-inversion-mapping-torus-𝕊¹ ∙
      base-loop-inversion-mapping-torus-𝕊¹)
    ( fiber-loop-inversion-mapping-torus-𝕊¹)
Eq-pair-of-loops-left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 =
  concat-Eq-pair-of-loops-map-torus
    ( left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( map-Eq-pair-of-loops-map-torus
      ( map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)
      ( ( left-map-span-third-filling-finite-Seifert-type-2-2-4) ∘
        ( shear-torus))
      ( Eq-pair-of-loops-map-torus-comp-shear-torus
        ( left-map-span-third-filling-finite-Seifert-type-2-2-4)
        ( tr
          ( Eq-pair-of-loops-map-torus
            ( left-map-span-third-filling-finite-Seifert-type-2-2-4)
            ( left-circle-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 2)
              ( base-𝕊¹))
            ( third-loop-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 2)))
          ( ap-concat
            ( left-circle-second-filling-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 2))
            ( loop-𝕊¹)
            ( loop-𝕊¹))
          ( Eq-pair-of-loops-left-map-span-third-filling-finite-Seifert-type
            ( int-ℕ 2)
            ( int-ℕ 2)
            ( int-ℕ 4)))))
    ( pr1 E)
    ( pr1 (pr2 E))
    ( pr2 (pr2 E))
  where
  E =
    Eq-loops-map-inverted-free-loop-pair-of-free-loops-with-equal-squares
      ( map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)
      ( left-loop-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
      ( right-loop-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
      ( glue-base-second-filling-finite-Seifert-type (int-ℕ 2) (int-ℕ 2))
      ( pr2
        ( pr2
          ( pr2
            ( pair-of-free-loops-with-equal-squares-second-filling-finite-Seifert-type-2-2))))
      ( compute-inverted-free-loop-map-inversion-mapping-torus-second-filling-finite-Seifert-type-2-2)

Eq-pair-of-loops-right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 :
  Eq-pair-of-loops-map-torus
    ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
    ( base-𝕊¹)
    ( power-int-Ω (int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹)
    ( loop-𝕊¹)
Eq-pair-of-loops-right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4 =
  tr
    ( Eq-pair-of-loops-map-torus
      ( right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
      ( base-𝕊¹)
      ( power-int-Ω (int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹))
    ( inv
      ( power-int-add-Ω 𝕊¹-Pointed-Type loop-𝕊¹
        ( int-ℕ 4)
        ( one-ℤ -ℤ int-ℕ 4)))
    ( Eq-pair-of-loops-map-torus-comp-shear-torus
      ( right-map-span-third-filling-finite-Seifert-type-2-2-4)
      ( Eq-pair-of-loops-map-torus-𝕊¹ (one-ℤ -ℤ int-ℕ 4) (int-ℕ 4)))
```
