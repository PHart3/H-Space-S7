# The 2-truncation of the finite Seifert type `M(2,2,4)`

```agda
module synthetic-homotopy-theory.2-truncation-finite-seifert-type-2-2-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.connected-maps
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.negated-equality
open import foundation.propositional-truncations
open import foundation.transport-along-identifications
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.unit-type
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.0-connected-double-loop-spaces-families-of-circles
open import synthetic-homotopy-theory.additive-maps-loop-spaces-integers
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.circle-bundle-real-projective-plane
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.connecting-map-hopf-fibration
open import synthetic-homotopy-theory.descent-data-pushouts
open import synthetic-homotopy-theory.double-cover-real-projective-plane
open import synthetic-homotopy-theory.equivalences-descent-data-pushouts
open import synthetic-homotopy-theory.finite-seifert-type-2-2-4
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.inversion-mapping-torus-circle
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.real-projective-plane
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.types-with-0-connected-double-loop-spaces
open import synthetic-homotopy-theory.winding-numbers-loops-circle
```

</details>

## Idea

The 2-[truncation](foundation.truncations.md) of the
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2,2,4)` is a [1-type](foundation-core.1-types.md), i.e., the second homotopy
group of `M(2,2,4)` is trivial. Consequently, the 2-truncation of `M(2,2,4)` is
[equivalent](foundation-core.equivalences.md) to its 1-truncation.

Recall that `M(2,2,4)` is the total space of a
[family of circles](synthetic-homotopy-theory.circle-bundle-real-projective-plane.md)
over the
[real projective plane](synthetic-homotopy-theory.real-projective-plane.md)
`ℝP²`, and that this total space is a
[pushout](synthetic-homotopy-theory.pushouts.md) of the span

```text
       f                g
  K <----- 𝕊¹ × 𝕊¹ -----> 𝕊¹,
```

where the right inclusion `𝕊¹ → Σ ℝP² P` is the inclusion of the fiber over
the point of `ℝP²`. The map `f` has the pair of loops `(j ∙ j , r)` for loops
`r` and `j` of `K` with `(r ∙ j) ∙ r ＝ j`, and the map `g` has the pair of
loops `(loop⁴ , loop)`. Therefore the image `z` of the loop of the fiber
satisfies `(z ∙ j') ∙ z ＝ j'` and `j' ∙ j' ＝ z⁴` for a loop `j'` of the total
space. Conjugation by `j'` inverts `z` and fixes `j' ∙ j'`, so `z⁻⁴ ＝ z⁴` and
hence `z⁸ ＝ refl`. Thus the eighth power of the loop of the fiber is a
nontrivial loop that becomes trivial in the total space.

The claim now follows from the
[criterion](synthetic-homotopy-theory.0-connected-double-loop-spaces-families-of-circles.md)
for families of circles, applied to the
[double cover](synthetic-homotopy-theory.double-cover-real-projective-plane.md)
`S² → ℝP²` and the
[connecting map of the Hopf fibration](synthetic-homotopy-theory.connecting-map-hopf-fibration.md).
This argument replaces the long exact sequence of homotopy groups.

## Lemmas

### Powers of inverses and conjugates of loops

```agda
module _
  {l : Level} (A : Pointed-Type l)
  where

  power-nat-inv-Ω :
    (n : ℕ) (ω : type-Ω A) →
    power-nat-Ω n A (inv ω) ＝ inv (power-nat-Ω n A ω)
  power-nat-inv-Ω zero-ℕ ω = refl
  power-nat-inv-Ω (succ-ℕ n) ω =
    ( ap (_∙ inv ω) (power-nat-inv-Ω n ω)) ∙
    ( inv (distributive-inv-concat ω (power-nat-Ω n A ω))) ∙
    ( ap inv (inv (power-nat-succ-Ω' n A ω)))

module _
  {l : Level} {X : UU l}
  where

  power-nat-tr-type-Ω :
    {x y : X} (p : x ＝ y) (n : ℕ) (ω : x ＝ x) →
    tr-type-Ω p (power-nat-Ω n (X , x) ω) ＝
    power-nat-Ω n (X , y) (tr-type-Ω p ω)
  power-nat-tr-type-Ω refl n ω = refl

  coherence-square-concat-inv-Id :
    {k z z' : X} (L : k ＝ k) (e : k ＝ z) (e' : k ＝ z')
    (ω : z ＝ z) (ω' : z' ＝ z') →
    L ∙ e ＝ e ∙ ω → L ∙ e' ＝ e' ∙ ω' →
    ω ∙ (inv e ∙ e') ＝ (inv e ∙ e') ∙ ω'
  coherence-square-concat-inv-Id L refl refl ω ω' s s' =
    right-unit ∙ (inv s ∙ s')
```

### Loops with `(z ∙ j) ∙ z ＝ j` and `j ∙ j ＝ z⁴`

```agda
module _
  {l : Level} (A : Pointed-Type l) (z j : type-Ω A)
  (a : (z ∙ j) ∙ z ＝ j) (b : j ∙ j ＝ power-nat-Ω 4 A z)
  where

  eq-inv-power-four-loop-inverted-by-conjugation :
    inv (power-nat-Ω 4 A z) ＝ power-nat-Ω 4 A z
  eq-inv-power-four-loop-inverted-by-conjugation =
    ( inv (power-nat-inv-Ω A 4 z)) ∙
    ( ap
      ( power-nat-Ω 4 A)
      ( inv
        ( compute-conjugation-coherence-square-Ω j z (inv z)
          ( right-transpose-eq-concat (z ∙ j) z j a)))) ∙
    ( inv (power-nat-tr-type-Ω j 4 z)) ∙
    ( ap (tr-type-Ω j) (inv b)) ∙
    ( compute-conjugation-coherence-square-Ω j (j ∙ j) (j ∙ j) (assoc j j j)) ∙
    ( b)

  is-refl-power-eight-loop-inverted-by-conjugation :
    power-nat-Ω 8 A z ＝ refl
  is-refl-power-eight-loop-inverted-by-conjugation =
    ( power-nat-add-Ω 4 4 A z) ∙
    ( ap
      ( _∙ power-nat-Ω 4 A z)
      ( inv eq-inv-power-four-loop-inverted-by-conjugation)) ∙
    ( left-inv (power-nat-Ω 4 A z))
```

### Pairs of loops of homotopic maps out of the torus

```agda
module _
  {l : Level} {Z : UU l} (F G : 𝕊¹ × 𝕊¹ → Z) (H : F ~ G)
  {z : Z} {ω₁ ω₂ : z ＝ z}
  where

  Eq-pair-of-loops-map-torus-htpy' :
    Eq-pair-of-loops-map-torus G z ω₁ ω₂ →
    Eq-pair-of-loops-map-torus F z ω₁ ω₂
  Eq-pair-of-loops-map-torus-htpy' (e , s₁ , s₂) =
    Eq-pair-of-loops-map-torus-htpy F
      ( left-circle-map-torus G)
      ( right-circle-map-torus G)
      ( λ u → H (u , base-𝕊¹))
      ( λ t → H (base-𝕊¹ , t))
      ( e)
      ( e)
      ( s₁)
      ( s₂)
      ( refl)
```

## Properties

### The eighth power of the loop of the fiber is trivial in the total space

```agda
module _
  (let f = left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
  (let g = right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)
  (let c = cocone-total-space-circle-bundle-real-projective-plane)
  (let i = horizontal-map-cocone f g c)
  (let j = vertical-map-cocone f g c)
  (let
    E =
      map-Eq-pair-of-loops-map-torus i f
        ( Eq-pair-of-loops-left-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4))
  (let
    E' =
      Eq-pair-of-loops-map-torus-htpy'
        ( i ∘ f)
        ( j ∘ g)
        ( coherence-square-cocone f g c)
        ( map-Eq-pair-of-loops-map-torus j g
          ( Eq-pair-of-loops-right-map-span-inversion-mapping-torus-finite-Seifert-type-2-2-4)))
  where

  eq-base-total-space-circle-bundle-real-projective-plane :
    i point-inversion-mapping-torus-𝕊¹ ＝ j base-𝕊¹
  eq-base-total-space-circle-bundle-real-projective-plane =
    inv (pr1 E) ∙ pr1 E'

  pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane :
    ( inversion-mapping-torus-𝕊¹ , point-inversion-mapping-torus-𝕊¹) →∗
    ( total-space-circle-bundle-real-projective-plane , j base-𝕊¹)
  pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane =
    ( i , eq-base-total-space-circle-bundle-real-projective-plane)

  fiber-loop-total-space-circle-bundle-real-projective-plane :
    j base-𝕊¹ ＝ j base-𝕊¹
  fiber-loop-total-space-circle-bundle-real-projective-plane = ap j loop-𝕊¹

  base-loop-total-space-circle-bundle-real-projective-plane :
    j base-𝕊¹ ＝ j base-𝕊¹
  base-loop-total-space-circle-bundle-real-projective-plane =
    map-Ω
      ( pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane)
      ( base-loop-inversion-mapping-torus-𝕊¹)

  compute-map-Ω-fiber-loop-total-space-circle-bundle-real-projective-plane :
    map-Ω
      ( pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane)
      ( fiber-loop-inversion-mapping-torus-𝕊¹) ＝
    fiber-loop-total-space-circle-bundle-real-projective-plane
  compute-map-Ω-fiber-loop-total-space-circle-bundle-real-projective-plane =
    compute-conjugation-coherence-square-Ω
      ( eq-base-total-space-circle-bundle-real-projective-plane)
      ( ap i fiber-loop-inversion-mapping-torus-𝕊¹)
      ( ap j loop-𝕊¹)
      ( coherence-square-concat-inv-Id
        ( ap (right-circle-map-torus (i ∘ f)) loop-𝕊¹)
        ( pr1 E)
        ( pr1 E')
        ( ap i fiber-loop-inversion-mapping-torus-𝕊¹)
        ( ap j loop-𝕊¹)
        ( pr2 (pr2 E))
        ( pr2 (pr2 E')))

  coherence-loops-total-space-circle-bundle-real-projective-plane :
    ( fiber-loop-total-space-circle-bundle-real-projective-plane ∙
      base-loop-total-space-circle-bundle-real-projective-plane) ∙
    fiber-loop-total-space-circle-bundle-real-projective-plane ＝
    base-loop-total-space-circle-bundle-real-projective-plane
  coherence-loops-total-space-circle-bundle-real-projective-plane =
    ( ap
      ( λ x →
        ( x ∙ base-loop-total-space-circle-bundle-real-projective-plane) ∙ x)
      ( inv
        ( compute-map-Ω-fiber-loop-total-space-circle-bundle-real-projective-plane))) ∙
    ( inv
      ( ( preserves-mul-map-Ω
          ( pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane)
          { fiber-loop-inversion-mapping-torus-𝕊¹ ∙
            base-loop-inversion-mapping-torus-𝕊¹}
          { fiber-loop-inversion-mapping-torus-𝕊¹}) ∙
        ( ap
          ( _∙
            map-Ω
              ( pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane)
              ( fiber-loop-inversion-mapping-torus-𝕊¹))
          ( preserves-mul-map-Ω
            ( pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane)
            { fiber-loop-inversion-mapping-torus-𝕊¹}
            { base-loop-inversion-mapping-torus-𝕊¹})))) ∙
    ( ap
      ( map-Ω
        ( pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane))
      ( coherence-loops-inversion-mapping-torus-𝕊¹))

  compute-square-base-loop-total-space-circle-bundle-real-projective-plane :
    base-loop-total-space-circle-bundle-real-projective-plane ∙
    base-loop-total-space-circle-bundle-real-projective-plane ＝
    power-nat-Ω 4
      ( total-space-circle-bundle-real-projective-plane , j base-𝕊¹)
      ( fiber-loop-total-space-circle-bundle-real-projective-plane)
  compute-square-base-loop-total-space-circle-bundle-real-projective-plane =
    ( inv
      ( preserves-mul-map-Ω
        ( pointed-map-inversion-mapping-torus-total-space-circle-bundle-real-projective-plane)
        { base-loop-inversion-mapping-torus-𝕊¹}
        { base-loop-inversion-mapping-torus-𝕊¹})) ∙
    ( compute-conjugation-coherence-square-Ω
      ( eq-base-total-space-circle-bundle-real-projective-plane)
      ( ap i
        ( base-loop-inversion-mapping-torus-𝕊¹ ∙
          base-loop-inversion-mapping-torus-𝕊¹))
      ( ap j (power-int-Ω (int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹))
      ( coherence-square-concat-inv-Id
        ( ap (left-circle-map-torus (i ∘ f)) loop-𝕊¹)
        ( pr1 E)
        ( pr1 E')
        ( ap i
          ( base-loop-inversion-mapping-torus-𝕊¹ ∙
            base-loop-inversion-mapping-torus-𝕊¹))
        ( ap j (power-int-Ω (int-ℕ 4) 𝕊¹-Pointed-Type loop-𝕊¹))
        ( pr1 (pr2 E))
        ( pr1 (pr2 E')))) ∙
    ( map-power-nat-Ω 4
      { A = 𝕊¹-Pointed-Type}
      { B = (total-space-circle-bundle-real-projective-plane , j base-𝕊¹)}
      ( j , refl)
      ( loop-𝕊¹))

  is-refl-power-eight-fiber-loop-total-space-circle-bundle-real-projective-plane :
    power-nat-Ω 8
      ( total-space-circle-bundle-real-projective-plane , j base-𝕊¹)
      ( fiber-loop-total-space-circle-bundle-real-projective-plane) ＝
    refl
  is-refl-power-eight-fiber-loop-total-space-circle-bundle-real-projective-plane =
    is-refl-power-eight-loop-inverted-by-conjugation
      ( total-space-circle-bundle-real-projective-plane , j base-𝕊¹)
      ( fiber-loop-total-space-circle-bundle-real-projective-plane)
      ( base-loop-total-space-circle-bundle-real-projective-plane)
      ( coherence-loops-total-space-circle-bundle-real-projective-plane)
      ( compute-square-base-loop-total-space-circle-bundle-real-projective-plane)
```

### A nontrivial loop of the fiber over the point of the real projective plane that is trivial in the total space

```agda
equiv-fiber-point-circle-bundle-real-projective-plane :
  𝕊¹ ≃ circle-bundle-real-projective-plane point-real-projective-plane
equiv-fiber-point-circle-bundle-real-projective-plane =
  right-equiv-equiv-descent-data-pushout
    ( descent-data-circle-bundle-real-projective-plane)
    ( descent-data-family-cocone-span-diagram
      ( cocone-pushout (power-int-𝕊¹ (int-ℕ 2)) (terminal-map 𝕊¹))
      ( circle-bundle-real-projective-plane))
    ( equiv-descent-data-circle-bundle-real-projective-plane)
    ( star)

module _
  (let ε = map-equiv equiv-fiber-point-circle-bundle-real-projective-plane)
  (let pt = point-real-projective-plane)
  where

  loop-fiber-point-circle-bundle-real-projective-plane :
    ε base-𝕊¹ ＝ ε base-𝕊¹
  loop-fiber-point-circle-bundle-real-projective-plane =
    power-nat-Ω 8
      ( circle-bundle-real-projective-plane pt , ε base-𝕊¹)
      ( ap ε loop-𝕊¹)

  is-refl-ap-pair-loop-fiber-point-circle-bundle-real-projective-plane :
    ap
      ( pair {B = circle-bundle-real-projective-plane} pt)
      ( loop-fiber-point-circle-bundle-real-projective-plane) ＝
    refl
  is-refl-ap-pair-loop-fiber-point-circle-bundle-real-projective-plane =
    ( map-power-nat-Ω 8
      { A = (circle-bundle-real-projective-plane pt , ε base-𝕊¹)}
      { B =
        ( total-space-circle-bundle-real-projective-plane , (pt , ε base-𝕊¹))}
      ( pair pt , refl)
      ( ap ε loop-𝕊¹)) ∙
    ( ap
      ( power-nat-Ω 8
        ( total-space-circle-bundle-real-projective-plane , (pt , ε base-𝕊¹)))
      ( inv (ap-comp (pair pt) ε loop-𝕊¹))) ∙
    ( is-refl-power-eight-fiber-loop-total-space-circle-bundle-real-projective-plane)

  is-nontrivial-loop-fiber-point-circle-bundle-real-projective-plane :
    loop-fiber-point-circle-bundle-real-projective-plane ≠ refl
  is-nontrivial-loop-fiber-point-circle-bundle-real-projective-plane r =
    is-nonzero-eight-ℤ
      ( ( inv (right-unit-law-mul-ℤ (int-ℕ 8))) ∙
        ( ap (int-ℕ 8 *ℤ_) (inv compute-winding-number-loop-𝕊¹)) ∙
        ( inv
          ( compute-power-int-is-additive-map-Ω-ℤ
            ( 𝕊¹-Pointed-Type)
            ( winding-number-Ω-𝕊¹)
            ( is-additive-winding-number-Ω-𝕊¹)
            ( int-ℕ 8)
            ( loop-𝕊¹))) ∙
        ( ap
          ( winding-number-Ω-𝕊¹)
          ( is-injective-is-equiv
            ( is-emb-is-equiv
              ( is-equiv-map-equiv
                ( equiv-fiber-point-circle-bundle-real-projective-plane))
              ( base-𝕊¹)
              ( base-𝕊¹))
            ( ( map-power-nat-Ω 8
                { A = 𝕊¹-Pointed-Type}
                { B = (circle-bundle-real-projective-plane pt , ε base-𝕊¹)}
                ( ε , refl)
                ( loop-𝕊¹)) ∙
              ( r)))) ∙
        ( preserves-refl-is-additive-map-Ω-ℤ
          ( 𝕊¹-Pointed-Type)
          ( winding-number-Ω-𝕊¹)
          ( is-additive-winding-number-Ω-𝕊¹)))
    where
    is-nonzero-eight-ℤ : int-ℕ 8 ≠ zero-ℤ
    is-nonzero-eight-ℤ ()
```

### The total space of the circle bundle is 0-connected

```agda
is-0-connected-circle-bundle-real-projective-plane :
  (x : real-projective-plane) →
  is-0-connected (circle-bundle-real-projective-plane x)
is-0-connected-circle-bundle-real-projective-plane x =
  apply-universal-property-trunc-Prop
    ( mere-equiv-𝕊¹-circle-bundle-real-projective-plane x)
    ( is-0-connected-Prop (circle-bundle-real-projective-plane x))
    ( λ h → is-0-connected-equiv' h is-0-connected-𝕊¹)

is-0-connected-total-space-circle-bundle-real-projective-plane :
  is-0-connected total-space-circle-bundle-real-projective-plane
is-0-connected-total-space-circle-bundle-real-projective-plane =
  is-connected-Σ zero-𝕋
    ( is-0-connected-real-projective-plane)
    ( is-0-connected-circle-bundle-real-projective-plane)

is-0-connected-map-map-circle-bundle-real-projective-plane :
  is-connected-map zero-𝕋 map-circle-bundle-real-projective-plane
is-0-connected-map-map-circle-bundle-real-projective-plane x =
  is-0-connected-equiv
    ( equiv-fiber-map-circle-bundle-real-projective-plane x)
    ( is-0-connected-circle-bundle-real-projective-plane x)
```

### Nontrivial loops of the fibers that are trivial in the total space

```agda
nontrivial-loop-fiber-trivial-in-total-space-circle-bundle-real-projective-plane :
  total-space-circle-bundle-real-projective-plane → UU lzero
nontrivial-loop-fiber-trivial-in-total-space-circle-bundle-real-projective-plane
  x =
  Σ ( pr2 x ＝ pr2 x)
    ( λ l →
      ( l ≠ refl) ×
      ( ap (pair {B = circle-bundle-real-projective-plane} (pr1 x)) l ＝ refl))

nontrivial-loop-fiber-point-trivial-in-total-space-circle-bundle-real-projective-plane :
  nontrivial-loop-fiber-trivial-in-total-space-circle-bundle-real-projective-plane
    ( point-real-projective-plane ,
      map-equiv equiv-fiber-point-circle-bundle-real-projective-plane base-𝕊¹)
nontrivial-loop-fiber-point-trivial-in-total-space-circle-bundle-real-projective-plane =
  ( loop-fiber-point-circle-bundle-real-projective-plane ,
    is-nontrivial-loop-fiber-point-circle-bundle-real-projective-plane ,
    is-refl-ap-pair-loop-fiber-point-circle-bundle-real-projective-plane)
```

### The 2-truncation of the total space of the circle bundle is a 1-type

```agda
module _
  (let c = map-double-cover-real-projective-plane)
  (let s₀ = north-sphere 2)
  where

  is-1-type-trunc-two-total-space-circle-bundle-real-projective-plane-equiv :
    (e : circle-bundle-real-projective-plane (c s₀) ≃ 𝕊¹) →
    nontrivial-loop-fiber-trivial-in-total-space-circle-bundle-real-projective-plane
      ( c s₀ , map-inv-equiv e base-𝕊¹) →
    is-1-type (type-trunc two-𝕋 total-space-circle-bundle-real-projective-plane)
  is-1-type-trunc-two-total-space-circle-bundle-real-projective-plane-equiv
    e (l , N , T) =
    is-1-type-trunc-two-is-0-connected-Ω²
      ( c s₀ , map-inv-equiv e base-𝕊¹)
      ( is-0-connected-Ω²-Σ-family-of-circles
        ( circle-bundle-real-projective-plane)
        ( c)
        ( is-0-map-map-double-cover-real-projective-plane)
        ( s₀)
        ( pointed-map-connecting-map-hopf-fibration)
        ( is-mere-eq-refl-is-refl-map-Ω-connecting-map-hopf-fibration)
        ( e)
        ( l)
        ( N)
        ( T))
      ( is-0-connected-total-space-circle-bundle-real-projective-plane)

  abstract
    is-1-type-trunc-two-total-space-circle-bundle-real-projective-plane :
      is-1-type
        ( type-trunc two-𝕋 total-space-circle-bundle-real-projective-plane)
    is-1-type-trunc-two-total-space-circle-bundle-real-projective-plane =
      apply-universal-property-trunc-Prop
        ( mere-equiv-𝕊¹-circle-bundle-real-projective-plane (c s₀))
        ( is-1-type-Prop
          ( type-trunc two-𝕋 total-space-circle-bundle-real-projective-plane))
        ( λ h →
          apply-universal-property-trunc-Prop
            ( mere-eq-is-0-connected
              ( is-0-connected-total-space-circle-bundle-real-projective-plane)
              ( point-real-projective-plane ,
                map-equiv
                  ( equiv-fiber-point-circle-bundle-real-projective-plane)
                  ( base-𝕊¹))
              ( c s₀ , map-inv-equiv (inv-equiv h) base-𝕊¹))
            ( is-1-type-Prop
              ( type-trunc two-𝕋
                ( total-space-circle-bundle-real-projective-plane)))
            ( λ r →
              is-1-type-trunc-two-total-space-circle-bundle-real-projective-plane-equiv
                ( inv-equiv h)
                ( tr
                  ( nontrivial-loop-fiber-trivial-in-total-space-circle-bundle-real-projective-plane)
                  ( r)
                  ( nontrivial-loop-fiber-point-trivial-in-total-space-circle-bundle-real-projective-plane))))
```

### The 2-truncation of `M(2,2,4)` is a 1-type

```agda
is-1-type-trunc-two-finite-Seifert-type-2-2-4 :
  is-1-type (type-trunc two-𝕋 finite-Seifert-type-2-2-4)
is-1-type-trunc-two-finite-Seifert-type-2-2-4 =
  is-trunc-equiv one-𝕋
    ( type-trunc two-𝕋 total-space-circle-bundle-real-projective-plane)
    ( equiv-trunc two-𝕋 equiv-total-space-circle-bundle-real-projective-plane)
    ( is-1-type-trunc-two-total-space-circle-bundle-real-projective-plane)
```
