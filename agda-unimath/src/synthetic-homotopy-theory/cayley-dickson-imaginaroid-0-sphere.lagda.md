# The Cayley–Dickson imaginaroid on the 0-sphere

```agda
module synthetic-homotopy-theory.cayley-dickson-imaginaroid-0-sphere where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.involutions
open import foundation.universe-levels

open import structured-types.involutive-right-inverses-unital-associative-operations
open import structured-types.noncoherent-h-spaces
open import structured-types.pointed-equivalences

open import synthetic-homotopy-theory.cayley-dickson-imaginaroids
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.conjugation-and-negation-suspensions
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.inversion-mapping-torus-circle
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.suspensions-of-types
open import synthetic-homotopy-theory.universal-property-circle

open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

The [0-sphere](synthetic-homotopy-theory.spheres.md) is an
[associative Cayley–Dickson imaginaroid](synthetic-homotopy-theory.cayley-dickson-imaginaroids.md)
{{#cite BR16}}. Its negation is the transposition of the two points. The
multiplication on its suspension, the 1-sphere, is the
[multiplication on the circle](synthetic-homotopy-theory.multiplication-circle.md),
transported along the equivalence `𝕊¹ ≃ sphere 1`. Under this equivalence,
conjugation on the 1-sphere is the inversion of the circle, and negation on the
1-sphere is homotopic to the identity function.

## Definitions

### The negation on the 0-sphere

```agda
neg-sphere-0 : sphere 0 → sphere 0
neg-sphere-0 (inl (inr _)) = one-Fin 1
neg-sphere-0 (inr _) = zero-Fin 1

is-involution-neg-sphere-0 : is-involution neg-sphere-0
is-involution-neg-sphere-0 (inl (inr _)) = refl
is-involution-neg-sphere-0 (inr _) = refl
```

### The multiplication on the 1-sphere

```agda
pointed-equiv-sphere-1-circle : 𝕊¹-Pointed-Type ≃∗ sphere-Pointed-Type 1
pr1 pointed-equiv-sphere-1-circle = equiv-sphere-1-circle
pr2 pointed-equiv-sphere-1-circle = sphere-1-circle-base-𝕊¹-eq-north-sphere-1

noncoherent-h-space-structure-𝕊¹ :
  noncoherent-h-space-structure 𝕊¹-Pointed-Type
noncoherent-h-space-structure-𝕊¹ =
  ( mul-𝕊¹ , left-unit-law-mul-𝕊¹ , right-unit-law-mul-𝕊¹)

noncoherent-h-space-structure-sphere-1 :
  noncoherent-h-space-structure (sphere-Pointed-Type 1)
noncoherent-h-space-structure-sphere-1 =
  noncoherent-h-space-structure-pointed-equiv
    ( pointed-equiv-sphere-1-circle)
    ( noncoherent-h-space-structure-𝕊¹)

mul-sphere-1 : sphere 1 → sphere 1 → sphere 1
mul-sphere-1 = pr1 noncoherent-h-space-structure-sphere-1

associative-mul-sphere-1 :
  (x y z : sphere 1) →
  mul-sphere-1 (mul-sphere-1 x y) z ＝ mul-sphere-1 x (mul-sphere-1 y z)
associative-mul-sphere-1 =
  associative-mul-noncoherent-h-space-structure-pointed-equiv
    ( pointed-equiv-sphere-1-circle)
    ( noncoherent-h-space-structure-𝕊¹)
    ( associative-mul-𝕊¹)
```

## Properties

### Negation on the 1-sphere is homotopic to the identity function

```agda
module _
  {l : Level} {X : UU l}
  where

  is-section-concat-inv-right :
    {x y z : X} (p : x ＝ y) (q : z ＝ y) → (p ∙ inv q) ∙ q ＝ p
  is-section-concat-inv-right refl refl = refl

htpy-function-out-of-suspension-negation-sphere-1-id :
  htpy-function-out-of-suspension
    ( sphere 0)
    ( negation-suspension neg-sphere-0)
    ( id)
pr1 htpy-function-out-of-suspension-negation-sphere-1-id =
  ( compute-north-negation-suspension neg-sphere-0) ∙
  ( inv (meridian-sphere 0 (one-Fin 1)))
pr1 (pr2 htpy-function-out-of-suspension-negation-sphere-1-id) =
  ( compute-south-negation-suspension neg-sphere-0) ∙
  ( meridian-sphere 0 (zero-Fin 1))
pr2 (pr2 htpy-function-out-of-suspension-negation-sphere-1-id) (inl (inr _)) =
  ( inv
    ( assoc
      ( ap
        ( negation-suspension neg-sphere-0)
        ( meridian-sphere 0 (zero-Fin 1)))
      ( compute-south-negation-suspension neg-sphere-0)
      ( meridian-sphere 0 (zero-Fin 1)))) ∙
  ( ap
    ( _∙ meridian-sphere 0 (zero-Fin 1))
    ( compute-meridian-negation-suspension neg-sphere-0 (zero-Fin 1))) ∙
  ( ap
    ( ( ( compute-north-negation-suspension neg-sphere-0) ∙
        ( inv (meridian-sphere 0 (one-Fin 1)))) ∙_)
    ( inv (ap-id (meridian-sphere 0 (zero-Fin 1)))))
pr2 (pr2 htpy-function-out-of-suspension-negation-sphere-1-id) (inr _) =
  ( inv
    ( assoc
      ( ap
        ( negation-suspension neg-sphere-0)
        ( meridian-sphere 0 (one-Fin 1)))
      ( compute-south-negation-suspension neg-sphere-0)
      ( meridian-sphere 0 (zero-Fin 1)))) ∙
  ( ap
    ( _∙ meridian-sphere 0 (zero-Fin 1))
    ( compute-meridian-negation-suspension neg-sphere-0 (one-Fin 1))) ∙
  ( is-section-concat-inv-right
    ( compute-north-negation-suspension neg-sphere-0)
    ( meridian-sphere 0 (zero-Fin 1))) ∙
  ( inv
    ( is-section-concat-inv-right
      ( compute-north-negation-suspension neg-sphere-0)
      ( meridian-sphere 0 (one-Fin 1)))) ∙
  ( ap
    ( ( ( compute-north-negation-suspension neg-sphere-0) ∙
        ( inv (meridian-sphere 0 (one-Fin 1)))) ∙_)
    ( inv (ap-id (meridian-sphere 0 (one-Fin 1)))))

htpy-negation-sphere-1-id : negation-suspension neg-sphere-0 ~ id
htpy-negation-sphere-1-id =
  htpy-htpy-function-out-of-suspension
    ( sphere 0)
    ( negation-suspension neg-sphere-0)
    ( id)
    ( htpy-function-out-of-suspension-negation-sphere-1-id)
```

### Conjugation on the 1-sphere is the inversion of the circle

```agda
module _
  {l : Level} {X : UU l}
  where

  coherence-conjugation-loop-suspension :
    {u v n s : X} (cn : u ＝ n) (cs : v ＝ s) (x₀ x₁ : u ＝ v) (m₀ m₁ : n ＝ s) →
    x₀ ∙ cs ＝ cn ∙ m₁ → x₁ ∙ cs ＝ cn ∙ m₀ →
    (x₀ ∙ inv x₁) ∙ cn ＝ cn ∙ inv (m₀ ∙ inv m₁)
  coherence-conjugation-loop-suspension refl refl refl x₁ ._ ._ refl refl =
    right-unit ∙ ap inv (inv (right-unit ∙ right-unit))

  coherence-conjugation-inversion :
    {u₀ u₁ u₂ u₃ u₄ : X}
    (a : u₀ ＝ u₁) (c : u₁ ＝ u₂) (p : u₃ ＝ u₂) (k : u₄ ＝ u₃)
    (P : u₀ ＝ u₀) (C : u₁ ＝ u₁) (N : u₂ ＝ u₂) (L : u₃ ＝ u₃) (Q : u₄ ＝ u₄) →
    P ∙ a ＝ a ∙ C → C ∙ c ＝ c ∙ inv N → L ∙ p ＝ p ∙ N → Q ∙ k ＝ k ∙ inv L →
    P ∙ (((a ∙ c) ∙ inv p) ∙ inv k) ＝ (((a ∙ c) ∙ inv p) ∙ inv k) ∙ Q
  coherence-conjugation-inversion refl refl refl refl P ._ N L Q refl h₂ h₃ h₄ =
    ( inv right-unit) ∙
    ( h₂) ∙
    ( ap inv (inv h₃ ∙ right-unit)) ∙
    ( inv h₄) ∙
    ( right-unit)

compute-ap-conjugation-north-sphere-1-loop :
  ( ap (conjugation-suspension neg-sphere-0) north-sphere-1-loop) ∙
  ( compute-north-conjugation-suspension neg-sphere-0) ＝
  ( compute-north-conjugation-suspension neg-sphere-0) ∙
  ( inv north-sphere-1-loop)
compute-ap-conjugation-north-sphere-1-loop =
  ( ap
    ( _∙ compute-north-conjugation-suspension neg-sphere-0)
    ( ( ap-concat
        ( conjugation-suspension neg-sphere-0)
        ( meridian-sphere 0 (zero-Fin 1))
        ( inv (meridian-sphere 0 (one-Fin 1)))) ∙
      ( ap
        ( ( ap
            ( conjugation-suspension neg-sphere-0)
            ( meridian-sphere 0 (zero-Fin 1))) ∙_)
        ( ap-inv
          ( conjugation-suspension neg-sphere-0)
          ( meridian-sphere 0 (one-Fin 1)))))) ∙
  ( coherence-conjugation-loop-suspension
    ( compute-north-conjugation-suspension neg-sphere-0)
    ( compute-south-conjugation-suspension neg-sphere-0)
    ( ap (conjugation-suspension neg-sphere-0) (meridian-sphere 0 (zero-Fin 1)))
    ( ap (conjugation-suspension neg-sphere-0) (meridian-sphere 0 (one-Fin 1)))
    ( meridian-sphere 0 (zero-Fin 1))
    ( meridian-sphere 0 (one-Fin 1))
    ( compute-meridian-conjugation-suspension neg-sphere-0 (zero-Fin 1))
    ( compute-meridian-conjugation-suspension neg-sphere-0 (one-Fin 1)))

Eq-free-loop-conjugation-sphere-1-circle :
  Eq-free-loop
    ( ev-free-loop free-loop-𝕊¹ (sphere 1)
      ( conjugation-suspension neg-sphere-0 ∘ sphere-1-circle))
    ( ev-free-loop free-loop-𝕊¹ (sphere 1) (sphere-1-circle ∘ inv-𝕊¹))
pr1 Eq-free-loop-conjugation-sphere-1-circle =
  ( ( ( ap
        ( conjugation-suspension neg-sphere-0)
        ( sphere-1-circle-base-𝕊¹-eq-north-sphere-1)) ∙
      ( compute-north-conjugation-suspension neg-sphere-0)) ∙
    ( inv sphere-1-circle-base-𝕊¹-eq-north-sphere-1)) ∙
  ( inv (ap sphere-1-circle compute-base-inv-𝕊¹))
pr2 Eq-free-loop-conjugation-sphere-1-circle =
  coherence-conjugation-inversion
    ( ap
      ( conjugation-suspension neg-sphere-0)
      ( sphere-1-circle-base-𝕊¹-eq-north-sphere-1))
    ( compute-north-conjugation-suspension neg-sphere-0)
    ( sphere-1-circle-base-𝕊¹-eq-north-sphere-1)
    ( ap sphere-1-circle compute-base-inv-𝕊¹)
    ( ap (conjugation-suspension neg-sphere-0 ∘ sphere-1-circle) loop-𝕊¹)
    ( ap (conjugation-suspension neg-sphere-0) north-sphere-1-loop)
    ( north-sphere-1-loop)
    ( ap sphere-1-circle loop-𝕊¹)
    ( ap (sphere-1-circle ∘ inv-𝕊¹) loop-𝕊¹)
    ( ( ap
        ( _∙
          ap
            ( conjugation-suspension neg-sphere-0)
            ( sphere-1-circle-base-𝕊¹-eq-north-sphere-1))
        ( ap-comp
          ( conjugation-suspension neg-sphere-0)
          ( sphere-1-circle)
          ( loop-𝕊¹))) ∙
      ( inv
        ( ap-concat
          ( conjugation-suspension neg-sphere-0)
          ( ap sphere-1-circle loop-𝕊¹)
          ( sphere-1-circle-base-𝕊¹-eq-north-sphere-1))) ∙
      ( ap
        ( ap (conjugation-suspension neg-sphere-0))
        ( loop-universal-property-𝕊¹ (north-sphere 1) north-sphere-1-loop)) ∙
      ( ap-concat
        ( conjugation-suspension neg-sphere-0)
        ( sphere-1-circle-base-𝕊¹-eq-north-sphere-1)
        ( north-sphere-1-loop)))
    ( compute-ap-conjugation-north-sphere-1-loop)
    ( loop-universal-property-𝕊¹ (north-sphere 1) north-sphere-1-loop)
    ( ( ap
        ( _∙ ap sphere-1-circle compute-base-inv-𝕊¹)
        ( ap-comp sphere-1-circle inv-𝕊¹ loop-𝕊¹)) ∙
      ( inv
        ( ap-concat
          ( sphere-1-circle)
          ( ap inv-𝕊¹ loop-𝕊¹)
          ( compute-base-inv-𝕊¹))) ∙
      ( ap (ap sphere-1-circle) compute-loop-inv-𝕊¹) ∙
      ( ap-concat sphere-1-circle compute-base-inv-𝕊¹ (inv loop-𝕊¹)) ∙
      ( ap
        ( ap sphere-1-circle compute-base-inv-𝕊¹ ∙_)
        ( ap-inv sphere-1-circle loop-𝕊¹)))

htpy-conjugation-sphere-1-circle :
  conjugation-suspension neg-sphere-0 ∘ sphere-1-circle ~
  sphere-1-circle ∘ inv-𝕊¹
htpy-conjugation-sphere-1-circle =
  map-inv-equiv
    ( equiv-Eq-free-loop-htpy-𝕊¹
      ( conjugation-suspension neg-sphere-0 ∘ sphere-1-circle)
      ( sphere-1-circle ∘ inv-𝕊¹))
    ( Eq-free-loop-conjugation-sphere-1-circle)

htpy-map-inv-conjugation-sphere-1-circle :
  map-inv-pointed-equiv pointed-equiv-sphere-1-circle ∘
  conjugation-suspension neg-sphere-0 ~
  inv-𝕊¹ ∘ map-inv-pointed-equiv pointed-equiv-sphere-1-circle
htpy-map-inv-conjugation-sphere-1-circle x =
  ( ap
    ( map-inv-pointed-equiv pointed-equiv-sphere-1-circle ∘
      conjugation-suspension neg-sphere-0)
    ( inv (is-section-map-inv-pointed-equiv pointed-equiv-sphere-1-circle x))) ∙
  ( ap
    ( map-inv-pointed-equiv pointed-equiv-sphere-1-circle)
    ( htpy-conjugation-sphere-1-circle
      ( map-inv-pointed-equiv pointed-equiv-sphere-1-circle x))) ∙
  ( is-retraction-map-inv-pointed-equiv pointed-equiv-sphere-1-circle
    ( inv-𝕊¹ (map-inv-pointed-equiv pointed-equiv-sphere-1-circle x)))
```

### The laws of a Cayley–Dickson imaginaroid

```agda
right-negation-law-mul-sphere-1 :
  right-negation-law-Cayley-Dickson-Imaginaroid neg-sphere-0 mul-sphere-1
right-negation-law-mul-sphere-1 x y =
  ( ap (mul-sphere-1 x) (htpy-negation-sphere-1-id y)) ∙
  ( inv (htpy-negation-sphere-1-id (mul-sphere-1 x y)))

right-inverse-law-mul-sphere-1 :
  right-inverse-law-Cayley-Dickson-Imaginaroid neg-sphere-0 mul-sphere-1
right-inverse-law-mul-sphere-1 x =
  ( ap
    ( λ t →
      sphere-1-circle
        ( mul-𝕊¹ (map-inv-pointed-equiv pointed-equiv-sphere-1-circle x) t))
    ( htpy-map-inv-conjugation-sphere-1-circle x)) ∙
  ( ap
    ( sphere-1-circle)
    ( right-inverse-law-mul-𝕊¹
      ( map-inv-pointed-equiv pointed-equiv-sphere-1-circle x))) ∙
  ( sphere-1-circle-base-𝕊¹-eq-north-sphere-1)

conjugation-law-mul-sphere-1 :
  conjugation-law-Cayley-Dickson-Imaginaroid neg-sphere-0 mul-sphere-1
conjugation-law-mul-sphere-1 =
  distributive-involutive-right-inverse-mul
    ( mul-sphere-1)
    ( north-sphere 1)
    ( pr1 (pr2 noncoherent-h-space-structure-sphere-1))
    ( pr2 (pr2 noncoherent-h-space-structure-sphere-1))
    ( associative-mul-sphere-1)
    ( conjugation-suspension neg-sphere-0)
    ( is-involution-conjugation-suspension neg-sphere-0
      ( is-involution-neg-sphere-0))
    ( right-inverse-law-mul-sphere-1)
```

### The associative Cayley–Dickson imaginaroid on the 0-sphere

```agda
cayley-dickson-imaginaroid-sphere-0 : Cayley-Dickson-Imaginaroid lzero
cayley-dickson-imaginaroid-sphere-0 =
  ( sphere 0 ,
    neg-sphere-0 ,
    is-involution-neg-sphere-0 ,
    noncoherent-h-space-structure-sphere-1 ,
    right-negation-law-mul-sphere-1 ,
    right-inverse-law-mul-sphere-1 ,
    conjugation-law-mul-sphere-1)

associative-cayley-dickson-imaginaroid-sphere-0 :
  Associative-Cayley-Dickson-Imaginaroid lzero
associative-cayley-dickson-imaginaroid-sphere-0 =
  ( cayley-dickson-imaginaroid-sphere-0 , associative-mul-sphere-1)
```

## References

{{#bibliography}}
