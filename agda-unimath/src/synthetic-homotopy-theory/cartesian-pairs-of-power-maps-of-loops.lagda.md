# Cartesian pairs of power maps of loops

```agda
module synthetic-homotopy-theory.cartesian-pairs-of-power-maps-of-loops where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-pairs-of-endomaps
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.interchange-law
open import foundation.pullbacks
open import foundation.retractions
open import foundation.standard-pullbacks
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import structured-types.pointed-types

open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

Let `A` be a [pointed type](structured-types.pointed-types.md) in which
concatenation of [loops](synthetic-homotopy-theory.loop-spaces.md) is
commutative. Then the
[power maps](synthetic-homotopy-theory.powers-of-loops.md) `ω ↦ ω²` and
`ω ↦ ω³` of `Ω A` form a
[retractive cartesian pair](foundation.cartesian-pairs-of-endomaps.md) of
endomaps: the retraction of `ω ↦ (ω³ , ω²)` is `(u , v) ↦ v⁻¹ ∙ u`, and the
type of triples `(u , v , p)` with `p : u² ＝ v³` is equivalent to the type of
triples `(v , x , q)` with `q : x² ＝ v`, by `u ＝ v ∙ x`.

Since the `m·n`-th power map is the composite of the `m`-th and the `n`-th
power maps, it follows that `ω ↦ ω^(2ʲ)` and `ω ↦ ω^(3ᵏ)` form a retractive
cartesian pair for all `j` and `k`.

## Definitions

```agda
module _
  {l : Level} (A : Pointed-Type l)
  where

  retractive-cartesian-pair-power-nat-Ω : ℕ → ℕ → UU l
  retractive-cartesian-pair-power-nat-Ω m n =
    retractive-cartesian-pair-endomaps (power-nat-Ω m A) (power-nat-Ω n A)
```

## Properties

### Closure properties of retractive cartesian pairs of power maps

```agda
module _
  {l : Level} (A : Pointed-Type l)
  where

  retractive-cartesian-pair-power-nat-Ω-swap :
    (m n : ℕ) →
    retractive-cartesian-pair-power-nat-Ω A m n →
    retractive-cartesian-pair-power-nat-Ω A n m
  retractive-cartesian-pair-power-nat-Ω-swap m n =
    retractive-cartesian-pair-endomaps-swap
      ( power-nat-Ω m A)
      ( power-nat-Ω n A)

  retractive-cartesian-pair-power-nat-Ω-one :
    (m : ℕ) → retractive-cartesian-pair-power-nat-Ω A m 1
  retractive-cartesian-pair-power-nat-Ω-one m =
    retractive-cartesian-pair-endomaps-id (power-nat-Ω m A)

  retractive-cartesian-pair-power-nat-Ω-mul :
    (m n n' : ℕ) →
    retractive-cartesian-pair-power-nat-Ω A m n →
    retractive-cartesian-pair-power-nat-Ω A m n' →
    retractive-cartesian-pair-power-nat-Ω A m (n *ℕ n')
  retractive-cartesian-pair-power-nat-Ω-mul m n n' K K' =
    tr
      ( retractive-cartesian-pair-endomaps (power-nat-Ω m A))
      ( eq-htpy (λ ω → inv (power-nat-mul-Ω n n' A ω)))
      ( retractive-cartesian-pair-endomaps-comp
        ( power-nat-Ω m A)
        ( power-nat-Ω n A)
        ( power-nat-Ω n' A)
        ( K)
        ( K'))

  retractive-cartesian-pair-power-nat-Ω-exp :
    (m n k : ℕ) →
    retractive-cartesian-pair-power-nat-Ω A m n →
    retractive-cartesian-pair-power-nat-Ω A m (exp-ℕ n k)
  retractive-cartesian-pair-power-nat-Ω-exp m n zero-ℕ K =
    retractive-cartesian-pair-power-nat-Ω-one m
  retractive-cartesian-pair-power-nat-Ω-exp m n (succ-ℕ k) K =
    retractive-cartesian-pair-power-nat-Ω-mul m (exp-ℕ n k) n
      ( retractive-cartesian-pair-power-nat-Ω-exp m n k K)
      ( K)

  retractive-cartesian-pair-power-nat-Ω-exp-exp :
    (m n j k : ℕ) →
    retractive-cartesian-pair-power-nat-Ω A m n →
    retractive-cartesian-pair-power-nat-Ω A (exp-ℕ m j) (exp-ℕ n k)
  retractive-cartesian-pair-power-nat-Ω-exp-exp m n j k K =
    retractive-cartesian-pair-power-nat-Ω-swap (exp-ℕ n k) (exp-ℕ m j)
      ( retractive-cartesian-pair-power-nat-Ω-exp (exp-ℕ n k) m j
        ( retractive-cartesian-pair-power-nat-Ω-swap m (exp-ℕ n k)
          ( retractive-cartesian-pair-power-nat-Ω-exp m n k K)))
```

### The second and third power maps form a retractive cartesian pair if concatenation of loops is commutative

```agda
module _
  {l : Level} (A : Pointed-Type l)
  (H : (p q : type-Ω A) → p ∙ q ＝ q ∙ p)
  where

  retraction-map-pair-power-nat-Ω-2-3 :
    retraction (map-pair-endomaps (power-nat-Ω 2 A) (power-nat-Ω 3 A))
  pr1 retraction-map-pair-power-nat-Ω-2-3 (u , v) = inv v ∙ u
  pr2 retraction-map-pair-power-nat-Ω-2-3 ω =
    is-retraction-inv-concat (ω ∙ ω) ω

  coherence-square-power-nat-Ω-2-3 :
    power-nat-Ω 2 A ∘ power-nat-Ω 3 A ~ power-nat-Ω 3 A ∘ power-nat-Ω 2 A
  coherence-square-power-nat-Ω-2-3 ω =
    inv (power-nat-mul-Ω 2 3 A ω) ∙ power-nat-mul-Ω 3 2 A ω

  type-square-root-Ω : UU l
  type-square-root-Ω =
    Σ (type-Ω A) (λ v → Σ (type-Ω A) (λ x → x ∙ x ＝ v))

  map-square-root-Ω : type-square-root-Ω → type-Ω A
  map-square-root-Ω (v , x , q) = x

  is-equiv-map-square-root-Ω : is-equiv map-square-root-Ω
  is-equiv-map-square-root-Ω =
    is-equiv-is-invertible
      ( λ x → (x ∙ x , x , refl))
      ( refl-htpy)
      ( λ where (v , x , refl) → refl)

  map-coherence-standard-pullback-square-root-Ω :
    (v x : type-Ω A) → x ∙ x ＝ v → (v ∙ x) ∙ (v ∙ x) ＝ (v ∙ v) ∙ v
  map-coherence-standard-pullback-square-root-Ω v x q =
    ( interchange-law-commutative-and-associative _∙_ H assoc v x v x) ∙
    ( ap ((v ∙ v) ∙_) q)

  is-equiv-map-coherence-standard-pullback-square-root-Ω :
    (v x : type-Ω A) →
    is-equiv (map-coherence-standard-pullback-square-root-Ω v x)
  is-equiv-map-coherence-standard-pullback-square-root-Ω v x =
    is-equiv-comp
      ( ( interchange-law-commutative-and-associative _∙_ H assoc v x v x) ∙_)
      ( ap ((v ∙ v) ∙_))
      ( is-emb-is-equiv
        ( is-equiv-concat (v ∙ v) (point-Pointed-Type A))
        ( x ∙ x)
        ( v))
      ( is-equiv-concat
        ( interchange-law-commutative-and-associative _∙_ H assoc v x v x)
        ( (v ∙ v) ∙ v))

  map-standard-pullback-square-root-Ω :
    type-square-root-Ω →
    standard-pullback (power-nat-Ω 2 A) (power-nat-Ω 3 A)
  map-standard-pullback-square-root-Ω (v , x , q) =
    ( v ∙ x , v , map-coherence-standard-pullback-square-root-Ω v x q)

  is-equiv-map-standard-pullback-square-root-Ω :
    is-equiv map-standard-pullback-square-root-Ω
  is-equiv-map-standard-pullback-square-root-Ω =
    is-equiv-comp
      ( λ (v , u , p) → (u , v , p))
      ( tot
        ( λ v →
          map-Σ
            ( λ u → u ∙ u ＝ (v ∙ v) ∙ v)
            ( v ∙_)
            ( map-coherence-standard-pullback-square-root-Ω v)))
      ( is-equiv-tot-is-fiberwise-equiv
        ( λ v →
          is-equiv-map-Σ
            ( λ u → u ∙ u ＝ (v ∙ v) ∙ v)
            ( is-equiv-concat v (point-Pointed-Type A))
            ( is-equiv-map-coherence-standard-pullback-square-root-Ω v)))
      ( is-equiv-is-invertible
        ( λ (u , v , p) → (v , u , p))
        ( refl-htpy)
        ( refl-htpy))

  is-equiv-map-standard-pullback-retraction-map-pair-power-nat-Ω-2-3 :
    is-equiv
      ( map-standard-pullback-retraction-map-pair-endomaps
        ( power-nat-Ω 2 A)
        ( power-nat-Ω 3 A)
        ( retraction-map-pair-power-nat-Ω-2-3))
  is-equiv-map-standard-pullback-retraction-map-pair-power-nat-Ω-2-3 =
    is-equiv-left-factor
      ( map-standard-pullback-retraction-map-pair-endomaps
        ( power-nat-Ω 2 A)
        ( power-nat-Ω 3 A)
        ( retraction-map-pair-power-nat-Ω-2-3))
      ( map-standard-pullback-square-root-Ω)
      ( is-equiv-htpy
        ( map-square-root-Ω)
        ( λ (v , x , q) → is-retraction-inv-concat v x)
        ( is-equiv-map-square-root-Ω))
      ( is-equiv-map-standard-pullback-square-root-Ω)

  is-cartesian-pair-power-nat-Ω-2-3 :
    is-cartesian-pair-endomaps (power-nat-Ω 2 A) (power-nat-Ω 3 A)
  pr1 is-cartesian-pair-power-nat-Ω-2-3 = coherence-square-power-nat-Ω-2-3
  pr2 is-cartesian-pair-power-nat-Ω-2-3 =
    is-equiv-right-factor
      ( map-standard-pullback-retraction-map-pair-endomaps
        ( power-nat-Ω 2 A)
        ( power-nat-Ω 3 A)
        ( retraction-map-pair-power-nat-Ω-2-3))
      ( gap
        ( power-nat-Ω 2 A)
        ( power-nat-Ω 3 A)
        ( power-nat-Ω 3 A , power-nat-Ω 2 A , coherence-square-power-nat-Ω-2-3))
      ( is-equiv-map-standard-pullback-retraction-map-pair-power-nat-Ω-2-3)
      ( is-equiv-htpy id
        ( is-retraction-map-retraction
          ( map-pair-endomaps (power-nat-Ω 2 A) (power-nat-Ω 3 A))
          ( retraction-map-pair-power-nat-Ω-2-3))
        ( is-equiv-id))

  retractive-cartesian-pair-power-nat-Ω-2-3 :
    retractive-cartesian-pair-power-nat-Ω A 2 3
  pr1 retractive-cartesian-pair-power-nat-Ω-2-3 =
    is-cartesian-pair-power-nat-Ω-2-3
  pr2 retractive-cartesian-pair-power-nat-Ω-2-3 =
    retraction-map-pair-power-nat-Ω-2-3
```

### Power maps with exponents powers of two and powers of three form retractive cartesian pairs

```agda
module _
  {l : Level} (A : Pointed-Type l)
  (H : (p q : type-Ω A) → p ∙ q ＝ q ∙ p)
  where

  retractive-cartesian-pair-power-nat-Ω-exp-2-exp-3 :
    (j k : ℕ) →
    retractive-cartesian-pair-power-nat-Ω A (exp-ℕ 2 j) (exp-ℕ 3 k)
  retractive-cartesian-pair-power-nat-Ω-exp-2-exp-3 j k =
    retractive-cartesian-pair-power-nat-Ω-exp-exp A 2 3 j k
      ( retractive-cartesian-pair-power-nat-Ω-2-3 A H)
```
