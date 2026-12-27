# Cohomology of the circle

```agda
module synthetic-homotopy-theory.cohomology-circle where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-integers
open import elementary-number-theory.integers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups
open import group-theory.multiples-of-elements-abelian-groups
open import group-theory.powers-of-elements-groups

open import structured-types.pointed-maps

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-products-with-circle
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.multiplication-circle
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

The
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
`Hⁿ(𝕊¹ ; A)` of the [circle](synthetic-homotopy-theory.circle.md) are trivial
for `n ≥ 2`, and the first cohomology group `H¹(𝕊¹ ; A)` is isomorphic to `A`,
naturally in `A`. On the first cohomology group `H¹(𝕊¹ ; A)`, the
[power map](synthetic-homotopy-theory.power-maps-circle.md) `t ↦ tᵏ` acts by
multiplication by `k`. This follows from the description of the
[first cohomology group of a product with the circle](synthetic-homotopy-theory.cohomology-products-with-circle.md):
a class `c` on the torus `𝕊¹ × 𝕊¹` restricts on the diagonal to the sum of its
restrictions to the two axes. Hence, for every map `F : 𝕊¹ × 𝕊¹ → Z`, the action
of the diagonal circle of `F` on `H¹(Z ; A)` is the sum of the actions of the
left and the right circle of `F`.

## Properties

### The cohomology groups of the circle are trivial in degrees at least two

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-succ-𝕊¹ :
      is-contr (type-cohomology-Ab 𝕊¹ A (succ-ℕ (succ-ℕ n)))
    is-contr-cohomology-Ab-succ-succ-𝕊¹ =
      is-contr-equiv'
        ( type-cohomology-Ab unit A (succ-ℕ n))
        ( equiv-cohomology-Ab-unit-𝕊¹ A (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-is-contr unit A n is-contr-unit)
```

### The first cohomology group of the circle with coefficients in `A` is `A`

```agda
module _
  {l : Level} (A : Ab l)
  where

  map-first-cohomology-Ab-𝕊¹ : type-Ab A → type-cohomology-Ab 𝕊¹ A 1
  map-first-cohomology-Ab-𝕊¹ a =
    map-cohomology-Ab-unit-𝕊¹ A 0 (map-inv-ev-point-cohomology-Ab-zero-unit A a)

  abstract
    is-equiv-map-first-cohomology-Ab-𝕊¹ : is-equiv map-first-cohomology-Ab-𝕊¹
    is-equiv-map-first-cohomology-Ab-𝕊¹ =
      is-equiv-comp
        ( map-cohomology-Ab-unit-𝕊¹ A 0)
        ( map-inv-ev-point-cohomology-Ab-zero-unit A)
        ( is-equiv-is-invertible
          ( ev-point-cohomology-Ab-zero A star)
          ( is-retraction-map-inv-ev-point-cohomology-Ab-zero-unit A)
          ( is-section-map-inv-ev-point-cohomology-Ab-zero-unit A))
        ( is-equiv-map-cohomology-Ab-unit-𝕊¹ A 0)

  equiv-first-cohomology-Ab-𝕊¹ : type-Ab A ≃ type-cohomology-Ab 𝕊¹ A 1
  equiv-first-cohomology-Ab-𝕊¹ =
    ( map-first-cohomology-Ab-𝕊¹ , is-equiv-map-first-cohomology-Ab-𝕊¹)

  abstract
    preserves-add-map-first-cohomology-Ab-𝕊¹ :
      (a a' : type-Ab A) →
      map-first-cohomology-Ab-𝕊¹ (add-Ab A a a') ＝
      add-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( map-first-cohomology-Ab-𝕊¹ a)
        ( map-first-cohomology-Ab-𝕊¹ a')
    preserves-add-map-first-cohomology-Ab-𝕊¹ a a' =
      ( ap
        ( map-cohomology-Ab-unit-𝕊¹ A 0)
        ( is-injective-is-equiv
          ( is-equiv-ev-point-cohomology-Ab-zero-unit A)
          ( ( is-section-map-inv-ev-point-cohomology-Ab-zero-unit A
              ( add-Ab A a a')) ∙
            ( inv
              ( ( preserves-add-ev-point-cohomology-Ab-zero A star
                  ( map-inv-ev-point-cohomology-Ab-zero-unit A a)
                  ( map-inv-ev-point-cohomology-Ab-zero-unit A a')) ∙
                ( ap-add-Ab A
                  ( is-section-map-inv-ev-point-cohomology-Ab-zero-unit A a)
                  ( is-section-map-inv-ev-point-cohomology-Ab-zero-unit A
                    ( a')))))))) ∙
      ( preserves-add-map-cohomology-Ab-unit-𝕊¹ A 0
        ( map-inv-ev-point-cohomology-Ab-zero-unit A a)
        ( map-inv-ev-point-cohomology-Ab-zero-unit A a'))

  hom-first-cohomology-Ab-𝕊¹ : hom-Ab A (cohomology-Ab 𝕊¹ A 1)
  pr1 hom-first-cohomology-Ab-𝕊¹ = map-first-cohomology-Ab-𝕊¹
  pr2 hom-first-cohomology-Ab-𝕊¹ {a} {a'} =
    preserves-add-map-first-cohomology-Ab-𝕊¹ a a'

module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  where

  abstract
    naturality-hom-map-first-cohomology-Ab-𝕊¹ :
      (a : type-Ab A) →
      map-hom-cohomology-Ab 𝕊¹ A B φ 1 (map-first-cohomology-Ab-𝕊¹ A a) ＝
      map-first-cohomology-Ab-𝕊¹ B (map-hom-Ab A B φ a)
    naturality-hom-map-first-cohomology-Ab-𝕊¹ a =
      ( naturality-hom-map-cohomology-Ab-unit-𝕊¹ A B φ 0
        ( map-inv-ev-point-cohomology-Ab-zero-unit A a)) ∙
      ( ap
        ( map-cohomology-Ab-unit-𝕊¹ B 0)
        ( is-injective-is-equiv
          ( is-equiv-ev-point-cohomology-Ab-zero-unit B)
          ( ( inv
              ( naturality-hom-ev-point-cohomology-Ab-zero A B φ star
                ( map-inv-ev-point-cohomology-Ab-zero-unit A a))) ∙
            ( ap
              ( map-hom-Ab A B φ)
              ( is-section-map-inv-ev-point-cohomology-Ab-zero-unit A a)) ∙
            ( inv
              ( is-section-map-inv-ev-point-cohomology-Ab-zero-unit B
                ( map-hom-Ab A B φ a))))))
```

### Homomorphisms of multiplication by an integer act by multiplication on the first cohomology group of the circle

```agda
module _
  {l : Level} (A : Ab l) (k : ℤ)
  where

  abstract
    compute-map-hom-integer-multiple-first-cohomology-Ab-𝕊¹ :
      (x : type-cohomology-Ab 𝕊¹ A 1) →
      map-hom-cohomology-Ab 𝕊¹ A A (hom-integer-multiple-Ab A k) 1 x ＝
      integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k x
    compute-map-hom-integer-multiple-first-cohomology-Ab-𝕊¹ x =
      ( ap
        ( map-hom-cohomology-Ab 𝕊¹ A A (hom-integer-multiple-Ab A k) 1)
        ( inv (is-section-map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x))) ∙
      ( naturality-hom-map-first-cohomology-Ab-𝕊¹ A A
        ( hom-integer-multiple-Ab A k)
        ( map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)) ∙
      ( preserves-integer-multiples-hom-Ab A
        ( cohomology-Ab 𝕊¹ A 1)
        ( hom-first-cohomology-Ab-𝕊¹ A)
        ( k)
        ( map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x)) ∙
      ( ap
        ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k)
        ( is-section-map-inv-equiv (equiv-first-cohomology-Ab-𝕊¹ A) x))
```

### The action of the diagonal circle of a map out of the torus on the first cohomology group

```agda
module _
  {l1 l2 : Level} {Z : UU l1} (F : 𝕊¹ × 𝕊¹ → Z) (A : Ab l2)
  where

  abstract
    compute-map-precomp-cohomology-Ab-diagonal-circle-map-torus :
      (c : type-cohomology-Ab Z A 1) →
      map-precomp-cohomology-Ab (diagonal-circle-map-torus F) A 1 c ＝
      add-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( map-precomp-cohomology-Ab (left-circle-map-torus F) A 1 c)
        ( map-precomp-cohomology-Ab (right-circle-map-torus F) A 1 c)
    compute-map-precomp-cohomology-Ab-diagonal-circle-map-torus c =
      ( preserves-comp-map-precomp-cohomology-Ab F (λ t → (t , t)) A 1 c) ∙
      ( ap
        ( map-precomp-cohomology-Ab (λ t → (t , t)) A 1)
        ( inv
          ( is-section-map-restriction-axes-cohomology-Ab-product-𝕊¹-is-0-connected
            ( A)
            ( is-0-connected-𝕊¹)
            ( base-𝕊¹)
            ( map-precomp-cohomology-Ab F A 1 c)))) ∙
      ( preserves-add-hom-Ab
        ( cohomology-Ab (𝕊¹ × 𝕊¹) A 1)
        ( cohomology-Ab 𝕊¹ A 1)
        ( hom-precomp-cohomology-Ab (λ t → (t , t)) A 1)) ∙
      ( ap-binary
        ( add-Ab (cohomology-Ab 𝕊¹ A 1))
        ( ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( pr1)
              ( λ t → (t , t))
              ( A)
              ( 1)
              ( _))) ∙
          ( preserves-id-map-precomp-cohomology-Ab 𝕊¹ A 1 _) ∙
          ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( F)
              ( left-axis-product-𝕊¹)
              ( A)
              ( 1)
              ( c))))
        ( ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( pr2)
              ( λ t → (t , t))
              ( A)
              ( 1)
              ( _))) ∙
          ( preserves-id-map-precomp-cohomology-Ab 𝕊¹ A 1 _) ∙
          ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( F)
              ( right-axis-product-𝕊¹ base-𝕊¹)
              ( A)
              ( 1)
              ( c)))))
```

### The power maps `t ↦ t⁰` and `t ↦ t¹` of the circle

```agda
htpy-const-power-int-zero-𝕊¹ : power-int-𝕊¹ zero-ℤ ~ (λ _ → base-𝕊¹)
htpy-const-power-int-zero-𝕊¹ =
  htpy-eq-map-Ω-loop-𝕊¹
    ( pointed-map-power-int-𝕊¹ zero-ℤ)
    ( (λ _ → base-𝕊¹) , refl)
    ( ( compute-map-Ω-power-int-𝕊¹ zero-ℤ) ∙
      ( inv
        ( compute-conjugation-coherence-square-Ω
          ( refl)
          ( ap (λ _ → base-𝕊¹) loop-𝕊¹)
          ( refl)
          ( right-unit ∙ ap-const base-𝕊¹ loop-𝕊¹))))

htpy-id-power-int-one-𝕊¹ : power-int-𝕊¹ one-ℤ ~ id
htpy-id-power-int-one-𝕊¹ =
  htpy-eq-map-Ω-loop-𝕊¹
    ( pointed-map-power-int-𝕊¹ one-ℤ)
    ( id-pointed-map)
    ( ( compute-map-Ω-power-int-𝕊¹ one-ℤ) ∙
      ( inv
        ( compute-conjugation-coherence-square-Ω
          ( refl)
          ( ap id loop-𝕊¹)
          ( loop-𝕊¹)
          ( right-unit ∙ ap-id loop-𝕊¹))))
```

### The restrictions of the maps `[s , n]` from the torus to the circle

```agda
module _
  (s n : ℤ)
  where

  htpy-left-circle-map-torus-𝕊¹ :
    left-circle-map-torus (map-torus-𝕊¹ s n) ~ power-int-𝕊¹ s
  htpy-left-circle-map-torus-𝕊¹ u =
    ( ap (mul-𝕊¹ (power-int-𝕊¹ s u)) (compute-base-power-int-𝕊¹ n)) ∙
    ( right-unit-law-mul-𝕊¹ (power-int-𝕊¹ s u))

  htpy-right-circle-map-torus-𝕊¹ :
    right-circle-map-torus (map-torus-𝕊¹ s n) ~ power-int-𝕊¹ n
  htpy-right-circle-map-torus-𝕊¹ t =
    ( ap (λ x → mul-𝕊¹ x (power-int-𝕊¹ n t)) (compute-base-power-int-𝕊¹ s)) ∙
    ( left-unit-law-mul-𝕊¹ (power-int-𝕊¹ n t))

  htpy-diagonal-circle-map-torus-𝕊¹ :
    diagonal-circle-map-torus (map-torus-𝕊¹ s n) ~ power-int-𝕊¹ (n +ℤ s)
  htpy-diagonal-circle-map-torus-𝕊¹ =
    htpy-eq-map-Ω-loop-𝕊¹
      ( diagonal-circle-map-torus (map-torus-𝕊¹ s n) ,
        pr1 (Eq-pair-of-loops-map-torus-𝕊¹ s n))
      ( pointed-map-power-int-𝕊¹ (n +ℤ s))
      ( ( compute-conjugation-coherence-square-Ω
          ( pr1 (Eq-pair-of-loops-map-torus-𝕊¹ s n))
          ( ap (diagonal-circle-map-torus (map-torus-𝕊¹ s n)) loop-𝕊¹)
          ( power-int-Ω s 𝕊¹-Pointed-Type loop-𝕊¹ ∙
            power-int-Ω n 𝕊¹-Pointed-Type loop-𝕊¹)
          ( coherence-diagonal-Eq-pair-of-loops-map-torus
            ( map-torus-𝕊¹ s n)
            ( Eq-pair-of-loops-map-torus-𝕊¹ s n))) ∙
        ( inv (power-int-add-Ω 𝕊¹-Pointed-Type loop-𝕊¹ n s)) ∙
        ( inv (compute-map-Ω-power-int-𝕊¹ (n +ℤ s))))

module _
  (n : ℤ)
  where

  htpy-right-circle-unit-map-torus-𝕊¹ :
    right-circle-map-torus (unit-map-torus-𝕊¹ n) ~ power-int-𝕊¹ n
  htpy-right-circle-unit-map-torus-𝕊¹ t =
    left-unit-law-mul-𝕊¹ (power-int-𝕊¹ n t)
```

### The power maps of the circle act on the first cohomology group by integer multiples

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    preserves-add-map-precomp-cohomology-Ab-power-int-𝕊¹ :
      (k m : ℤ) (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab (power-int-𝕊¹ (k +ℤ m)) A 1 θ ＝
      add-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( map-precomp-cohomology-Ab (power-int-𝕊¹ k) A 1 θ)
        ( map-precomp-cohomology-Ab (power-int-𝕊¹ m) A 1 θ)
    preserves-add-map-precomp-cohomology-Ab-power-int-𝕊¹ k m θ =
      ( inv
        ( htpy-map-precomp-cohomology-Ab A 1
          ( htpy-diagonal-circle-map-torus-𝕊¹ m k)
          ( θ))) ∙
      ( compute-map-precomp-cohomology-Ab-diagonal-circle-map-torus
        ( map-torus-𝕊¹ m k)
        ( A)
        ( θ)) ∙
      ( ap-binary
        ( add-Ab (cohomology-Ab 𝕊¹ A 1))
        ( htpy-map-precomp-cohomology-Ab A 1
          ( htpy-left-circle-map-torus-𝕊¹ m k)
          ( θ))
        ( htpy-map-precomp-cohomology-Ab A 1
          ( htpy-right-circle-map-torus-𝕊¹ m k)
          ( θ))) ∙
      ( commutative-add-Ab (cohomology-Ab 𝕊¹ A 1) _ _)

    compute-map-precomp-cohomology-Ab-power-int-zero-𝕊¹ :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab (power-int-𝕊¹ zero-ℤ) A 1 θ ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1)
    compute-map-precomp-cohomology-Ab-power-int-zero-𝕊¹ θ =
      ( htpy-map-precomp-cohomology-Ab A 1 htpy-const-power-int-zero-𝕊¹ θ) ∙
      ( is-zero-map-precomp-cohomology-Ab-succ-const 𝕊¹ base-𝕊¹ A 0 θ)

    compute-map-precomp-cohomology-Ab-power-int-one-𝕊¹ :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab (power-int-𝕊¹ one-ℤ) A 1 θ ＝ θ
    compute-map-precomp-cohomology-Ab-power-int-one-𝕊¹ θ =
      ( htpy-map-precomp-cohomology-Ab A 1 htpy-id-power-int-one-𝕊¹ θ) ∙
      ( preserves-id-map-precomp-cohomology-Ab 𝕊¹ A 1 θ)

    compute-map-precomp-cohomology-Ab-power-int-neg-one-𝕊¹ :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab (power-int-𝕊¹ neg-one-ℤ) A 1 θ ＝
      neg-Ab (cohomology-Ab 𝕊¹ A 1) θ
    compute-map-precomp-cohomology-Ab-power-int-neg-one-𝕊¹ θ =
      is-injective-add-Ab'
        ( cohomology-Ab 𝕊¹ A 1)
        ( θ)
        ( ( ap
            ( add-Ab (cohomology-Ab 𝕊¹ A 1) _)
            ( inv (compute-map-precomp-cohomology-Ab-power-int-one-𝕊¹ θ))) ∙
          ( inv
            ( preserves-add-map-precomp-cohomology-Ab-power-int-𝕊¹
              ( neg-one-ℤ)
              ( one-ℤ)
              ( θ))) ∙
          ( compute-map-precomp-cohomology-Ab-power-int-zero-𝕊¹ θ) ∙
          ( inv (left-inverse-law-add-Ab (cohomology-Ab 𝕊¹ A 1) θ)))

  compute-map-precomp-cohomology-Ab-power-int-add-𝕊¹ :
    (k m : ℤ) (θ : type-cohomology-Ab 𝕊¹ A 1) →
    map-precomp-cohomology-Ab (power-int-𝕊¹ k) A 1 θ ＝
    integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k θ →
    map-precomp-cohomology-Ab (power-int-𝕊¹ m) A 1 θ ＝
    integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) m θ →
    map-precomp-cohomology-Ab (power-int-𝕊¹ (k +ℤ m)) A 1 θ ＝
    integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) (k +ℤ m) θ
  compute-map-precomp-cohomology-Ab-power-int-add-𝕊¹ k m θ α β =
    ( preserves-add-map-precomp-cohomology-Ab-power-int-𝕊¹ k m θ) ∙
    ( ap-binary (add-Ab (cohomology-Ab 𝕊¹ A 1)) α β) ∙
    ( inv
      ( distributive-integer-multiple-add-Ab (cohomology-Ab 𝕊¹ A 1) θ k m))

  compute-map-precomp-cohomology-Ab-power-int-𝕊¹ :
    (k : ℤ) (θ : type-cohomology-Ab 𝕊¹ A 1) →
    map-precomp-cohomology-Ab (power-int-𝕊¹ k) A 1 θ ＝
    integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k θ
  compute-map-precomp-cohomology-Ab-power-int-𝕊¹ k θ =
    ind-ℤ
      ( λ k →
        map-precomp-cohomology-Ab (power-int-𝕊¹ k) A 1 θ ＝
        integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k θ)
      ( p-1)
      ( λ m →
        compute-map-precomp-cohomology-Ab-power-int-add-𝕊¹
          ( neg-one-ℤ)
          ( inl m)
          ( θ)
          ( p-1))
      ( ( compute-map-precomp-cohomology-Ab-power-int-zero-𝕊¹ θ) ∙
        ( inv (integer-multiple-zero-Ab (cohomology-Ab 𝕊¹ A 1) θ)))
      ( p1)
      ( λ m →
        compute-map-precomp-cohomology-Ab-power-int-add-𝕊¹
          ( one-ℤ)
          ( inr (inr m))
          ( θ)
          ( p1))
      ( k)
    where
    p-1 :
      map-precomp-cohomology-Ab (power-int-𝕊¹ neg-one-ℤ) A 1 θ ＝
      integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) neg-one-ℤ θ
    p-1 =
      ( compute-map-precomp-cohomology-Ab-power-int-neg-one-𝕊¹ θ) ∙
      ( inv (integer-multiple-neg-one-Ab (cohomology-Ab 𝕊¹ A 1) θ))
    p1 :
      map-precomp-cohomology-Ab (power-int-𝕊¹ one-ℤ) A 1 θ ＝
      integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) one-ℤ θ
    p1 =
      ( compute-map-precomp-cohomology-Ab-power-int-one-𝕊¹ θ) ∙
      ( inv (integer-multiple-one-Ab (cohomology-Ab 𝕊¹ A 1) θ))
```

### Pointed endomaps of the circle that send the loop to its `k`-th power act on the first cohomology group by `k`

```agda
module _
  {l : Level} (A : Ab l) (f : 𝕊¹-Pointed-Type →∗ 𝕊¹-Pointed-Type) (k : ℤ)
  (α : map-Ω f loop-𝕊¹ ＝ power-int-Ω k 𝕊¹-Pointed-Type loop-𝕊¹)
  where

  compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ :
    (θ : type-cohomology-Ab 𝕊¹ A 1) →
    map-precomp-cohomology-Ab (map-pointed-map f) A 1 θ ＝
    integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) k θ
  compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ θ =
    ( htpy-map-precomp-cohomology-Ab A 1
      ( htpy-eq-map-Ω-loop-𝕊¹ f
        ( pointed-map-power-int-𝕊¹ k)
        ( α ∙ inv (compute-map-Ω-power-int-𝕊¹ k)))
      ( θ)) ∙
    ( compute-map-precomp-cohomology-Ab-power-int-𝕊¹ A k θ)
```

### The action of the maps `[s , n]` from the torus to the circle on the first cohomology group

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-restriction-axes-map-precomp-cohomology-Ab-map-torus-𝕊¹ :
      (s n : ℤ) (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0 base-𝕊¹
        ( map-precomp-cohomology-Ab (map-torus-𝕊¹ s n) A 1 θ) ＝
      ( integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) s θ ,
        integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) n θ)
    compute-restriction-axes-map-precomp-cohomology-Ab-map-torus-𝕊¹ s n θ =
      eq-pair
        ( ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( map-torus-𝕊¹ s n)
              ( left-axis-product-𝕊¹)
              ( A)
              ( 1)
              ( θ))) ∙
          ( htpy-map-precomp-cohomology-Ab A 1
            ( htpy-left-circle-map-torus-𝕊¹ s n)
            ( θ)) ∙
          ( compute-map-precomp-cohomology-Ab-power-int-𝕊¹ A s θ))
        ( ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( map-torus-𝕊¹ s n)
              ( right-axis-product-𝕊¹ base-𝕊¹)
              ( A)
              ( 1)
              ( θ))) ∙
          ( htpy-map-precomp-cohomology-Ab A 1
            ( htpy-right-circle-map-torus-𝕊¹ s n)
            ( θ)) ∙
          ( compute-map-precomp-cohomology-Ab-power-int-𝕊¹ A n θ))

    compute-restriction-axes-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ :
      (n : ℤ) (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-restriction-axes-cohomology-Ab-product-𝕊¹ A 0 base-𝕊¹
        ( map-precomp-cohomology-Ab (unit-map-torus-𝕊¹ n) A 1 θ) ＝
      ( θ , integer-multiple-Ab (cohomology-Ab 𝕊¹ A 1) n θ)
    compute-restriction-axes-map-precomp-cohomology-Ab-unit-map-torus-𝕊¹ n θ =
      eq-pair
        ( ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( unit-map-torus-𝕊¹ n)
              ( left-axis-product-𝕊¹)
              ( A)
              ( 1)
              ( θ))) ∙
          ( htpy-map-precomp-cohomology-Ab A 1
            ( compute-left-circle-unit-map-torus-𝕊¹ n)
            ( θ)) ∙
          ( preserves-id-map-precomp-cohomology-Ab 𝕊¹ A 1 θ))
        ( ( inv
            ( preserves-comp-map-precomp-cohomology-Ab
              ( unit-map-torus-𝕊¹ n)
              ( right-axis-product-𝕊¹ base-𝕊¹)
              ( A)
              ( 1)
              ( θ))) ∙
          ( htpy-map-precomp-cohomology-Ab A 1
            ( htpy-right-circle-unit-map-torus-𝕊¹ n)
            ( θ)) ∙
          ( compute-map-precomp-cohomology-Ab-power-int-𝕊¹ A n θ))
```

### If multiplication by `k` is an equivalence on `A`, then it is an equivalence on the first cohomology group of the circle

```agda
module _
  {l : Level} (A : Ab l) (k : ℕ)
  where

  abstract
    is-equiv-multiple-first-cohomology-Ab-𝕊¹ :
      is-equiv (multiple-Ab A k) →
      is-equiv (multiple-Ab (cohomology-Ab 𝕊¹ A 1) k)
    is-equiv-multiple-first-cohomology-Ab-𝕊¹ H =
      is-equiv-left-factor
        ( multiple-Ab (cohomology-Ab 𝕊¹ A 1) k)
        ( map-first-cohomology-Ab-𝕊¹ A)
        ( is-equiv-htpy
          ( map-first-cohomology-Ab-𝕊¹ A ∘ multiple-Ab A k)
          ( inv-htpy
            ( preserves-powers-hom-Group
              ( group-Ab A)
              ( group-Ab (cohomology-Ab 𝕊¹ A 1))
              ( hom-first-cohomology-Ab-𝕊¹ A)
              ( k)))
          ( is-equiv-comp
            ( map-first-cohomology-Ab-𝕊¹ A)
            ( multiple-Ab A k)
            ( H)
            ( is-equiv-map-first-cohomology-Ab-𝕊¹ A)))
        ( is-equiv-map-first-cohomology-Ab-𝕊¹ A)
```
