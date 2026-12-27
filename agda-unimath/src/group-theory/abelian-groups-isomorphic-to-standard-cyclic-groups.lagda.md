# Abelian groups isomorphic to standard cyclic groups

```agda
module group-theory.abelian-groups-isomorphic-to-standard-cyclic-groups where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.divisibility-integers
open import elementary-number-theory.group-of-integers
open import elementary-number-theory.integers
open import elementary-number-theory.modular-arithmetic
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.natural-numbers
open import elementary-number-theory.parity-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.standard-cyclic-groups
open import elementary-number-theory.standard-cyclic-rings

open import foundation.action-on-identifications-functions
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.homomorphisms-standard-cyclic-group-of-order-two-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups
```

</details>

## Idea

Consider a [homomorphism](group-theory.homomorphisms-abelian-groups.md) `h` from
the group `ℤ` or from a
[standard cyclic group](elementary-number-theory.standard-cyclic-groups.md)
`ℤ/k` to an [abelian group](group-theory.abelian-groups.md) `B`, and suppose
that the underlying map of `h` is an
[equivalence](foundation-core.equivalences.md). Then every element of `B` is an
[integer multiple](group-theory.integer-multiples-of-elements-abelian-groups.md)
of `h 1`, and `n(h 1) ＝ 0` if and only if `k` divides `n`.

## Properties

### Abelian groups isomorphic to `ℤ`

```agda
module _
  {l : Level} (B : Ab l) (h : hom-Ab ℤ-Ab B)
  (H : is-equiv (map-hom-Ab ℤ-Ab B h))
  where

  abstract
    compute-integer-multiple-map-one-is-equiv-hom-ℤ-Ab :
      (n : ℤ) →
      integer-multiple-Ab B n (map-hom-Ab ℤ-Ab B h one-ℤ) ＝
      map-hom-Ab ℤ-Ab B h n
    compute-integer-multiple-map-one-is-equiv-hom-ℤ-Ab n =
      ( inv (preserves-integer-multiples-hom-Ab ℤ-Ab B h n one-ℤ)) ∙
      ( ap (map-hom-Ab ℤ-Ab B h) (integer-multiple-one-ℤ-Ring n))

    is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab :
      (x : type-Ab B) →
      Σ ℤ (λ n → integer-multiple-Ab B n (map-hom-Ab ℤ-Ab B h one-ℤ) ＝ x)
    is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x =
      ( map-inv-is-equiv H x ,
        ( compute-integer-multiple-map-one-is-equiv-hom-ℤ-Ab
          ( map-inv-is-equiv H x)) ∙
        ( is-section-map-inv-is-equiv H x))

    is-injective-integer-multiple-map-one-is-equiv-hom-ℤ-Ab :
      (m n : ℤ) →
      integer-multiple-Ab B m (map-hom-Ab ℤ-Ab B h one-ℤ) ＝
      integer-multiple-Ab B n (map-hom-Ab ℤ-Ab B h one-ℤ) →
      m ＝ n
    is-injective-integer-multiple-map-one-is-equiv-hom-ℤ-Ab m n p =
      is-injective-is-equiv H
        ( ( inv (compute-integer-multiple-map-one-is-equiv-hom-ℤ-Ab m)) ∙
          ( p) ∙
          ( compute-integer-multiple-map-one-is-equiv-hom-ℤ-Ab n))

    is-even-eq-integer-multiple-two-map-one-is-equiv-hom-ℤ-Ab :
      (n : ℤ) (x : type-Ab B) →
      integer-multiple-Ab B (int-ℕ 2) x ＝
      integer-multiple-Ab B n (map-hom-Ab ℤ-Ab B h one-ℤ) →
      is-even-ℤ n
    is-even-eq-integer-multiple-two-map-one-is-equiv-hom-ℤ-Ab n x p =
      ( pr1 (is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x) ,
        is-injective-integer-multiple-map-one-is-equiv-hom-ℤ-Ab
          ( pr1 (is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x) *ℤ int-ℕ 2)
          ( n)
          ( ( integer-multiple-mul-Ab B
              ( pr1 (is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x))
              ( int-ℕ 2)
              ( map-hom-Ab ℤ-Ab B h one-ℤ)) ∙
            ( swap-integer-multiple-Ab B
              ( pr1 (is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x))
              ( int-ℕ 2)
              ( map-hom-Ab ℤ-Ab B h one-ℤ)) ∙
            ( ap
              ( integer-multiple-Ab B (int-ℕ 2))
              ( pr2 (is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x))) ∙
            ( p)))

    is-zero-is-zero-integer-multiple-two-is-equiv-hom-ℤ-Ab :
      (x : type-Ab B) →
      integer-multiple-Ab B (int-ℕ 2) x ＝ zero-Ab B → x ＝ zero-Ab B
    is-zero-is-zero-integer-multiple-two-is-equiv-hom-ℤ-Ab x p =
      ( inv (pr2 (is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x))) ∙
      ( ap
        ( λ k → integer-multiple-Ab B k (map-hom-Ab ℤ-Ab B h one-ℤ))
        ( f
          ( is-zero-is-zero-mul-ℤ
            ( pr1 (is-integer-multiple-map-one-is-equiv-hom-ℤ-Ab x))
            ( int-ℕ 2)
            ( pr2
              ( is-even-eq-integer-multiple-two-map-one-is-equiv-hom-ℤ-Ab
                ( zero-ℤ)
                ( x)
                ( ( p) ∙
                  ( inv
                    ( integer-multiple-zero-Ab B
                      ( map-hom-Ab ℤ-Ab B h one-ℤ))))))))) ∙
      ( integer-multiple-zero-Ab B (map-hom-Ab ℤ-Ab B h one-ℤ))
      where
      f : {k : ℤ} → is-zero-ℤ k + is-zero-ℤ (int-ℕ 2) → k ＝ zero-ℤ
      f (inl q) = q
      f (inr ())

```

### Abelian groups isomorphic to `ℤ/k`

```agda
module _
  (k : ℕ) {l : Level} (B : Ab l) (h : hom-Ab (ℤ-Mod-Ab k) B)
  (H : is-equiv (map-hom-Ab (ℤ-Mod-Ab k) B h))
  where

  abstract
    compute-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab :
      (n : ℤ) →
      integer-multiple-Ab B n (map-hom-Ab (ℤ-Mod-Ab k) B h (one-ℤ-Mod k)) ＝
      map-hom-Ab (ℤ-Mod-Ab k) B h (mod-ℤ k n)
    compute-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab n =
      ( inv
        ( preserves-integer-multiples-hom-Ab
          ( ℤ-Mod-Ab k)
          ( B)
          ( h)
          ( n)
          ( one-ℤ-Mod k))) ∙
      ( ap
        ( map-hom-Ab (ℤ-Mod-Ab k) B h)
        ( compute-integer-multiple-one-ℤ-Mod k n))

    is-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab :
      (x : type-Ab B) →
      Σ ( ℤ)
        ( λ n →
          integer-multiple-Ab B n
            ( map-hom-Ab (ℤ-Mod-Ab k) B h (one-ℤ-Mod k)) ＝
          x)
    is-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab x =
      ( int-ℤ-Mod k (map-inv-is-equiv H x) ,
        ( compute-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab
          ( int-ℤ-Mod k (map-inv-is-equiv H x))) ∙
        ( ap
          ( map-hom-Ab (ℤ-Mod-Ab k) B h)
          ( is-section-int-ℤ-Mod k (map-inv-is-equiv H x))) ∙
        ( is-section-map-inv-is-equiv H x))

    div-is-zero-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab :
      (n : ℤ) →
      integer-multiple-Ab B n (map-hom-Ab (ℤ-Mod-Ab k) B h (one-ℤ-Mod k)) ＝
      zero-Ab B →
      div-ℤ (int-ℕ k) n
    div-is-zero-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab n p =
      div-is-zero-mod-ℤ k n
        ( is-injective-is-equiv H
          ( ( inv (compute-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab n)) ∙
            ( p) ∙
            ( inv (preserves-zero-hom-Ab (ℤ-Mod-Ab k) B h))))

    is-zero-integer-multiple-map-one-div-is-equiv-hom-ℤ-Mod-Ab :
      (n : ℤ) → div-ℤ (int-ℕ k) n →
      integer-multiple-Ab B n (map-hom-Ab (ℤ-Mod-Ab k) B h (one-ℤ-Mod k)) ＝
      zero-Ab B
    is-zero-integer-multiple-map-one-div-is-equiv-hom-ℤ-Mod-Ab n K =
      ( compute-integer-multiple-map-one-is-equiv-hom-ℤ-Mod-Ab n) ∙
      ( ap (map-hom-Ab (ℤ-Mod-Ab k) B h) (is-zero-mod-div-ℤ k n K)) ∙
      ( preserves-zero-hom-Ab (ℤ-Mod-Ab k) B h)
```

### Abelian groups isomorphic to `ℤ/2`

```agda
module _
  {l : Level} (B : Ab l) (h : hom-Ab (ℤ-Mod-Ab 2) B)
  (H : is-equiv (map-hom-Ab (ℤ-Mod-Ab 2) B h))
  where

  abstract
    is-zero-integer-multiple-two-is-equiv-hom-ℤ-Mod-2-Ab :
      (x : type-Ab B) → integer-multiple-Ab B (int-ℕ 2) x ＝ zero-Ab B
    is-zero-integer-multiple-two-is-equiv-hom-ℤ-Mod-2-Ab x =
      ( ap
        ( integer-multiple-Ab B (int-ℕ 2))
        ( inv (is-section-map-inv-is-equiv H x))) ∙
      ( inv
        ( preserves-integer-multiples-hom-Ab
          ( ℤ-Mod-Ab 2)
          ( B)
          ( h)
          ( int-ℕ 2)
          ( map-inv-is-equiv H x))) ∙
      ( ap
        ( map-hom-Ab (ℤ-Mod-Ab 2) B h)
        ( is-zero-integer-multiple-two-ℤ-Mod-2 (map-inv-is-equiv H x))) ∙
      ( preserves-zero-hom-Ab (ℤ-Mod-Ab 2) B h)
```
