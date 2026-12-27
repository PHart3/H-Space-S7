# Set truncations of loop spaces

```agda
module synthetic-homotopy-theory.set-truncations-loop-spaces where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.functoriality-set-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.set-truncations
open import foundation.sets
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.groups
open import group-theory.homomorphisms-groups
open import group-theory.multiples-of-elements-abelian-groups
open import group-theory.semigroups

open import structured-types.pointed-types

open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

The [set truncation](foundation.set-truncations.md) of the
[loop space](synthetic-homotopy-theory.loop-spaces.md) of a
[pointed type](structured-types.pointed-types.md) `A` is a
[group](group-theory.groups.md) under concatenation of loops. If concatenation
of loops of `A` is commutative, then this group is
[abelian](group-theory.abelian-groups.md). A map `Ω A → Ω B` that preserves
concatenation induces a
[group homomorphism](group-theory.homomorphisms-groups.md) between the set
truncations. If concatenation is commutative, then multiples in the group are
powers of loops, so that multiplication by `m` is an
[equivalence](foundation-core.equivalences.md) if the power map `ω ↦ ωᵐ` is.

## Definitions

### The set truncation of a loop space

```agda
module _
  {l : Level} (A : Pointed-Type l)
  where

  set-trunc-Ω : Set l
  set-trunc-Ω = trunc-Set (type-Ω A)

  type-trunc-Ω : UU l
  type-trunc-Ω = type-trunc-Set (type-Ω A)

  refl-trunc-Ω : type-trunc-Ω
  refl-trunc-Ω = unit-trunc-Set (refl-Ω A)

  mul-trunc-Ω : type-trunc-Ω → type-trunc-Ω → type-trunc-Ω
  mul-trunc-Ω = binary-map-trunc-Set (mul-Ω A)

  inv-trunc-Ω : type-trunc-Ω → type-trunc-Ω
  inv-trunc-Ω = map-trunc-Set (inv-Ω A)

  compute-mul-trunc-Ω :
    (p q : type-Ω A) →
    mul-trunc-Ω (unit-trunc-Set p) (unit-trunc-Set q) ＝
    unit-trunc-Set (mul-Ω A p q)
  compute-mul-trunc-Ω = compute-unit-binary-map-trunc-Set (mul-Ω A)

  compute-inv-trunc-Ω :
    (p : type-Ω A) →
    inv-trunc-Ω (unit-trunc-Set p) ＝ unit-trunc-Set (inv-Ω A p)
  compute-inv-trunc-Ω = naturality-unit-trunc-Set (inv-Ω A)
```

### The group structure on the set truncation of a loop space

```agda
module _
  {l : Level} (A : Pointed-Type l)
  where

  abstract
    associative-mul-trunc-Ω :
      (x y z : type-trunc-Ω A) →
      mul-trunc-Ω A (mul-trunc-Ω A x y) z ＝
      mul-trunc-Ω A x (mul-trunc-Ω A y z)
    associative-mul-trunc-Ω =
      apply-thrice-dependent-universal-property-trunc-Set'
        { B = λ _ → type-Ω A}
        { C = λ _ _ → type-Ω A}
        ( λ x y z →
          set-Prop
            ( Id-Prop
              ( set-trunc-Ω A)
              ( mul-trunc-Ω A (mul-trunc-Ω A x y) z)
              ( mul-trunc-Ω A x (mul-trunc-Ω A y z))))
        ( λ p q r →
          ( ap
            ( λ t → mul-trunc-Ω A t (unit-trunc-Set r))
            ( compute-mul-trunc-Ω A p q)) ∙
          ( compute-mul-trunc-Ω A (p ∙ q) r) ∙
          ( ap unit-trunc-Set (associative-mul-Ω A p q r)) ∙
          ( inv (compute-mul-trunc-Ω A p (q ∙ r))) ∙
          ( inv
            ( ap
              ( mul-trunc-Ω A (unit-trunc-Set p))
              ( compute-mul-trunc-Ω A q r))))

    left-unit-law-mul-trunc-Ω :
      (x : type-trunc-Ω A) → mul-trunc-Ω A (refl-trunc-Ω A) x ＝ x
    left-unit-law-mul-trunc-Ω =
      apply-dependent-universal-property-trunc-Set'
        ( λ x →
          set-Prop
            ( Id-Prop (set-trunc-Ω A) (mul-trunc-Ω A (refl-trunc-Ω A) x) x))
        ( λ p → compute-mul-trunc-Ω A refl p)

    right-unit-law-mul-trunc-Ω :
      (x : type-trunc-Ω A) → mul-trunc-Ω A x (refl-trunc-Ω A) ＝ x
    right-unit-law-mul-trunc-Ω =
      apply-dependent-universal-property-trunc-Set'
        ( λ x →
          set-Prop
            ( Id-Prop (set-trunc-Ω A) (mul-trunc-Ω A x (refl-trunc-Ω A)) x))
        ( λ p →
          ( compute-mul-trunc-Ω A p refl) ∙
          ( ap unit-trunc-Set (right-unit-law-mul-Ω A p)))

    left-inverse-law-mul-trunc-Ω :
      (x : type-trunc-Ω A) →
      mul-trunc-Ω A (inv-trunc-Ω A x) x ＝ refl-trunc-Ω A
    left-inverse-law-mul-trunc-Ω =
      apply-dependent-universal-property-trunc-Set'
        ( λ x →
          set-Prop
            ( Id-Prop
              ( set-trunc-Ω A)
              ( mul-trunc-Ω A (inv-trunc-Ω A x) x)
              ( refl-trunc-Ω A)))
        ( λ p →
          ( ap
            ( λ t → mul-trunc-Ω A t (unit-trunc-Set p))
            ( compute-inv-trunc-Ω A p)) ∙
          ( compute-mul-trunc-Ω A (inv p) p) ∙
          ( ap unit-trunc-Set (left-inverse-law-mul-Ω A p)))

    right-inverse-law-mul-trunc-Ω :
      (x : type-trunc-Ω A) →
      mul-trunc-Ω A x (inv-trunc-Ω A x) ＝ refl-trunc-Ω A
    right-inverse-law-mul-trunc-Ω =
      apply-dependent-universal-property-trunc-Set'
        ( λ x →
          set-Prop
            ( Id-Prop
              ( set-trunc-Ω A)
              ( mul-trunc-Ω A x (inv-trunc-Ω A x))
              ( refl-trunc-Ω A)))
        ( λ p →
          ( ap
            ( mul-trunc-Ω A (unit-trunc-Set p))
            ( compute-inv-trunc-Ω A p)) ∙
          ( compute-mul-trunc-Ω A p (inv p)) ∙
          ( ap unit-trunc-Set (right-inverse-law-mul-Ω A p)))

  semigroup-trunc-Ω : Semigroup l
  pr1 semigroup-trunc-Ω = set-trunc-Ω A
  pr1 (pr2 semigroup-trunc-Ω) = mul-trunc-Ω A
  pr2 (pr2 semigroup-trunc-Ω) = associative-mul-trunc-Ω

  group-trunc-Ω : Group l
  pr1 group-trunc-Ω = semigroup-trunc-Ω
  pr1 (pr1 (pr2 group-trunc-Ω)) = refl-trunc-Ω A
  pr1 (pr2 (pr1 (pr2 group-trunc-Ω))) = left-unit-law-mul-trunc-Ω
  pr2 (pr2 (pr1 (pr2 group-trunc-Ω))) = right-unit-law-mul-trunc-Ω
  pr1 (pr2 (pr2 group-trunc-Ω)) = inv-trunc-Ω A
  pr1 (pr2 (pr2 (pr2 group-trunc-Ω))) = left-inverse-law-mul-trunc-Ω
  pr2 (pr2 (pr2 (pr2 group-trunc-Ω))) = right-inverse-law-mul-trunc-Ω
```

### The abelian group on the set truncation of a loop space with commutative concatenation

```agda
module _
  {l : Level} (A : Pointed-Type l)
  (H : (p q : type-Ω A) → p ∙ q ＝ q ∙ p)
  where

  abstract
    commutative-mul-trunc-Ω :
      (x y : type-trunc-Ω A) → mul-trunc-Ω A x y ＝ mul-trunc-Ω A y x
    commutative-mul-trunc-Ω =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → type-Ω A}
        ( λ x y →
          set-Prop
            ( Id-Prop (set-trunc-Ω A) (mul-trunc-Ω A x y) (mul-trunc-Ω A y x)))
        ( λ p q →
          ( compute-mul-trunc-Ω A p q) ∙
          ( ap unit-trunc-Set (H p q)) ∙
          ( inv (compute-mul-trunc-Ω A q p)))

  ab-trunc-Ω : Ab l
  pr1 ab-trunc-Ω = group-trunc-Ω A
  pr2 ab-trunc-Ω = commutative-mul-trunc-Ω
```

### Multiples in the abelian group on the set truncation of a loop space are powers of loops

```agda
module _
  {l : Level} (A : Pointed-Type l)
  (H : (p q : type-Ω A) → p ∙ q ＝ q ∙ p)
  where

  abstract
    compute-multiple-ab-trunc-Ω :
      (m : ℕ) (p : type-Ω A) →
      multiple-Ab (ab-trunc-Ω A H) m (unit-trunc-Set p) ＝
      unit-trunc-Set (power-nat-Ω m A p)
    compute-multiple-ab-trunc-Ω zero-ℕ p = refl
    compute-multiple-ab-trunc-Ω (succ-ℕ zero-ℕ) p = refl
    compute-multiple-ab-trunc-Ω (succ-ℕ (succ-ℕ m)) p =
      ( ap
        ( λ x → mul-trunc-Ω A x (unit-trunc-Set p))
        ( compute-multiple-ab-trunc-Ω (succ-ℕ m) p)) ∙
      ( compute-mul-trunc-Ω A (power-nat-Ω (succ-ℕ m) A p) p)

    is-equiv-multiple-ab-trunc-Ω :
      (m : ℕ) → is-equiv (power-nat-Ω m A) →
      is-equiv (multiple-Ab (ab-trunc-Ω A H) m)
    is-equiv-multiple-ab-trunc-Ω m K =
      is-equiv-htpy
        ( map-trunc-Set (power-nat-Ω m A))
        ( inv-htpy
          ( htpy-uniqueness-map-trunc-Set
            ( power-nat-Ω m A)
            ( multiple-Ab (ab-trunc-Ω A H) m)
            ( compute-multiple-ab-trunc-Ω m)))
        ( is-equiv-map-trunc-Set (power-nat-Ω m A , K))
```

### The homomorphism induced by a map of loop spaces that preserves concatenation

```agda
module _
  {l1 l2 : Level} (A : Pointed-Type l1) (B : Pointed-Type l2)
  (φ : type-Ω A → type-Ω B)
  (μ : (p q : type-Ω A) → φ (p ∙ q) ＝ φ p ∙ φ q)
  where

  abstract
    preserves-mul-map-trunc-Ω :
      (x y : type-trunc-Ω A) →
      map-trunc-Set φ (mul-trunc-Ω A x y) ＝
      mul-trunc-Ω B (map-trunc-Set φ x) (map-trunc-Set φ y)
    preserves-mul-map-trunc-Ω =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → type-Ω A}
        ( λ x y →
          set-Prop
            ( Id-Prop
              ( set-trunc-Ω B)
              ( map-trunc-Set φ (mul-trunc-Ω A x y))
              ( mul-trunc-Ω B (map-trunc-Set φ x) (map-trunc-Set φ y))))
        ( λ p q →
          ( ap (map-trunc-Set φ) (compute-mul-trunc-Ω A p q)) ∙
          ( naturality-unit-trunc-Set φ (p ∙ q)) ∙
          ( ap unit-trunc-Set (μ p q)) ∙
          ( inv (compute-mul-trunc-Ω B (φ p) (φ q))) ∙
          ( inv
            ( ap-binary
              ( mul-trunc-Ω B)
              ( naturality-unit-trunc-Set φ p)
              ( naturality-unit-trunc-Set φ q))))

  hom-group-trunc-Ω : hom-Group (group-trunc-Ω A) (group-trunc-Ω B)
  pr1 hom-group-trunc-Ω = map-trunc-Set φ
  pr2 hom-group-trunc-Ω {x} {y} = preserves-mul-map-trunc-Ω x y
```
