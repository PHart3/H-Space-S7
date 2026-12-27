# The dependent universal property of the natural numbers

```agda
module elementary-number-theory.dependent-universal-property-natural-numbers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-function-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.fundamental-theorem-of-identity-types
open import foundation.homotopies
open import foundation.homotopy-induction
open import foundation.identity-types
open import foundation.structure-identity-principle
open import foundation.torsorial-type-families
open import foundation.universe-levels
```

</details>

## Idea

Consider a family of types `F` over the
[natural numbers](elementary-number-theory.natural-numbers.md) equipped with a
family of maps `φ k : F k → F (k + 1)`. A
{{#concept "structure preserving section" Disambiguation="of a family over the natural numbers" Agda=structure-preserving-section-ℕ}}
of `(F , φ)` is a dependent function `h : (k : ℕ) → F k` equipped with
[identifications](foundation-core.identity-types.md)

```text
  φ k (h k) ＝ h (k + 1).
```

The **dependent universal property of the natural numbers** asserts that
evaluating a structure preserving section at `0` is an
[equivalence](foundation-core.equivalences.md). In other words, a structure
preserving section is uniquely determined by its value at `0`. More generally,
this holds if we replace the identity types of the types `F (k + 1)` by
arbitrary reflexive relations `R k` such that the families `x' ↦ R k x' x` are
[torsorial](foundation-core.torsorial-type-families.md).

This generalizes the
[universal property of the natural numbers](elementary-number-theory.universal-property-natural-numbers.md)
to dependent functions.

## Definitions

### Structure preserving sections of families over the natural numbers

```agda
module _
  {l : Level} (F : ℕ → UU l) (φ : (k : ℕ) → F k → F (succ-ℕ k))
  where

  structure-preserving-section-ℕ : UU l
  structure-preserving-section-ℕ =
    Σ ((k : ℕ) → F k) (λ h → (k : ℕ) → φ k (h k) ＝ h (succ-ℕ k))

  ev-zero-structure-preserving-section-ℕ :
    structure-preserving-section-ℕ → F zero-ℕ
  ev-zero-structure-preserving-section-ℕ h = pr1 h zero-ℕ

  rec-structure-preserving-section-ℕ : F zero-ℕ → (k : ℕ) → F k
  rec-structure-preserving-section-ℕ x zero-ℕ = x
  rec-structure-preserving-section-ℕ x (succ-ℕ k) =
    φ k (rec-structure-preserving-section-ℕ x k)

  structure-preserving-section-point-ℕ :
    F zero-ℕ → structure-preserving-section-ℕ
  pr1 (structure-preserving-section-point-ℕ x) =
    rec-structure-preserving-section-ℕ x
  pr2 (structure-preserving-section-point-ℕ x) k = refl
```

### Structure preserving sections with respect to a family of relations

```agda
module _
  {l1 l2 : Level} (F : ℕ → UU l1) (φ : (k : ℕ) → F k → F (succ-ℕ k))
  (R : (k : ℕ) → F (succ-ℕ k) → F (succ-ℕ k) → UU l2)
  where

  relational-structure-preserving-section-ℕ : UU (l1 ⊔ l2)
  relational-structure-preserving-section-ℕ =
    Σ ((k : ℕ) → F k) (λ h → (k : ℕ) → R k (h (succ-ℕ k)) (φ k (h k)))

  relational-structure-preserving-section-point-ℕ :
    ((k : ℕ) (x : F (succ-ℕ k)) → R k x x) →
    F zero-ℕ → relational-structure-preserving-section-ℕ
  pr1 (relational-structure-preserving-section-point-ℕ r x) =
    rec-structure-preserving-section-ℕ F φ x
  pr2 (relational-structure-preserving-section-point-ℕ r x) k =
    r k (rec-structure-preserving-section-ℕ F φ x (succ-ℕ k))
```

## Properties

### Characterization of the identity type of the type of structure preserving sections

```agda
module _
  {l : Level} (F : ℕ → UU l) (φ : (k : ℕ) → F k → F (succ-ℕ k))
  where

  htpy-structure-preserving-section-ℕ :
    (h h' : structure-preserving-section-ℕ F φ) → UU l
  htpy-structure-preserving-section-ℕ (h , E) (h' , E') =
    Σ ( h ~ h')
      ( λ α → (k : ℕ) → E k ∙ α (succ-ℕ k) ＝ ap (φ k) (α k) ∙ E' k)

  refl-htpy-structure-preserving-section-ℕ :
    (h : structure-preserving-section-ℕ F φ) →
    htpy-structure-preserving-section-ℕ h h
  refl-htpy-structure-preserving-section-ℕ (h , E) =
    ( refl-htpy , λ k → right-unit)

  htpy-eq-structure-preserving-section-ℕ :
    (h h' : structure-preserving-section-ℕ F φ) →
    h ＝ h' → htpy-structure-preserving-section-ℕ h h'
  htpy-eq-structure-preserving-section-ℕ h .h refl =
    refl-htpy-structure-preserving-section-ℕ h

  abstract
    is-torsorial-htpy-structure-preserving-section-ℕ :
      (h : structure-preserving-section-ℕ F φ) →
      is-torsorial (htpy-structure-preserving-section-ℕ h)
    is-torsorial-htpy-structure-preserving-section-ℕ (h , E) =
      is-torsorial-Eq-structure
        ( is-torsorial-htpy h)
        ( h , refl-htpy)
        ( is-torsorial-Eq-Π (λ k → is-torsorial-Id (E k ∙ refl)))

    is-equiv-htpy-eq-structure-preserving-section-ℕ :
      (h h' : structure-preserving-section-ℕ F φ) →
      is-equiv (htpy-eq-structure-preserving-section-ℕ h h')
    is-equiv-htpy-eq-structure-preserving-section-ℕ h =
      fundamental-theorem-id
        ( is-torsorial-htpy-structure-preserving-section-ℕ h)
        ( htpy-eq-structure-preserving-section-ℕ h)

  eq-htpy-structure-preserving-section-ℕ :
    (h h' : structure-preserving-section-ℕ F φ) →
    htpy-structure-preserving-section-ℕ h h' → h ＝ h'
  eq-htpy-structure-preserving-section-ℕ h h' =
    map-inv-is-equiv (is-equiv-htpy-eq-structure-preserving-section-ℕ h h')
```

### The dependent universal property of the natural numbers

```agda
module _
  {l : Level} (F : ℕ → UU l) (φ : (k : ℕ) → F k → F (succ-ℕ k))
  where

  htpy-is-retraction-ev-zero-structure-preserving-section-ℕ :
    (h : structure-preserving-section-ℕ F φ) →
    rec-structure-preserving-section-ℕ F φ (pr1 h zero-ℕ) ~ pr1 h
  htpy-is-retraction-ev-zero-structure-preserving-section-ℕ (h , E) zero-ℕ =
    refl
  htpy-is-retraction-ev-zero-structure-preserving-section-ℕ
    ( h , E) (succ-ℕ k) =
    ( ap
      ( φ k)
      ( htpy-is-retraction-ev-zero-structure-preserving-section-ℕ (h , E) k)) ∙
    ( E k)

  is-retraction-ev-zero-structure-preserving-section-ℕ :
    structure-preserving-section-point-ℕ F φ ∘
    ev-zero-structure-preserving-section-ℕ F φ ~
    id
  is-retraction-ev-zero-structure-preserving-section-ℕ h =
    eq-htpy-structure-preserving-section-ℕ F φ
      ( structure-preserving-section-point-ℕ F φ (pr1 h zero-ℕ))
      ( h)
      ( htpy-is-retraction-ev-zero-structure-preserving-section-ℕ h ,
        refl-htpy)

  is-equiv-structure-preserving-section-point-ℕ :
    is-equiv (structure-preserving-section-point-ℕ F φ)
  is-equiv-structure-preserving-section-point-ℕ =
    is-equiv-is-invertible
      ( ev-zero-structure-preserving-section-ℕ F φ)
      ( is-retraction-ev-zero-structure-preserving-section-ℕ)
      ( refl-htpy)

  is-equiv-ev-zero-structure-preserving-section-ℕ :
    is-equiv (ev-zero-structure-preserving-section-ℕ F φ)
  is-equiv-ev-zero-structure-preserving-section-ℕ =
    is-equiv-is-invertible
      ( structure-preserving-section-point-ℕ F φ)
      ( refl-htpy)
      ( is-retraction-ev-zero-structure-preserving-section-ℕ)
```

### The dependent universal property of the natural numbers with respect to a family of torsorial relations

```agda
module _
  {l1 l2 : Level} (F : ℕ → UU l1) (φ : (k : ℕ) → F k → F (succ-ℕ k))
  (R : (k : ℕ) → F (succ-ℕ k) → F (succ-ℕ k) → UU l2)
  (r : (k : ℕ) (x : F (succ-ℕ k)) → R k x x)
  (is-torsorial-R :
    (k : ℕ) (x : F (succ-ℕ k)) → is-torsorial (λ x' → R k x' x))
  where

  rel-eq-structure-preserving-section-ℕ :
    (k : ℕ) (x x' : F (succ-ℕ k)) → x ＝ x' → R k x' x
  rel-eq-structure-preserving-section-ℕ k x .x refl = r k x

  map-relational-structure-preserving-section-ℕ :
    structure-preserving-section-ℕ F φ →
    relational-structure-preserving-section-ℕ F φ R
  map-relational-structure-preserving-section-ℕ =
    tot
      ( λ h →
        map-Π
          ( λ k →
            rel-eq-structure-preserving-section-ℕ k
              ( φ k (h k))
              ( h (succ-ℕ k))))

  abstract
    is-equiv-relational-structure-preserving-section-point-ℕ :
      is-equiv (relational-structure-preserving-section-point-ℕ F φ R r)
    is-equiv-relational-structure-preserving-section-point-ℕ =
      is-equiv-comp
        ( map-relational-structure-preserving-section-ℕ)
        ( structure-preserving-section-point-ℕ F φ)
        ( is-equiv-structure-preserving-section-point-ℕ F φ)
        ( is-equiv-tot-is-fiberwise-equiv
          ( λ h →
            is-equiv-map-Π-is-fiberwise-equiv
              ( λ k →
                fundamental-theorem-id
                  ( is-torsorial-R k (φ k (h k)))
                  ( rel-eq-structure-preserving-section-ℕ k (φ k (h k)))
                  ( h (succ-ℕ k)))))
```
