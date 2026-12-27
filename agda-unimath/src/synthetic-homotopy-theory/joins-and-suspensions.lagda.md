# Joins and suspensions

```agda
module synthetic-homotopy-theory.joins-and-suspensions where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.homotopy-induction
open import foundation.identity-types
open import foundation.retractions
open import foundation.sections
open import foundation.unit-type
open import foundation.universe-levels

open import structured-types.pointed-equivalences

open import synthetic-homotopy-theory.associativity-joins-of-types
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.functoriality-joins-of-types
open import synthetic-homotopy-theory.joins-of-types
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.suspension-structures
open import synthetic-homotopy-theory.suspensions-of-types
open import synthetic-homotopy-theory.universal-property-pushouts
open import synthetic-homotopy-theory.universal-property-suspensions

open import univalent-combinatorics.standard-finite-types
```

</details>

## Idea

The [join](synthetic-homotopy-theory.joins-of-types.md) `Fin 2 * A` of the
standard two-element type with a type `A` is the
[suspension](synthetic-homotopy-theory.suspensions-of-types.md) of `A`. Indeed,
a [cocone](synthetic-homotopy-theory.cocones-under-spans.md) under the span
`Fin 2 <- Fin 2 × A -> A` with vertex `Z` consists of two points `N S : Z`, a
map `g : A → Z` and homotopies `H₀ : const N ~ g` and `H₁ : const S ~ g`. The
pair `(g , H₁)` is a contractible choice, so such a cocone is a
[suspension structure](synthetic-homotopy-theory.suspension-structures.md) on
`Z`.

By [associativity of joins](synthetic-homotopy-theory.associativity-joins-of-types.md),
it follows that

```text
  ΣA * B ≃ (Fin 2 * A) * B ≃ Fin 2 * (A * B) ≃ Σ(A * B).
```

## Definitions

### The suspension structure on the join of the two-element type with a type

```agda
module _
  {l : Level} (A : UU l)
  where

  suspension-structure-join-Fin-2 : suspension-structure A (Fin 2 * A)
  pr1 suspension-structure-join-Fin-2 = inl-join (zero-Fin 1)
  pr1 (pr2 suspension-structure-join-Fin-2) = inl-join (one-Fin 1)
  pr2 (pr2 suspension-structure-join-Fin-2) a =
    glue-join (zero-Fin 1 , a) ∙ inv (glue-join (one-Fin 1 , a))
```

## Properties

### Maps out of the two-element type are pairs of elements

```agda
module _
  {l : Level} {X : UU l}
  where

  ev-zero-one-Fin-2 : (Fin 2 → X) → X × X
  ev-zero-one-Fin-2 f = (f (zero-Fin 1) , f (one-Fin 1))

  map-inv-ev-zero-one-Fin-2 : X × X → Fin 2 → X
  map-inv-ev-zero-one-Fin-2 (x , y) (inl (inr _)) = x
  map-inv-ev-zero-one-Fin-2 (x , y) (inr _) = y

  is-retraction-map-inv-ev-zero-one-Fin-2 :
    (f : Fin 2 → X) → map-inv-ev-zero-one-Fin-2 (ev-zero-one-Fin-2 f) ~ f
  is-retraction-map-inv-ev-zero-one-Fin-2 f (inl (inr _)) = refl
  is-retraction-map-inv-ev-zero-one-Fin-2 f (inr _) = refl

  is-equiv-ev-zero-one-Fin-2 : is-equiv ev-zero-one-Fin-2
  is-equiv-ev-zero-one-Fin-2 =
    is-equiv-is-invertible
      ( map-inv-ev-zero-one-Fin-2)
      ( refl-htpy)
      ( λ f → eq-htpy (is-retraction-map-inv-ev-zero-one-Fin-2 f))
```

### Cocones under the span `Fin 2 <- Fin 2 × A -> A` are suspension structures

```agda
module _
  {l1 l2 : Level} (A : UU l1) (Z : UU l2)
  where

  type-intermediate-cocone-join-Fin-2 : UU (l1 ⊔ l2)
  type-intermediate-cocone-join-Fin-2 =
    Σ ( A → Z)
      ( λ g →
        ( Σ Z (λ z → (a : A) → z ＝ g a)) × (Σ Z (λ z → (a : A) → z ＝ g a)))

  map-intermediate-cocone-join-Fin-2 :
    cocone (pr1 {A = Fin 2} {B = λ _ → A}) pr2 Z →
    type-intermediate-cocone-join-Fin-2
  map-intermediate-cocone-join-Fin-2 (f , g , H) =
    ( g ,
      ( f (zero-Fin 1) , λ a → H (zero-Fin 1 , a)) ,
      ( f (one-Fin 1) , λ a → H (one-Fin 1 , a)))

  is-equiv-map-intermediate-cocone-join-Fin-2 :
    is-equiv map-intermediate-cocone-join-Fin-2
  is-equiv-map-intermediate-cocone-join-Fin-2 =
    is-equiv-comp
      ( tot (λ g → ev-zero-one-Fin-2))
      ( λ (f , g , H) → (g , λ i → (f i , λ a → H (i , a))))
      ( is-equiv-is-invertible
        ( λ (g , φ) → (pr1 ∘ φ , g , λ (i , a) → pr2 (φ i) a))
        ( refl-htpy)
        ( refl-htpy))
      ( is-equiv-tot-is-fiberwise-equiv (λ g → is-equiv-ev-zero-one-Fin-2))

  suspension-structure-intermediate-cocone-join-Fin-2 :
    type-intermediate-cocone-join-Fin-2 → suspension-structure A Z
  suspension-structure-intermediate-cocone-join-Fin-2
    (g , (N , H₀) , (S , H₁)) =
    ( N , S , λ a → H₀ a ∙ inv (H₁ a))

  map-inv-suspension-structure-intermediate-cocone-join-Fin-2 :
    suspension-structure A Z → type-intermediate-cocone-join-Fin-2
  map-inv-suspension-structure-intermediate-cocone-join-Fin-2 (N , S , m) =
    ( (λ _ → S) , (N , m) , (S , refl-htpy))

  is-section-map-inv-suspension-structure-intermediate-cocone-join-Fin-2 :
    is-section
      ( suspension-structure-intermediate-cocone-join-Fin-2)
      ( map-inv-suspension-structure-intermediate-cocone-join-Fin-2)
  is-section-map-inv-suspension-structure-intermediate-cocone-join-Fin-2
    (N , S , m) =
    eq-pair-eq-fiber (eq-pair-eq-fiber (eq-htpy (λ a → right-unit)))

  is-retraction-map-inv-suspension-structure-intermediate-cocone-join-Fin-2 :
    is-retraction
      ( suspension-structure-intermediate-cocone-join-Fin-2)
      ( map-inv-suspension-structure-intermediate-cocone-join-Fin-2)
  is-retraction-map-inv-suspension-structure-intermediate-cocone-join-Fin-2
    (g , (N , H₀) , (S , H₁)) =
    ind-htpy
      ( λ _ → S)
      ( λ g' H₁' →
        (H₀' : (a : A) → N ＝ g' a) →
        map-inv-suspension-structure-intermediate-cocone-join-Fin-2
          ( suspension-structure-intermediate-cocone-join-Fin-2
            ( g' , (N , H₀') , (S , H₁'))) ＝
        ( g' , (N , H₀') , (S , H₁')))
      ( λ H₀' →
        ap
          ( λ m → ((λ _ → S) , (N , m) , (S , refl-htpy)))
          ( eq-htpy (λ a → right-unit)))
      ( H₁)
      ( H₀)

  is-equiv-suspension-structure-intermediate-cocone-join-Fin-2 :
    is-equiv suspension-structure-intermediate-cocone-join-Fin-2
  is-equiv-suspension-structure-intermediate-cocone-join-Fin-2 =
    is-equiv-is-invertible
      ( map-inv-suspension-structure-intermediate-cocone-join-Fin-2)
      ( is-section-map-inv-suspension-structure-intermediate-cocone-join-Fin-2)
      ( is-retraction-map-inv-suspension-structure-intermediate-cocone-join-Fin-2)

  suspension-structure-cocone-join-Fin-2 :
    cocone (pr1 {A = Fin 2} {B = λ _ → A}) pr2 Z → suspension-structure A Z
  suspension-structure-cocone-join-Fin-2 =
    suspension-structure-intermediate-cocone-join-Fin-2 ∘
    map-intermediate-cocone-join-Fin-2

  is-equiv-suspension-structure-cocone-join-Fin-2 :
    is-equiv suspension-structure-cocone-join-Fin-2
  is-equiv-suspension-structure-cocone-join-Fin-2 =
    is-equiv-comp
      ( suspension-structure-intermediate-cocone-join-Fin-2)
      ( map-intermediate-cocone-join-Fin-2)
      ( is-equiv-map-intermediate-cocone-join-Fin-2)
      ( is-equiv-suspension-structure-intermediate-cocone-join-Fin-2)
```

### The join of the two-element type with a type is its suspension

```agda
module _
  {l1 : Level} (A : UU l1)
  where

  htpy-ev-suspension-join-Fin-2 :
    {l2 : Level} (Z : UU l2) →
    ev-suspension (suspension-structure-join-Fin-2 A) Z ~
    suspension-structure-cocone-join-Fin-2 A Z ∘
    cocone-map pr1 pr2 cocone-join
  htpy-ev-suspension-join-Fin-2 Z h =
    eq-pair-eq-fiber
      ( eq-pair-eq-fiber
        ( eq-htpy
          ( λ a →
            ( ap-concat h
              ( glue-join (zero-Fin 1 , a))
              ( inv (glue-join (one-Fin 1 , a)))) ∙
            ( ap
              ( ap h (glue-join (zero-Fin 1 , a)) ∙_)
              ( ap-inv h (glue-join (one-Fin 1 , a)))))))

  up-suspension-join-Fin-2 :
    universal-property-suspension (suspension-structure-join-Fin-2 A)
  up-suspension-join-Fin-2 Z =
    is-equiv-htpy
      ( suspension-structure-cocone-join-Fin-2 A Z ∘
        cocone-map pr1 pr2 cocone-join)
      ( htpy-ev-suspension-join-Fin-2 Z)
      ( is-equiv-comp
        ( suspension-structure-cocone-join-Fin-2 A Z)
        ( cocone-map pr1 pr2 cocone-join)
        ( up-join Z)
        ( is-equiv-suspension-structure-cocone-join-Fin-2 A Z))

  up-pushout-suspension-join-Fin-2 :
    universal-property-pushout-suspension A
      ( Fin 2 * A)
      ( suspension-structure-join-Fin-2 A)
  up-pushout-suspension-join-Fin-2 Z =
    is-equiv-right-factor
      ( suspension-structure-suspension-cocone)
      ( cocone-map
        ( terminal-map A)
        ( terminal-map A)
        ( suspension-cocone-suspension-structure
          ( suspension-structure-join-Fin-2 A)))
      ( is-equiv-suspension-structure-suspension-cocone)
      ( is-equiv-htpy
        ( ev-suspension (suspension-structure-join-Fin-2 A) Z)
        ( triangle-ev-suspension (suspension-structure-join-Fin-2 A) Z)
        ( up-suspension-join-Fin-2 Z))

  map-join-Fin-2-suspension : suspension A → Fin 2 * A
  map-join-Fin-2-suspension =
    cogap-suspension (suspension-structure-join-Fin-2 A)

  is-equiv-map-join-Fin-2-suspension : is-equiv map-join-Fin-2-suspension
  is-equiv-map-join-Fin-2-suspension =
    is-equiv-up-pushout-up-pushout
      ( terminal-map A)
      ( terminal-map A)
      ( cocone-suspension A)
      ( suspension-cocone-suspension-structure
        ( suspension-structure-join-Fin-2 A))
      ( map-join-Fin-2-suspension)
      ( htpy-compute-cogap
        ( terminal-map A)
        ( terminal-map A)
        ( suspension-cocone-suspension-structure
          ( suspension-structure-join-Fin-2 A)))
      ( up-suspension' A)
      ( up-pushout-suspension-join-Fin-2)

  equiv-join-Fin-2-suspension : suspension A ≃ Fin 2 * A
  equiv-join-Fin-2-suspension =
    ( map-join-Fin-2-suspension , is-equiv-map-join-Fin-2-suspension)

  pointed-equiv-join-Fin-2-suspension :
    ( suspension A , north-suspension) ≃∗
    ( Fin 2 * A , inl-join (zero-Fin 1))
  pr1 pointed-equiv-join-Fin-2-suspension = equiv-join-Fin-2-suspension
  pr2 pointed-equiv-join-Fin-2-suspension =
    compute-north-cogap-suspension (suspension-structure-join-Fin-2 A)
```

### The join `ΣA * B` is the suspension of the join `A * B`

```agda
module _
  {l1 l2 : Level} (A : UU l1) (B : UU l2)
  where

  pointed-equiv-suspension-join-join-suspension :
    ( suspension A * B , inl-join north-suspension) ≃∗
    ( suspension (A * B) , north-suspension)
  pointed-equiv-suspension-join-join-suspension =
    comp-pointed-equiv
      ( inv-pointed-equiv (pointed-equiv-join-Fin-2-suspension (A * B)))
      ( comp-pointed-equiv
        ( associative-join (Fin 2) A B ,
          compute-inl-inl-map-associative-join (Fin 2) A B (zero-Fin 1))
        ( equiv-join (equiv-join-Fin-2-suspension A) id-equiv ,
          ( compute-inl-map-equiv-join
            ( equiv-join-Fin-2-suspension A)
            ( id-equiv)
            ( north-suspension)) ∙
          ( ap
            ( inl-join)
            ( compute-north-cogap-suspension
              ( suspension-structure-join-Fin-2 A)))))
```
