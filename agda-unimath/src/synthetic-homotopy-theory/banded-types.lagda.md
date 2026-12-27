# Banded types

```agda
module synthetic-homotopy-theory.banded-types where
```

<details><summary>Imports</summary>

```agda
open import foundation-core.subuniverse-of-contractible-types
open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.contractible-maps
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.effective-maps-equivalence-relations
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.mere-equality
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.sections-families-of-sets-0-connected-types
open import foundation.set-truncations
open import foundation.sets
open import foundation.subtypes
open import foundation.transport-along-identifications
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.univalence
open import foundation.universe-levels

open import structured-types.pointed-equivalences
open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.loop-spaces
```

</details>

## Idea

Let `X` be a [pointed type](structured-types.pointed-types.md). A
{{#concept "banded type" Agda=banded-type}} is a type `Y` equipped with an
element of the [set truncation](foundation.set-truncations.md) of the type of
[equivalences](foundation-core.equivalences.md) `X ≃ Y` {{#cite BCFR23}}. The
type of banded types is pointed at `X` with the identity equivalence, and it is
[0-connected](foundation.0-connected-types.md). Its
[loop space](synthetic-homotopy-theory.loop-spaces.md) is the connected
component of the identity map in `X → X`.

We say that `X` has
{{#concept "merely central loops" Agda=has-merely-central-loops-Pointed-Type}}
if every loop `p` at the base point is merely the value of a
[homotopy](foundation-core.homotopies.md) `id ~ id`. If `X` is 0-connected,
has merely central loops, and the type of
[pointed maps](structured-types.pointed-maps.md) `X →∗ X` is a
[set](foundation-core.sets.md), then evaluation at the base point is an
equivalence from the connected component of the identity map to `X`. Hence the
type of banded types is a delooping of `X`.

## Definitions

### Banded types

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  banded-type : UU (lsuc l)
  banded-type = Σ (UU l) (λ Y → type-trunc-Set (type-Pointed-Type X ≃ Y))

  point-banded-type : banded-type
  pr1 point-banded-type = type-Pointed-Type X
  pr2 point-banded-type = unit-trunc-Set id-equiv

  banded-type-Pointed-Type : Pointed-Type (lsuc l)
  pr1 banded-type-Pointed-Type = banded-type
  pr2 banded-type-Pointed-Type = point-banded-type
```

### Pointed types with merely central loops

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  has-merely-central-loops-Pointed-Type : UU l
  has-merely-central-loops-Pointed-Type =
    (p : type-Ω X) →
    type-trunc-Prop
      ( Σ ( id {A = type-Pointed-Type X} ~ id)
          ( λ H → H (point-Pointed-Type X) ＝ p))
```

### Pointed types with a 0-connected loop space have merely central loops

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  has-merely-central-loops-is-0-connected-Ω :
    is-0-connected (type-Ω X) → has-merely-central-loops-Pointed-Type X
  has-merely-central-loops-is-0-connected-Ω H p =
    map-trunc-Prop
      ( λ r → (refl-htpy , r))
      ( mere-eq-is-0-connected H refl p)
```

### Pointed 0-connected 1-types with commutative loops have merely central loops

```agda
module _
  {l : Level} (X : Pointed-Type l)
  (H : is-0-connected (type-Pointed-Type X))
  (K : is-1-type (type-Pointed-Type X))
  (c : (p q : type-Ω X) → p ∙ q ＝ q ∙ p)
  where

  has-merely-central-loops-commutative-concat-Ω :
    has-merely-central-loops-Pointed-Type X
  has-merely-central-loops-commutative-concat-Ω p =
    unit-trunc-Prop
      ( ( section-family-of-sets-0-connected-type H
          ( point-Pointed-Type X)
          ( λ x → x ＝ x)
          ( λ x → K x x)
          ( p)
          ( λ q →
            ( tr-loop q p) ∙
            ( ap (_∙ q) (commutative-inv q p)) ∙
            ( assoc p (inv q) q) ∙
            ( ap (p ∙_) (left-inv q)) ∙
            ( right-unit))) ,
        ( compute-point-section-family-of-sets-0-connected-type H
          ( point-Pointed-Type X)
          ( λ x → x ＝ x)
          ( λ x → K x x)
          ( p)
          ( _)))
    where
    commutative-inv : (q p' : type-Ω X) → inv q ∙ p' ＝ p' ∙ inv q
    commutative-inv q p' =
      ( inv (is-retraction-inv-concat' q (inv q ∙ p'))) ∙
      ( ap
        ( _∙ inv q)
        ( ( assoc (inv q) p' q) ∙
          ( ap (inv q ∙_) (c p' q)) ∙
          ( is-retraction-inv-concat q p')))
```

### The connected component of the identity map in the type of pointed endomaps

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  pointed-endomap-mere-eq-id : UU l
  pointed-endomap-mere-eq-id =
    Σ (X →∗ X) (λ f → mere-eq (map-pointed-map f) id)

  point-pointed-endomap-mere-eq-id : pointed-endomap-mere-eq-id
  pr1 point-pointed-endomap-mere-eq-id = id-pointed-map
  pr2 point-pointed-endomap-mere-eq-id = refl-mere-eq id
```

## Properties

### The connected component of the identity map in the type of pointed endomaps is contractible

```agda
module _
  {l : Level} (X : Pointed-Type l)
  (S : is-set (X →∗ X)) (C : has-merely-central-loops-Pointed-Type X)
  where

  abstract
    eq-point-pointed-endomap-mere-eq-id :
      (f : type-Pointed-Type X → type-Pointed-Type X) → f ＝ id →
      (p : f (point-Pointed-Type X) ＝ point-Pointed-Type X) →
      (f , p) ＝ id-pointed-map {A = X}
    eq-point-pointed-endomap-mere-eq-id .id refl p =
      apply-universal-property-trunc-Prop
        ( C p)
        ( Id-Prop (X →∗ X , S) (id , p) id-pointed-map)
        ( λ (H , α) →
          eq-pointed-htpy
            ( id , p)
            ( id-pointed-map)
            ( H , inv (right-unit ∙ α)))

    is-contr-pointed-endomap-mere-eq-id :
      is-contr (pointed-endomap-mere-eq-id X)
    pr1 is-contr-pointed-endomap-mere-eq-id =
      point-pointed-endomap-mere-eq-id X
    pr2 is-contr-pointed-endomap-mere-eq-id ((f , p) , m) =
      eq-type-subtype
        ( λ g → mere-eq-Prop (map-pointed-map g) id)
        ( inv
          ( apply-universal-property-trunc-Prop
            ( m)
            ( Id-Prop (X →∗ X , S) (f , p) id-pointed-map)
            ( λ q → eq-point-pointed-endomap-mere-eq-id f q p)))
```

### Evaluation at the base point on the connected component of the identity map

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  endomap-mere-eq-id : UU l
  endomap-mere-eq-id =
    Σ (type-Pointed-Type X → type-Pointed-Type X) (λ f → mere-eq f id)

  ev-point-endomap-mere-eq-id : endomap-mere-eq-id → type-Pointed-Type X
  ev-point-endomap-mere-eq-id f = pr1 f (point-Pointed-Type X)

module _
  {l : Level} (X : Pointed-Type l)
  (H : is-0-connected (type-Pointed-Type X))
  (S : is-set (X →∗ X)) (C : has-merely-central-loops-Pointed-Type X)
  where

  abstract
    is-equiv-ev-point-endomap-mere-eq-id :
      is-equiv (ev-point-endomap-mere-eq-id X)
    is-equiv-ev-point-endomap-mere-eq-id =
      is-equiv-is-contr-map
        ( apply-dependent-universal-property-is-0-connected
          ( point-Pointed-Type X)
          ( H)
          ( λ x → is-contr-Prop (fiber (ev-point-endomap-mere-eq-id X) x))
          ( is-contr-equiv
            ( pointed-endomap-mere-eq-id X)
            ( equiv-right-swap-Σ)
            ( is-contr-pointed-endomap-mere-eq-id X S C)))
```

### The loop space of the type of banded types is the connected component of the identity map

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  compute-tr-unit-trunc-Set-id-equiv-banded-type :
    {Y : UU l} (q : type-Pointed-Type X ＝ Y) →
    tr
      ( λ Z → type-trunc-Set (type-Pointed-Type X ≃ Z))
      ( q)
      ( unit-trunc-Set id-equiv) ＝
    unit-trunc-Set (equiv-eq q)
  compute-tr-unit-trunc-Set-id-equiv-banded-type refl = refl

  equiv-mere-eq-id : UU l
  equiv-mere-eq-id =
    Σ ( type-Pointed-Type X ≃ type-Pointed-Type X)
      ( λ e → mere-eq e id-equiv)

  map-equiv-mere-eq-id-Ω-banded-type :
    type-Ω (banded-type-Pointed-Type X) → equiv-mere-eq-id
  map-equiv-mere-eq-id-Ω-banded-type =
    ( map-Σ
      ( λ e → mere-eq e id-equiv)
      ( equiv-eq)
      ( λ q r →
        map-equiv
          ( is-effective-unit-trunc-Set
            ( type-Pointed-Type X ≃ type-Pointed-Type X)
            ( equiv-eq q)
            ( id-equiv))
          ( inv (compute-tr-unit-trunc-Set-id-equiv-banded-type q) ∙ r))) ∘
    ( pair-eq-Σ)

  abstract
    is-equiv-map-equiv-mere-eq-id-Ω-banded-type :
      is-equiv map-equiv-mere-eq-id-Ω-banded-type
    is-equiv-map-equiv-mere-eq-id-Ω-banded-type =
      is-equiv-comp _ _
        ( is-equiv-pair-eq-Σ (point-banded-type X) (point-banded-type X))
        ( is-equiv-map-Σ
          ( λ e → mere-eq e id-equiv)
          ( univalence (type-Pointed-Type X) (type-Pointed-Type X))
          ( λ q →
            is-equiv-comp _ _
              ( is-equiv-concat
                ( inv (compute-tr-unit-trunc-Set-id-equiv-banded-type q))
                ( unit-trunc-Set id-equiv))
              ( is-equiv-map-equiv
                ( is-effective-unit-trunc-Set
                  ( type-Pointed-Type X ≃ type-Pointed-Type X)
                  ( equiv-eq q)
                  ( id-equiv)))))

  map-endomap-mere-eq-id-equiv-mere-eq-id :
    equiv-mere-eq-id → endomap-mere-eq-id X
  pr1 (map-endomap-mere-eq-id-equiv-mere-eq-id (e , m)) = map-equiv e
  pr2 (map-endomap-mere-eq-id-equiv-mere-eq-id (e , m)) =
    map-trunc-Prop (ap map-equiv) m

  map-inv-endomap-mere-eq-id-equiv-mere-eq-id :
    endomap-mere-eq-id X → equiv-mere-eq-id
  pr1 (pr1 (map-inv-endomap-mere-eq-id-equiv-mere-eq-id (f , m))) = f
  pr2 (pr1 (map-inv-endomap-mere-eq-id-equiv-mere-eq-id (f , m))) =
    apply-universal-property-trunc-Prop m
      ( is-equiv-Prop f)
      ( λ q → inv-tr is-equiv q is-equiv-id)
  pr2 (map-inv-endomap-mere-eq-id-equiv-mere-eq-id (f , m)) =
    map-trunc-Prop eq-equiv-eq-map-equiv m

  is-equiv-map-endomap-mere-eq-id-equiv-mere-eq-id :
    is-equiv map-endomap-mere-eq-id-equiv-mere-eq-id
  is-equiv-map-endomap-mere-eq-id-equiv-mere-eq-id =
    is-equiv-is-invertible
      ( map-inv-endomap-mere-eq-id-equiv-mere-eq-id)
      ( λ (f , m) → eq-type-subtype (λ g → mere-eq-Prop g id) refl)
      ( λ (e , m) →
        eq-type-subtype
          ( λ e' → mere-eq-Prop e' id-equiv)
          ( eq-equiv-eq-map-equiv refl))

module _
  {l : Level} (X : Pointed-Type l)
  (H : is-0-connected (type-Pointed-Type X))
  (S : is-set (X →∗ X)) (C : has-merely-central-loops-Pointed-Type X)
  where

  map-Ω-banded-type :
    type-Ω (banded-type-Pointed-Type X) → type-Pointed-Type X
  map-Ω-banded-type =
    ( ev-point-endomap-mere-eq-id X) ∘
    ( map-endomap-mere-eq-id-equiv-mere-eq-id X) ∘
    ( map-equiv-mere-eq-id-Ω-banded-type X)

  is-equiv-map-Ω-banded-type : is-equiv map-Ω-banded-type
  is-equiv-map-Ω-banded-type =
    is-equiv-comp _ _
      ( is-equiv-map-equiv-mere-eq-id-Ω-banded-type X)
      ( is-equiv-comp _ _
        ( is-equiv-map-endomap-mere-eq-id-equiv-mere-eq-id X)
        ( is-equiv-ev-point-endomap-mere-eq-id X H S C))

  pointed-equiv-Ω-banded-type : Ω (banded-type-Pointed-Type X) ≃∗ X
  pr1 (pr1 pointed-equiv-Ω-banded-type) = map-Ω-banded-type
  pr2 (pr1 pointed-equiv-Ω-banded-type) = is-equiv-map-Ω-banded-type
  pr2 pointed-equiv-Ω-banded-type = refl
```

### The type of banded types is 0-connected

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  abstract
    mere-eq-point-banded-type :
      (t : banded-type X) → mere-eq (point-banded-type X) t
    mere-eq-point-banded-type (Y , b) =
      apply-dependent-universal-property-trunc-Set'
        ( λ b' →
          set-Prop (mere-eq-Prop (point-banded-type X) (Y , b')))
        ( λ e →
          unit-trunc-Prop
            ( eq-pair-Σ
              ( eq-equiv e)
              ( ( compute-tr-unit-trunc-Set-id-equiv-banded-type X
                  ( eq-equiv e)) ∙
                ( ap unit-trunc-Set (is-section-eq-equiv e)))))
        ( b)

    is-0-connected-banded-type : is-0-connected (banded-type X)
    is-0-connected-banded-type =
      is-0-connected-mere-eq (point-banded-type X) mere-eq-point-banded-type
```

## References

{{#bibliography}}
