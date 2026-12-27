# Loop spaces of function types out of products with the circle

```agda
module synthetic-homotopy-theory.loop-spaces-function-types-products-with-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.constant-maps
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.interchange-law
open import foundation.postcomposition-functions
open import foundation.precomposition-functions
open import foundation.sections
open import foundation.transposition-identifications-along-equivalences
open import foundation.type-theoretic-principle-of-choice
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import structured-types.dependent-products-pointed-types
open import structured-types.pointed-equivalences
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-dependent-pair-types-with-sections
open import synthetic-homotopy-theory.loop-spaces-function-types
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

Consider a type `X` and a [pointed type](structured-types.pointed-types.md) `Y`.
By the universal property of the
[circle](synthetic-homotopy-theory.circle.md), a map `X × 𝕊¹ → Y` is a map
`u : X → Y` together with a family of loops `(x : X) → u x ＝ u x`. This family
over `X → Y` has the section `u ↦ refl-htpy`, and its fiber at the constant map
is `X → Ω Y`. Hence the
[loop space of the function type](synthetic-homotopy-theory.loop-spaces-function-types.md)
`X × 𝕊¹ → Y`
[splits](synthetic-homotopy-theory.loop-spaces-dependent-pair-types-with-sections.md):
if concatenation of loops in `Y` is commutative, then the map

```text
  Ω (X → Y) × Ω (X → Ω Y) → Ω (X × 𝕊¹ → Y)
  (β , φ) ↦ (β ∘ pr1) ∙ ℓ φ
```

is an [equivalence](foundation-core.equivalences.md), where `ℓ` is the action
on loops of the map sending `w : X → Ω Y` to the map `X × 𝕊¹ → Y` that is
constant on `X × {base}` and has the loops `w`. Both summands are natural in
`X` and in `Y`.

## Definitions

### The family of loops over a function type

```agda
module _
  {l1 l2 : Level} (X : UU l1) (Y : Pointed-Type l2)
  where

  family-loop-function-Pointed-Type :
    (X → type-Pointed-Type Y) → UU (l1 ⊔ l2)
  family-loop-function-Pointed-Type u = (x : X) → u x ＝ u x

  total-loop-function-Pointed-Type : Pointed-Type (l1 ⊔ l2)
  pr1 total-loop-function-Pointed-Type =
    Σ (X → type-Pointed-Type Y) family-loop-function-Pointed-Type
  pr1 (pr2 total-loop-function-Pointed-Type) = const X (point-Pointed-Type Y)
  pr2 (pr2 total-loop-function-Pointed-Type) = refl-htpy

  pointed-map-section-total-loop-function-Pointed-Type :
    function-Pointed-Type X Y →∗ total-loop-function-Pointed-Type
  pr1 pointed-map-section-total-loop-function-Pointed-Type =
    map-section-family (λ u → refl-htpy)
  pr2 pointed-map-section-total-loop-function-Pointed-Type = refl

  pointed-map-inclusion-fiber-total-loop-function-Pointed-Type :
    function-Pointed-Type X (Ω Y) →∗ total-loop-function-Pointed-Type
  pr1 pointed-map-inclusion-fiber-total-loop-function-Pointed-Type =
    pair (const X (point-Pointed-Type Y))
  pr2 pointed-map-inclusion-fiber-total-loop-function-Pointed-Type = refl
```

### Functions out of a product with the circle

```agda
module _
  {l1 l2 : Level} (X : UU l1) (Y : Pointed-Type l2)
  where

  map-total-loop-function-product-𝕊¹ :
    (X × 𝕊¹ → type-Pointed-Type Y) →
    type-Pointed-Type (total-loop-function-Pointed-Type X Y)
  pr1 (map-total-loop-function-product-𝕊¹ h) x = h (x , base-𝕊¹)
  pr2 (map-total-loop-function-product-𝕊¹ h) x = ap (λ t → h (x , t)) loop-𝕊¹

  abstract
    is-equiv-map-total-loop-function-product-𝕊¹ :
      is-equiv map-total-loop-function-product-𝕊¹
    is-equiv-map-total-loop-function-product-𝕊¹ =
      is-equiv-comp
        ( map-distributive-Π-Σ)
        ( postcomp X (ev-free-loop free-loop-𝕊¹ (type-Pointed-Type Y)) ∘
          ev-pair)
        ( is-equiv-comp
          ( postcomp X (ev-free-loop free-loop-𝕊¹ (type-Pointed-Type Y)))
          ( ev-pair)
          ( is-equiv-ev-pair)
          ( is-equiv-postcomp-is-equiv
            ( ev-free-loop free-loop-𝕊¹ (type-Pointed-Type Y))
            ( universal-property-𝕊¹ (type-Pointed-Type Y))
            ( X)))
        ( is-equiv-map-distributive-Π-Σ)

  preserves-point-map-total-loop-function-product-𝕊¹ :
    map-total-loop-function-product-𝕊¹ (const (X × 𝕊¹) (point-Pointed-Type Y)) ＝
    point-Pointed-Type (total-loop-function-Pointed-Type X Y)
  preserves-point-map-total-loop-function-product-𝕊¹ =
    eq-pair-eq-fiber
      ( eq-htpy (λ x → ap-const (point-Pointed-Type Y) loop-𝕊¹))

  pointed-equiv-total-loop-function-product-𝕊¹ :
    function-Pointed-Type (X × 𝕊¹) Y ≃∗ total-loop-function-Pointed-Type X Y
  pr1 (pr1 pointed-equiv-total-loop-function-product-𝕊¹) =
    map-total-loop-function-product-𝕊¹
  pr2 (pr1 pointed-equiv-total-loop-function-product-𝕊¹) =
    is-equiv-map-total-loop-function-product-𝕊¹
  pr2 pointed-equiv-total-loop-function-product-𝕊¹ =
    preserves-point-map-total-loop-function-product-𝕊¹

  pointed-map-total-loop-function-product-𝕊¹ :
    function-Pointed-Type (X × 𝕊¹) Y →∗ total-loop-function-Pointed-Type X Y
  pointed-map-total-loop-function-product-𝕊¹ =
    pointed-map-pointed-equiv pointed-equiv-total-loop-function-product-𝕊¹

  pointed-map-inv-total-loop-function-product-𝕊¹ :
    total-loop-function-Pointed-Type X Y →∗ function-Pointed-Type (X × 𝕊¹) Y
  pointed-map-inv-total-loop-function-product-𝕊¹ =
    pointed-map-inv-pointed-equiv pointed-equiv-total-loop-function-product-𝕊¹
```

### The map from families of loops to functions out of the product with the circle

```agda
  pointed-map-loop-function-product-𝕊¹ :
    function-Pointed-Type X (Ω Y) →∗ function-Pointed-Type (X × 𝕊¹) Y
  pointed-map-loop-function-product-𝕊¹ =
    ( pointed-map-inv-total-loop-function-product-𝕊¹) ∘∗
    ( pointed-map-inclusion-fiber-total-loop-function-Pointed-Type X Y)

  map-loop-function-product-𝕊¹ :
    (X → type-Ω Y) → X × 𝕊¹ → type-Pointed-Type Y
  map-loop-function-product-𝕊¹ =
    map-pointed-map pointed-map-loop-function-product-𝕊¹

  map-Ω-loop-function-product-𝕊¹ :
    type-Ω (function-Pointed-Type X (Ω Y)) →
    type-Ω (function-Pointed-Type (X × 𝕊¹) Y)
  map-Ω-loop-function-product-𝕊¹ = map-Ω pointed-map-loop-function-product-𝕊¹
```

### The splitting map

```agda
  map-Ω-function-product-𝕊¹ :
    type-Ω (function-Pointed-Type X Y) ×
    type-Ω (function-Pointed-Type X (Ω Y)) →
    type-Ω (function-Pointed-Type (X × 𝕊¹) Y)
  map-Ω-function-product-𝕊¹ (β , φ) =
    map-Ω-precomp-function-Pointed-Type pr1 Y β ∙
    map-Ω-loop-function-product-𝕊¹ φ
```

## Properties

### The splitting map is an equivalence

```agda
module _
  {l1 l2 : Level} (X : UU l1) (Y : Pointed-Type l2)
  where

  is-section-map-Ω-pointed-map-inv-total-loop-function-product-𝕊¹ :
    (x : type-Ω (total-loop-function-Pointed-Type X Y)) →
    map-Ω
      ( pointed-map-total-loop-function-product-𝕊¹ X Y)
      ( map-Ω (pointed-map-inv-total-loop-function-product-𝕊¹ X Y) x) ＝
    x
  is-section-map-Ω-pointed-map-inv-total-loop-function-product-𝕊¹ =
    pr1
      ( pr2
        ( pointed-section-Ω-pointed-section
          ( pointed-map-total-loop-function-product-𝕊¹ X Y)
          ( pointed-map-inv-total-loop-function-product-𝕊¹ X Y ,
            is-pointed-section-pointed-map-inv-pointed-equiv
              ( pointed-equiv-total-loop-function-product-𝕊¹ X Y))))

  is-equiv-map-Ω-pointed-map-inv-total-loop-function-product-𝕊¹ :
    is-equiv (map-Ω (pointed-map-inv-total-loop-function-product-𝕊¹ X Y))
  is-equiv-map-Ω-pointed-map-inv-total-loop-function-product-𝕊¹ =
    is-equiv-is-section
      ( is-equiv-map-equiv
        ( equiv-Ω-pointed-equiv
          ( pointed-equiv-total-loop-function-product-𝕊¹ X Y)))
      ( is-section-map-Ω-pointed-map-inv-total-loop-function-product-𝕊¹)

  htpy-precomp-pr1-map-inv-total-loop-function-product-𝕊¹ :
    (u : X → type-Pointed-Type Y) →
    u ∘ pr1 ＝
    map-pointed-map
      ( pointed-map-inv-total-loop-function-product-𝕊¹ X Y)
      ( u , refl-htpy)
  htpy-precomp-pr1-map-inv-total-loop-function-product-𝕊¹ u =
    map-eq-transpose-equiv
      ( equiv-pointed-equiv (pointed-equiv-total-loop-function-product-𝕊¹ X Y))
      ( eq-pair-eq-fiber (eq-htpy (λ x → ap-const (u x) loop-𝕊¹)))

  module _
    (H : (p q : type-Ω Y) → p ∙ q ＝ q ∙ p)
    where

    compute-map-Ω-precomp-pr1-function-product-𝕊¹ :
      (β : type-Ω (function-Pointed-Type X Y)) →
      map-Ω-precomp-function-Pointed-Type pr1 Y β ＝
      map-Ω
        ( pointed-map-inv-total-loop-function-product-𝕊¹ X Y)
        ( ap
          ( map-section-family
            { B = family-loop-function-Pointed-Type X Y}
            ( λ u → refl-htpy))
          ( β))
    compute-map-Ω-precomp-pr1-function-product-𝕊¹ β =
      ( htpy-map-Ω-htpy-commutative-concat
        ( commutative-concat-Ω-function-Pointed-Type (X × 𝕊¹) Y H)
        ( pointed-map-precomp-function-Pointed-Type pr1 Y)
        ( ( pointed-map-inv-total-loop-function-product-𝕊¹ X Y) ∘∗
          ( pointed-map-section-total-loop-function-Pointed-Type X Y))
        ( htpy-precomp-pr1-map-inv-total-loop-function-product-𝕊¹)
        ( β)) ∙
      ( preserves-comp-map-Ω
        ( pointed-map-inv-total-loop-function-product-𝕊¹ X Y)
        ( pointed-map-section-total-loop-function-Pointed-Type X Y)
        ( β))

    compute-map-Ω-function-product-𝕊¹ :
      map-Ω-function-product-𝕊¹ X Y ~
      map-Ω (pointed-map-inv-total-loop-function-product-𝕊¹ X Y) ∘
      concat-section-fiber-Ω
        ( family-loop-function-Pointed-Type X Y)
        ( λ u → refl-htpy)
        ( const X (point-Pointed-Type Y))
    compute-map-Ω-function-product-𝕊¹ (β , φ) =
      ( ap-binary
        ( _∙_)
        ( compute-map-Ω-precomp-pr1-function-product-𝕊¹ β)
        ( preserves-comp-map-Ω
          ( pointed-map-inv-total-loop-function-product-𝕊¹ X Y)
          ( pointed-map-inclusion-fiber-total-loop-function-Pointed-Type X Y)
          ( φ))) ∙
      ( inv
        ( preserves-mul-map-Ω
          ( pointed-map-inv-total-loop-function-product-𝕊¹ X Y)))

    abstract
      is-equiv-map-Ω-function-product-𝕊¹ :
        is-equiv (map-Ω-function-product-𝕊¹ X Y)
      is-equiv-map-Ω-function-product-𝕊¹ =
        is-equiv-htpy
          ( map-Ω (pointed-map-inv-total-loop-function-product-𝕊¹ X Y) ∘
            concat-section-fiber-Ω
              ( family-loop-function-Pointed-Type X Y)
              ( λ u → refl-htpy)
              ( const X (point-Pointed-Type Y)))
          ( compute-map-Ω-function-product-𝕊¹)
          ( is-equiv-comp
            ( map-Ω (pointed-map-inv-total-loop-function-product-𝕊¹ X Y))
            ( concat-section-fiber-Ω
              ( family-loop-function-Pointed-Type X Y)
              ( λ u → refl-htpy)
              ( const X (point-Pointed-Type Y)))
            ( is-equiv-concat-section-fiber-Ω
              ( family-loop-function-Pointed-Type X Y)
              ( λ u → refl-htpy)
              ( const X (point-Pointed-Type Y)))
            ( is-equiv-map-Ω-pointed-map-inv-total-loop-function-product-𝕊¹))
```

### The splitting map preserves concatenation

```agda
module _
  {l1 l2 : Level} (X : UU l1) (Y : Pointed-Type l2)
  (H : (p q : type-Ω Y) → p ∙ q ＝ q ∙ p)
  where

  preserves-mul-map-Ω-function-product-𝕊¹ :
    (β β' : type-Ω (function-Pointed-Type X Y))
    (φ φ' : type-Ω (function-Pointed-Type X (Ω Y))) →
    map-Ω-function-product-𝕊¹ X Y (β ∙ β' , φ ∙ φ') ＝
    map-Ω-function-product-𝕊¹ X Y (β , φ) ∙
    map-Ω-function-product-𝕊¹ X Y (β' , φ')
  preserves-mul-map-Ω-function-product-𝕊¹ β β' φ φ' =
    ( ap-binary
      ( _∙_)
      ( preserves-mul-map-Ω
        ( pointed-map-precomp-function-Pointed-Type pr1 Y)
        { β}
        { β'})
      ( preserves-mul-map-Ω
        ( pointed-map-loop-function-product-𝕊¹ X Y)
        { φ}
        { φ'})) ∙
    ( interchange-law-commutative-and-associative
      ( _∙_)
      ( commutative-concat-Ω-function-Pointed-Type (X × 𝕊¹) Y H)
      ( assoc)
      ( map-Ω-precomp-function-Pointed-Type pr1 Y β)
      ( map-Ω-precomp-function-Pointed-Type pr1 Y β')
      ( map-Ω-loop-function-product-𝕊¹ X Y φ)
      ( map-Ω-loop-function-product-𝕊¹ X Y φ'))
```

### The splitting is natural in the domain

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (Y : Pointed-Type l3)
  where

  naturality-precomp-map-Ω-precomp-pr1-function-product-𝕊¹ :
    (β : type-Ω (function-Pointed-Type X Y)) →
    map-Ω-precomp-function-Pointed-Type (map-product h (id {A = 𝕊¹})) Y
      ( map-Ω-precomp-function-Pointed-Type pr1 Y β) ＝
    map-Ω-precomp-function-Pointed-Type pr1 Y
      ( map-Ω-precomp-function-Pointed-Type h Y β)
  naturality-precomp-map-Ω-precomp-pr1-function-product-𝕊¹ β =
    ( inv
      ( ap-comp
        ( precomp (map-product h (id {A = 𝕊¹})) (type-Pointed-Type Y))
        ( precomp pr1 (type-Pointed-Type Y))
        ( β))) ∙
    ( ap-comp
      ( precomp pr1 (type-Pointed-Type Y))
      ( precomp h (type-Pointed-Type Y))
      ( β))

  map-precomp-total-loop-function-Pointed-Type :
    type-Pointed-Type (total-loop-function-Pointed-Type X Y) →
    type-Pointed-Type (total-loop-function-Pointed-Type X' Y)
  pr1 (map-precomp-total-loop-function-Pointed-Type (u , r)) = u ∘ h
  pr2 (map-precomp-total-loop-function-Pointed-Type (u , r)) = r ∘ h

  htpy-precomp-map-loop-function-product-𝕊¹ :
    (a : X → type-Ω Y) →
    map-loop-function-product-𝕊¹ X Y a ∘ map-product h (id {A = 𝕊¹}) ＝
    map-loop-function-product-𝕊¹ X' Y (a ∘ h)
  htpy-precomp-map-loop-function-product-𝕊¹ a =
    map-eq-transpose-equiv
      ( equiv-pointed-equiv (pointed-equiv-total-loop-function-product-𝕊¹ X' Y))
      ( ap
        ( map-precomp-total-loop-function-Pointed-Type)
        ( is-section-map-inv-pointed-equiv
          ( pointed-equiv-total-loop-function-product-𝕊¹ X Y)
          ( const X (point-Pointed-Type Y) , a)))

  naturality-precomp-map-Ω-loop-function-product-𝕊¹ :
    ((p q : type-Ω Y) → p ∙ q ＝ q ∙ p) →
    (w : type-Ω (function-Pointed-Type X (Ω Y))) →
    map-Ω-precomp-function-Pointed-Type (map-product h (id {A = 𝕊¹})) Y
      ( map-Ω-loop-function-product-𝕊¹ X Y w) ＝
    map-Ω-loop-function-product-𝕊¹ X' Y
      ( map-Ω-precomp-function-Pointed-Type h (Ω Y) w)
  naturality-precomp-map-Ω-loop-function-product-𝕊¹ H w =
    ( inv
      ( preserves-comp-map-Ω
        ( pointed-map-precomp-function-Pointed-Type
          ( map-product h (id {A = 𝕊¹}))
          ( Y))
        ( pointed-map-loop-function-product-𝕊¹ X Y)
        ( w))) ∙
    ( htpy-map-Ω-htpy-commutative-concat
      ( commutative-concat-Ω-function-Pointed-Type (X' × 𝕊¹) Y H)
      ( ( pointed-map-precomp-function-Pointed-Type
          ( map-product h (id {A = 𝕊¹}))
          ( Y)) ∘∗
        ( pointed-map-loop-function-product-𝕊¹ X Y))
      ( ( pointed-map-loop-function-product-𝕊¹ X' Y) ∘∗
        ( pointed-map-precomp-function-Pointed-Type h (Ω Y)))
      ( htpy-precomp-map-loop-function-product-𝕊¹)
      ( w)) ∙
    ( preserves-comp-map-Ω
      ( pointed-map-loop-function-product-𝕊¹ X' Y)
      ( pointed-map-precomp-function-Pointed-Type h (Ω Y))
      ( w))

  naturality-precomp-map-Ω-function-product-𝕊¹ :
    ((p q : type-Ω Y) → p ∙ q ＝ q ∙ p) →
    (β : type-Ω (function-Pointed-Type X Y))
    (φ : type-Ω (function-Pointed-Type X (Ω Y))) →
    map-Ω-precomp-function-Pointed-Type (map-product h (id {A = 𝕊¹})) Y
      ( map-Ω-function-product-𝕊¹ X Y (β , φ)) ＝
    map-Ω-function-product-𝕊¹ X' Y
      ( map-Ω-precomp-function-Pointed-Type h Y β ,
        map-Ω-precomp-function-Pointed-Type h (Ω Y) φ)
  naturality-precomp-map-Ω-function-product-𝕊¹ H β φ =
    ( preserves-mul-map-Ω
      ( pointed-map-precomp-function-Pointed-Type (map-product h id) Y)
      { map-Ω-precomp-function-Pointed-Type pr1 Y β}
      { map-Ω-loop-function-product-𝕊¹ X Y φ}) ∙
    ( ap-binary
      ( _∙_)
      ( naturality-precomp-map-Ω-precomp-pr1-function-product-𝕊¹ β)
      ( naturality-precomp-map-Ω-loop-function-product-𝕊¹ H φ))
```

### The splitting is natural in the codomain

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (Y : Pointed-Type l2)
  where

  map-postcomp-total-loop-function-Pointed-Type :
    {Y' : Pointed-Type l3} (φ : Y →∗ Y') →
    type-Pointed-Type (total-loop-function-Pointed-Type X Y) →
    type-Pointed-Type (total-loop-function-Pointed-Type X Y')
  pr1 (map-postcomp-total-loop-function-Pointed-Type φ (u , r)) =
    map-pointed-map φ ∘ u
  pr2 (map-postcomp-total-loop-function-Pointed-Type φ (u , r)) x =
    ap (map-pointed-map φ) (r x)

  compute-point-map-postcomp-total-loop-function-Pointed-Type :
    {Y' : Pointed-Type l3} (φ : Y →∗ Y') (a : X → type-Ω Y) →
    map-postcomp-total-loop-function-Pointed-Type φ
      ( const X (point-Pointed-Type Y) , a) ＝
    ( const X (point-Pointed-Type Y') , map-Ω φ ∘ a)
  compute-point-map-postcomp-total-loop-function-Pointed-Type (φ , refl) a =
    refl

module _
  {l1 l2 l3 : Level} (X : UU l1) {Y : Pointed-Type l2} {Y' : Pointed-Type l3}
  (φ : Y →∗ Y')
  where

  htpy-postcomp-map-loop-function-product-𝕊¹ :
    (a : X → type-Ω Y) →
    map-pointed-map φ ∘ map-loop-function-product-𝕊¹ X Y a ＝
    map-loop-function-product-𝕊¹ X Y' (map-Ω φ ∘ a)
  htpy-postcomp-map-loop-function-product-𝕊¹ a =
    map-eq-transpose-equiv
      ( equiv-pointed-equiv (pointed-equiv-total-loop-function-product-𝕊¹ X Y'))
      ( ( eq-pair-eq-fiber
          ( eq-htpy
            ( λ x →
              ap-comp
                ( map-pointed-map φ)
                ( λ t → map-loop-function-product-𝕊¹ X Y a (x , t))
                ( loop-𝕊¹)))) ∙
        ( ap
          ( map-postcomp-total-loop-function-Pointed-Type X Y φ)
          ( is-section-map-inv-pointed-equiv
            ( pointed-equiv-total-loop-function-product-𝕊¹ X Y)
            ( const X (point-Pointed-Type Y) , a))) ∙
        ( compute-point-map-postcomp-total-loop-function-Pointed-Type X Y φ a))

  naturality-postcomp-map-Ω-loop-function-product-𝕊¹ :
    ((p q : type-Ω Y') → p ∙ q ＝ q ∙ p) →
    (w : type-Ω (function-Pointed-Type X (Ω Y))) →
    map-Ω-postcomp-function-Pointed-Type (X × 𝕊¹) φ
      ( map-Ω-loop-function-product-𝕊¹ X Y w) ＝
    map-Ω-loop-function-product-𝕊¹ X Y'
      ( map-Ω-postcomp-function-Pointed-Type X (pointed-map-Ω φ) w)
  naturality-postcomp-map-Ω-loop-function-product-𝕊¹ H w =
    ( inv
      ( preserves-comp-map-Ω
        ( pointed-map-postcomp-function-Pointed-Type (X × 𝕊¹) φ)
        ( pointed-map-loop-function-product-𝕊¹ X Y)
        ( w))) ∙
    ( htpy-map-Ω-htpy-commutative-concat
      ( commutative-concat-Ω-function-Pointed-Type (X × 𝕊¹) Y' H)
      ( ( pointed-map-postcomp-function-Pointed-Type (X × 𝕊¹) φ) ∘∗
        ( pointed-map-loop-function-product-𝕊¹ X Y))
      ( ( pointed-map-loop-function-product-𝕊¹ X Y') ∘∗
        ( pointed-map-postcomp-function-Pointed-Type X (pointed-map-Ω φ)))
      ( htpy-postcomp-map-loop-function-product-𝕊¹)
      ( w)) ∙
    ( preserves-comp-map-Ω
      ( pointed-map-loop-function-product-𝕊¹ X Y')
      ( pointed-map-postcomp-function-Pointed-Type X (pointed-map-Ω φ))
      ( w))

  naturality-postcomp-map-Ω-function-product-𝕊¹ :
    ((p q : type-Ω Y') → p ∙ q ＝ q ∙ p) →
    (β : type-Ω (function-Pointed-Type X Y))
    (w : type-Ω (function-Pointed-Type X (Ω Y))) →
    map-Ω-postcomp-function-Pointed-Type (X × 𝕊¹) φ
      ( map-Ω-function-product-𝕊¹ X Y (β , w)) ＝
    map-Ω-function-product-𝕊¹ X Y'
      ( map-Ω-postcomp-function-Pointed-Type X φ β ,
        map-Ω-postcomp-function-Pointed-Type X (pointed-map-Ω φ) w)
  naturality-postcomp-map-Ω-function-product-𝕊¹ H β w =
    ( preserves-mul-map-Ω
      ( pointed-map-postcomp-function-Pointed-Type (X × 𝕊¹) φ)
      { map-Ω-precomp-function-Pointed-Type pr1 Y β}
      { map-Ω-loop-function-product-𝕊¹ X Y w}) ∙
    ( ap-binary
      ( _∙_)
      ( coherence-square-map-Ω-precomp-postcomp-function-Pointed-Type pr1 φ β)
      ( naturality-postcomp-map-Ω-loop-function-product-𝕊¹ H w))
```
