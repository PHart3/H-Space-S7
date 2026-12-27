# Loop spaces of function types

```agda
module synthetic-homotopy-theory.loop-spaces-function-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.constant-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.postcomposition-functions
open import foundation.precomposition-functions
open import foundation.universe-levels

open import structured-types.dependent-products-pointed-types
open import structured-types.pointed-equivalences
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
```

</details>

## Idea

Consider a type `X` and a [pointed type](structured-types.pointed-types.md) `Y`.
The type of functions `X → Y` is pointed at the constant map. Its
[loop space](synthetic-homotopy-theory.loop-spaces.md) `Ω (X → Y)` is
contravariantly functorial in `X` and covariantly functorial in pointed maps
`Y →∗ Y'`. By
[function extensionality](foundation.function-extensionality.md) it is
equivalent to `X → Ω Y`, and concatenation of loops corresponds to pointwise
concatenation.

## Definitions

### The action of maps on function types into a pointed type

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (Y : Pointed-Type l3)
  where

  pointed-map-precomp-function-Pointed-Type :
    function-Pointed-Type X Y →∗ function-Pointed-Type X' Y
  pr1 pointed-map-precomp-function-Pointed-Type =
    precomp h (type-Pointed-Type Y)
  pr2 pointed-map-precomp-function-Pointed-Type = refl

  map-Ω-precomp-function-Pointed-Type :
    type-Ω (function-Pointed-Type X Y) → type-Ω (function-Pointed-Type X' Y)
  map-Ω-precomp-function-Pointed-Type =
    map-Ω pointed-map-precomp-function-Pointed-Type
```

### The action of pointed maps on function types into a pointed type

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) {Y : Pointed-Type l2} {Y' : Pointed-Type l3}
  (φ : Y →∗ Y')
  where

  pointed-map-postcomp-function-Pointed-Type :
    function-Pointed-Type X Y →∗ function-Pointed-Type X Y'
  pr1 pointed-map-postcomp-function-Pointed-Type =
    postcomp X (map-pointed-map φ)
  pr2 pointed-map-postcomp-function-Pointed-Type =
    ap (const X) (preserves-point-pointed-map φ)

  map-Ω-postcomp-function-Pointed-Type :
    type-Ω (function-Pointed-Type X Y) → type-Ω (function-Pointed-Type X Y')
  map-Ω-postcomp-function-Pointed-Type =
    map-Ω pointed-map-postcomp-function-Pointed-Type
```

## Properties

### Loops of function types are functions into loops

```agda
module _
  {l1 l2 : Level} (X : UU l1) (Y : Pointed-Type l2)
  where

  equiv-htpy-eq-Ω-function-Pointed-Type :
    type-Ω (function-Pointed-Type X Y) ≃ (X → type-Ω Y)
  equiv-htpy-eq-Ω-function-Pointed-Type = equiv-funext
```

### Postcomposition by a pointed equivalence

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) {Y : Pointed-Type l2} {Y' : Pointed-Type l3}
  (e : Y ≃∗ Y')
  where

  pointed-equiv-postcomp-function-Pointed-Type :
    function-Pointed-Type X Y ≃∗ function-Pointed-Type X Y'
  pr1 pointed-equiv-postcomp-function-Pointed-Type =
    equiv-postcomp X (equiv-pointed-equiv e)
  pr2 pointed-equiv-postcomp-function-Pointed-Type =
    ap (const X) (preserves-point-pointed-equiv e)

  equiv-Ω-postcomp-function-Pointed-Type :
    type-Ω (function-Pointed-Type X Y) ≃ type-Ω (function-Pointed-Type X Y')
  equiv-Ω-postcomp-function-Pointed-Type =
    equiv-Ω-pointed-equiv pointed-equiv-postcomp-function-Pointed-Type
```

### The action of postcomposition on loops preserves composition

```agda
module _
  {l1 l2 l3 l4 : Level} (X : UU l1)
  {Y : Pointed-Type l2} {Y' : Pointed-Type l3} {Y'' : Pointed-Type l4}
  where

  preserves-comp-map-Ω-postcomp-function-Pointed-Type :
    (ψ : Y' →∗ Y'') (φ : Y →∗ Y') →
    map-Ω-postcomp-function-Pointed-Type X (ψ ∘∗ φ) ~
    map-Ω-postcomp-function-Pointed-Type X ψ ∘
    map-Ω-postcomp-function-Pointed-Type X φ
  preserves-comp-map-Ω-postcomp-function-Pointed-Type (ψ , refl) (φ , refl) =
    ap-comp (postcomp X ψ) (postcomp X φ)
```

### The action of postcomposition on loops is computed pointwise

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) {Y : Pointed-Type l2} {Y' : Pointed-Type l3}
  where

  compute-htpy-eq-map-Ω-postcomp-function-Pointed-Type :
    (φ : Y →∗ Y') (ω : type-Ω (function-Pointed-Type X Y)) (x : X) →
    htpy-eq (map-Ω-postcomp-function-Pointed-Type X φ ω) x ＝
    map-Ω φ (htpy-eq ω x)
  compute-htpy-eq-map-Ω-postcomp-function-Pointed-Type (f , refl) ω x =
    inv (htpy-eq (compute-htpy-eq-ap-postcomp f ω) x)
```

### The action of precomposition on loops is computed pointwise

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (Y : Pointed-Type l3)
  where

  compute-htpy-eq-ap-precomp :
    {f g : X → type-Pointed-Type Y} (p : f ＝ g) (x' : X') →
    htpy-eq (ap (precomp h (type-Pointed-Type Y)) p) x' ＝ htpy-eq p (h x')
  compute-htpy-eq-ap-precomp refl x' = refl

  compute-htpy-eq-map-Ω-precomp-function-Pointed-Type :
    (ω : type-Ω (function-Pointed-Type X Y)) (x' : X') →
    htpy-eq (map-Ω-precomp-function-Pointed-Type h Y ω) x' ＝ htpy-eq ω (h x')
  compute-htpy-eq-map-Ω-precomp-function-Pointed-Type =
    compute-htpy-eq-ap-precomp
```

### The actions of precomposition and postcomposition on loops commute

```agda
module _
  {l1 l2 l3 l4 : Level} {X : UU l1} {X' : UU l2} (h : X' → X)
  {Y : Pointed-Type l3} {Y' : Pointed-Type l4}
  where

  coherence-square-map-Ω-precomp-postcomp-function-Pointed-Type :
    (φ : Y →∗ Y') →
    map-Ω-postcomp-function-Pointed-Type X' φ ∘
    map-Ω-precomp-function-Pointed-Type h Y ~
    map-Ω-precomp-function-Pointed-Type h Y' ∘
    map-Ω-postcomp-function-Pointed-Type X φ
  coherence-square-map-Ω-precomp-postcomp-function-Pointed-Type (φ , refl) ω =
    ( inv (ap-comp (postcomp X' φ) (precomp h (type-Pointed-Type Y)) ω)) ∙
    ( ap-comp (precomp h (type-Pointed-Type Y')) (postcomp X φ) ω)
```

### Concatenation of loops of function types is commutative if concatenation of loops in the codomain is

```agda
module _
  {l1 l2 : Level} (X : UU l1) (Y : Pointed-Type l2)
  (H : (p q : type-Ω Y) → p ∙ q ＝ q ∙ p)
  where

  abstract
    commutative-concat-Ω-function-Pointed-Type :
      (p q : type-Ω (function-Pointed-Type X Y)) → p ∙ q ＝ q ∙ p
    commutative-concat-Ω-function-Pointed-Type p q =
      is-injective-is-equiv
        ( funext (λ _ → point-Pointed-Type Y) (λ _ → point-Pointed-Type Y))
        ( ( htpy-eq-concat p q) ∙
          ( eq-htpy (λ x → H (htpy-eq p x) (htpy-eq q x))) ∙
          ( inv (htpy-eq-concat q p)))
```
