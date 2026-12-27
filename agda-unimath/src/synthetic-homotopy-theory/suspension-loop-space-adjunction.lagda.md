# The suspension-loop space adjunction

```agda
module synthetic-homotopy-theory.suspension-loop-space-adjunction where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.retractions
open import foundation.sections
open import foundation.universe-levels

open import structured-types.constant-pointed-maps
open import structured-types.pointed-cartesian-product-types
open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cavallos-trick
open import synthetic-homotopy-theory.conjugation-and-negation-suspensions
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.functoriality-suspensions
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-unital-pointed-multiplications
open import synthetic-homotopy-theory.suspension-structures
open import synthetic-homotopy-theory.suspensions-of-pointed-types
open import synthetic-homotopy-theory.suspensions-of-types
open import synthetic-homotopy-theory.universal-property-suspensions
open import synthetic-homotopy-theory.universal-property-suspensions-of-pointed-types
```

</details>

## Idea

The transposition map of the
[suspension-loop space adjunction](synthetic-homotopy-theory.universal-property-suspensions-of-pointed-types.md)
sends a [pointed map](structured-types.pointed-maps.md) `f : ΣX →∗ Y` to the
pointed map

```text
  x ↦ Ω f (meridian x ∙ (meridian x₀)⁻¹) : X →∗ Ω Y.
```

We show that this map is an [equivalence](foundation-core.equivalences.md), that
it is natural in both `X` and `Y`, that it sends pointwise products with
respect to a unital pointed multiplication on `Y` to pointwise concatenations,
and that it sends precomposition by the reflection of the suspension to
pointwise inversion.

Since [loop spaces](synthetic-homotopy-theory.loop-spaces.md) are
[H-spaces](structured-types.h-spaces.md), pointed maps into a loop space are
equal as soon as their underlying maps are homotopic. This is
[Cavallo's trick](synthetic-homotopy-theory.cavallos-trick.md).

## Properties

### Pointed maps into loop spaces with homotopic underlying maps are equal

```agda
module _
  {l1 l2 : Level} {X : Pointed-Type l1} {Y : Pointed-Type l2}
  where

  eq-htpy-pointed-map-Ω :
    (u v : X →∗ Ω Y) → map-pointed-map u ~ map-pointed-map v → u ＝ v
  eq-htpy-pointed-map-Ω u v H =
    eq-pointed-htpy u v (cavallos-trick-H-Space' X (Ω-H-Space Y) u v H)
```

### The transposition map is an equivalence

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  where

  type-intermediate-transpose-suspension-loop-adjunction : UU (l1 ⊔ l2)
  type-intermediate-transpose-suspension-loop-adjunction =
    Σ ( type-Pointed-Type Y)
      ( λ s → type-Pointed-Type X → point-Pointed-Type Y ＝ s)

  map-intermediate-suspension-structure-transpose-suspension-loop-adjunction :
    Σ ( suspension-structure (type-Pointed-Type X) (type-Pointed-Type Y))
      ( λ c → pr1 c ＝ point-Pointed-Type Y) →
    type-intermediate-transpose-suspension-loop-adjunction
  map-intermediate-suspension-structure-transpose-suspension-loop-adjunction
    ((n , s , m) , p) =
    ( s , λ x → inv p ∙ m x)

  map-inv-intermediate-suspension-structure-transpose-suspension-loop-adjunction :
    type-intermediate-transpose-suspension-loop-adjunction →
    Σ ( suspension-structure (type-Pointed-Type X) (type-Pointed-Type Y))
      ( λ c → pr1 c ＝ point-Pointed-Type Y)
  map-inv-intermediate-suspension-structure-transpose-suspension-loop-adjunction
    (s , m) =
    ( (point-Pointed-Type Y , s , m) , refl)

  is-retraction-map-inv-intermediate-suspension-structure-transpose-suspension-loop-adjunction :
    is-retraction
      ( map-intermediate-suspension-structure-transpose-suspension-loop-adjunction)
      ( map-inv-intermediate-suspension-structure-transpose-suspension-loop-adjunction)
  is-retraction-map-inv-intermediate-suspension-structure-transpose-suspension-loop-adjunction
    ((._ , s , m) , refl) =
    refl

  map-intermediate-transpose-suspension-loop-adjunction :
    (suspension-Pointed-Type X →∗ Y) →
    type-intermediate-transpose-suspension-loop-adjunction
  map-intermediate-transpose-suspension-loop-adjunction =
    ( map-intermediate-suspension-structure-transpose-suspension-loop-adjunction) ∘
    ( map-Σ
      ( λ c → pr1 c ＝ point-Pointed-Type Y)
      ( ev-suspension
        ( suspension-structure-suspension (type-Pointed-Type X))
        ( type-Pointed-Type Y))
      ( λ f → id))

  is-equiv-map-intermediate-transpose-suspension-loop-adjunction :
    is-equiv map-intermediate-transpose-suspension-loop-adjunction
  is-equiv-map-intermediate-transpose-suspension-loop-adjunction =
    is-equiv-comp
      ( map-intermediate-suspension-structure-transpose-suspension-loop-adjunction)
      ( map-Σ
        ( λ c → pr1 c ＝ point-Pointed-Type Y)
        ( ev-suspension
          ( suspension-structure-suspension (type-Pointed-Type X))
          ( type-Pointed-Type Y))
        ( λ f → id))
      ( is-equiv-map-Σ _
        ( up-suspension (type-Pointed-Type Y))
        ( λ f → is-equiv-id))
      ( is-equiv-is-invertible
        ( map-inv-intermediate-suspension-structure-transpose-suspension-loop-adjunction)
        ( refl-htpy)
        ( is-retraction-map-inv-intermediate-suspension-structure-transpose-suspension-loop-adjunction))

  pointed-map-intermediate-transpose-suspension-loop-adjunction :
    type-intermediate-transpose-suspension-loop-adjunction → X →∗ Ω Y
  pointed-map-intermediate-transpose-suspension-loop-adjunction (s , m) =
    ( ( λ x → m x ∙ inv (m (point-Pointed-Type X))) ,
      ( right-inv (m (point-Pointed-Type X))))

  map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction :
    X →∗ Ω Y → type-intermediate-transpose-suspension-loop-adjunction
  map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction u =
    ( point-Pointed-Type Y , map-pointed-map u)

  is-section-map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction :
    is-section
      ( pointed-map-intermediate-transpose-suspension-loop-adjunction)
      ( map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction)
  is-section-map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction
    u =
    eq-htpy-pointed-map-Ω
      ( pointed-map-intermediate-transpose-suspension-loop-adjunction
        ( map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction
          ( u)))
      ( u)
      ( λ x →
        ( ap
          ( map-pointed-map u x ∙_)
          ( ap inv (preserves-point-pointed-map u))) ∙
        ( right-unit))

  eq-map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction :
    {s : type-Pointed-Type Y} (p : point-Pointed-Type Y ＝ s)
    (m : type-Pointed-Type X → point-Pointed-Type Y ＝ s) →
    Id
      { A = type-intermediate-transpose-suspension-loop-adjunction}
      ( point-Pointed-Type Y , λ x → m x ∙ inv p)
      ( s , m)
  eq-map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction
    refl m =
    eq-pair-eq-fiber (eq-htpy (λ x → right-unit))

  is-equiv-pointed-map-intermediate-transpose-suspension-loop-adjunction :
    is-equiv pointed-map-intermediate-transpose-suspension-loop-adjunction
  is-equiv-pointed-map-intermediate-transpose-suspension-loop-adjunction =
    is-equiv-is-invertible
      ( map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction)
      ( is-section-map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction)
      ( λ (s , m) →
        eq-map-inv-pointed-map-intermediate-transpose-suspension-loop-adjunction
          ( m (point-Pointed-Type X))
          ( m))

module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (f : A → B)
  where

  compute-map-Ω-concat-inv :
    {a c : A} {b : B} (f₀ : f a ＝ b) (p p₀ : a ＝ c) →
    map-Ω {A = (A , a)} {B = (B , b)} (f , f₀) (p ∙ inv p₀) ＝
    (inv f₀ ∙ ap f p) ∙ inv (inv f₀ ∙ ap f p₀)
  compute-map-Ω-concat-inv refl p refl = ap-concat f p refl

module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  where

  htpy-transpose-suspension-loop-adjunction :
    transpose-suspension-loop-adjunction X Y ~
    pointed-map-intermediate-transpose-suspension-loop-adjunction X Y ∘
    map-intermediate-transpose-suspension-loop-adjunction X Y
  htpy-transpose-suspension-loop-adjunction f =
    eq-htpy-pointed-map-Ω
      ( transpose-suspension-loop-adjunction X Y f)
      ( pointed-map-intermediate-transpose-suspension-loop-adjunction X Y
        ( map-intermediate-transpose-suspension-loop-adjunction X Y f))
      ( λ x →
        compute-map-Ω-concat-inv
          ( map-pointed-map f)
          ( preserves-point-pointed-map f)
          ( meridian-suspension x)
          ( meridian-suspension (point-Pointed-Type X)))

  is-equiv-transpose-suspension-loop-adjunction :
    is-equiv (transpose-suspension-loop-adjunction X Y)
  is-equiv-transpose-suspension-loop-adjunction =
    is-equiv-htpy
      ( pointed-map-intermediate-transpose-suspension-loop-adjunction X Y ∘
        map-intermediate-transpose-suspension-loop-adjunction X Y)
      ( htpy-transpose-suspension-loop-adjunction)
      ( is-equiv-comp
        ( pointed-map-intermediate-transpose-suspension-loop-adjunction X Y)
        ( map-intermediate-transpose-suspension-loop-adjunction X Y)
        ( is-equiv-map-intermediate-transpose-suspension-loop-adjunction X Y)
        ( is-equiv-pointed-map-intermediate-transpose-suspension-loop-adjunction
          ( X)
          ( Y)))
```

### The transposition map is natural in the codomain

```agda
module _
  {l1 l2 l3 : Level}
  (X : Pointed-Type l1) {Y : Pointed-Type l2} {Y' : Pointed-Type l3}
  (h : Y →∗ Y') (f : suspension-Pointed-Type X →∗ Y)
  where

  naturality-codomain-transpose-suspension-loop-adjunction :
    transpose-suspension-loop-adjunction X Y' (h ∘∗ f) ＝
    pointed-map-Ω h ∘∗ transpose-suspension-loop-adjunction X Y f
  naturality-codomain-transpose-suspension-loop-adjunction =
    eq-htpy-pointed-map-Ω
      ( transpose-suspension-loop-adjunction X Y' (h ∘∗ f))
      ( pointed-map-Ω h ∘∗ transpose-suspension-loop-adjunction X Y f)
      ( λ x →
        preserves-comp-map-Ω h f (map-unit-suspension-loop-adjunction X x))
```

### The transposition map is natural in the domain

```agda
module _
  {l1 l2 : Level} {X : Pointed-Type l1} {X' : Pointed-Type l2}
  (g : X' →∗ X)
  where

  pointed-map-suspension :
    suspension-Pointed-Type X' →∗ suspension-Pointed-Type X
  pr1 pointed-map-suspension = map-suspension (map-pointed-map g)
  pr2 pointed-map-suspension = compute-north-map-suspension (map-pointed-map g)

module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (k : A → B)
  where

  compute-map-Ω-concat-inv-coherence-square :
    {a c : A} {n s : B} (cn : k a ＝ n) (cs : k c ＝ s)
    (p p₀ : a ＝ c) (q q₀ : n ＝ s) →
    ap k p ∙ cs ＝ cn ∙ q → ap k p₀ ∙ cs ＝ cn ∙ q₀ →
    map-Ω {A = (A , a)} {B = (B , n)} (k , cn) (p ∙ inv p₀) ＝ q ∙ inv q₀
  compute-map-Ω-concat-inv-coherence-square refl refl p refl ._ ._ refl refl =
    ap-concat k p refl ∙ inv right-unit

module _
  {l1 l2 : Level} {X : Pointed-Type l1} {X' : Pointed-Type l2}
  (g : X' →∗ X)
  where

  naturality-unit-suspension-loop-adjunction :
    (x' : type-Pointed-Type X') →
    map-Ω
      ( pointed-map-suspension g)
      ( map-unit-suspension-loop-adjunction X' x') ＝
    map-unit-suspension-loop-adjunction X (map-pointed-map g x')
  naturality-unit-suspension-loop-adjunction x' =
    ( compute-map-Ω-concat-inv-coherence-square
      ( map-suspension (map-pointed-map g))
      ( compute-north-map-suspension (map-pointed-map g))
      ( compute-south-map-suspension (map-pointed-map g))
      ( meridian-suspension x')
      ( meridian-suspension (point-Pointed-Type X'))
      ( meridian-suspension (map-pointed-map g x'))
      ( meridian-suspension (map-pointed-map g (point-Pointed-Type X')))
      ( compute-meridian-map-suspension (map-pointed-map g) x')
      ( compute-meridian-map-suspension
        ( map-pointed-map g)
        ( point-Pointed-Type X'))) ∙
    ( ap
      ( λ t →
        meridian-suspension (map-pointed-map g x') ∙
        inv (meridian-suspension t))
      ( preserves-point-pointed-map g))

module _
  {l1 l2 l3 : Level}
  {X : Pointed-Type l1} {X' : Pointed-Type l2} (Y : Pointed-Type l3)
  (g : X' →∗ X) (f : suspension-Pointed-Type X →∗ Y)
  where

  naturality-domain-transpose-suspension-loop-adjunction :
    transpose-suspension-loop-adjunction X' Y (f ∘∗ pointed-map-suspension g) ＝
    transpose-suspension-loop-adjunction X Y f ∘∗ g
  naturality-domain-transpose-suspension-loop-adjunction =
    eq-htpy-pointed-map-Ω
      ( transpose-suspension-loop-adjunction X' Y
        ( f ∘∗ pointed-map-suspension g))
      ( transpose-suspension-loop-adjunction X Y f ∘∗ g)
      ( λ x' →
        ( preserves-comp-map-Ω f
          ( pointed-map-suspension g)
          ( map-unit-suspension-loop-adjunction X' x')) ∙
        ( ap (map-Ω f) (naturality-unit-suspension-loop-adjunction g x')))
```

### The transposition map sends pointwise products to pointwise concatenations

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (μ : (Y ×∗ Y) →∗ Y) (U : unit-laws-pointed-mul-Pointed-Type Y μ)
  (f g : suspension-Pointed-Type X →∗ Y)
  where

  htpy-mul-transpose-suspension-loop-adjunction :
    (x : type-Pointed-Type X) →
    map-pointed-map
      ( transpose-suspension-loop-adjunction X Y
        ( μ ∘∗ gap-product-Pointed-Type f g))
      ( x) ＝
    map-pointed-map (transpose-suspension-loop-adjunction X Y f) x ∙
    map-pointed-map (transpose-suspension-loop-adjunction X Y g) x
  htpy-mul-transpose-suspension-loop-adjunction x =
    ( preserves-comp-map-Ω μ
      ( gap-product-Pointed-Type f g)
      ( map-unit-suspension-loop-adjunction X x)) ∙
    ( ap
      ( map-Ω μ)
      ( compute-map-Ω-gap-product-Pointed-Type f g
        ( map-unit-suspension-loop-adjunction X x))) ∙
    ( compute-mul-Ω-unital-pointed-mul μ U
      ( map-Ω f (map-unit-suspension-loop-adjunction X x))
      ( map-Ω g (map-unit-suspension-loop-adjunction X x)))

  compute-mul-transpose-suspension-loop-adjunction :
    transpose-suspension-loop-adjunction X Y
      ( μ ∘∗ gap-product-Pointed-Type f g) ＝
    pointed-map-mul-Ω Y ∘∗
    gap-product-Pointed-Type
      ( transpose-suspension-loop-adjunction X Y f)
      ( transpose-suspension-loop-adjunction X Y g)
  compute-mul-transpose-suspension-loop-adjunction =
    eq-htpy-pointed-map-Ω
      ( transpose-suspension-loop-adjunction X Y
        ( μ ∘∗ gap-product-Pointed-Type f g))
      ( pointed-map-mul-Ω Y ∘∗
        gap-product-Pointed-Type
          ( transpose-suspension-loop-adjunction X Y f)
          ( transpose-suspension-loop-adjunction X Y g))
      ( htpy-mul-transpose-suspension-loop-adjunction)
```

### The transposition map sends precomposition by the reflection to pointwise inversion

The reflection of a suspension exchanges the poles and reverses each meridian.
It is a pointed map when we identify the south pole with the north pole along
the inverse of the meridian at the base point.

```agda
module _
  {l : Level} (X : Pointed-Type l)
  where

  reflection-suspension :
    suspension (type-Pointed-Type X) → suspension (type-Pointed-Type X)
  reflection-suspension = negation-suspension id

  pointed-map-reflection-suspension :
    suspension-Pointed-Type X →∗ suspension-Pointed-Type X
  pr1 pointed-map-reflection-suspension = reflection-suspension
  pr2 pointed-map-reflection-suspension =
    compute-north-negation-suspension id ∙
    inv (meridian-suspension (point-Pointed-Type X))

module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (k : A → B)
  where

  compute-map-Ω-concat-inv-coherence-square-inv :
    {a c : A} {n s : B} (cn : k a ＝ s) (cs : k c ＝ n)
    (p p₀ : a ＝ c) (u u₀ : s ＝ n) →
    ap k p ∙ cs ＝ cn ∙ u → ap k p₀ ∙ cs ＝ cn ∙ u₀ →
    map-Ω {A = (A , a)} {B = (B , n)} (k , cn ∙ u₀) (p ∙ inv p₀) ＝
    inv u₀ ∙ u
  compute-map-Ω-concat-inv-coherence-square-inv
    refl refl p refl ._ ._ refl refl =
    ap-concat k p refl

module _
  {l : Level} (X : Pointed-Type l)
  where

  compute-map-Ω-reflection-suspension-unit-suspension-loop-adjunction :
    (x : type-Pointed-Type X) →
    map-Ω
      ( pointed-map-reflection-suspension X)
      ( map-unit-suspension-loop-adjunction X x) ＝
    inv (map-unit-suspension-loop-adjunction X x)
  compute-map-Ω-reflection-suspension-unit-suspension-loop-adjunction x =
    ( compute-map-Ω-concat-inv-coherence-square-inv
      ( reflection-suspension X)
      ( compute-north-negation-suspension id)
      ( compute-south-negation-suspension id)
      ( meridian-suspension x)
      ( meridian-suspension (point-Pointed-Type X))
      ( inv (meridian-suspension x))
      ( inv (meridian-suspension (point-Pointed-Type X)))
      ( compute-meridian-negation-suspension id x)
      ( compute-meridian-negation-suspension id (point-Pointed-Type X))) ∙
    ( inv
      ( distributive-inv-concat
        ( meridian-suspension x)
        ( inv (meridian-suspension (point-Pointed-Type X)))))

module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (f : suspension-Pointed-Type X →∗ Y)
  where

  htpy-reflection-transpose-suspension-loop-adjunction :
    (x : type-Pointed-Type X) →
    map-pointed-map
      ( transpose-suspension-loop-adjunction X Y
        ( f ∘∗ pointed-map-reflection-suspension X))
      ( x) ＝
    inv (map-pointed-map (transpose-suspension-loop-adjunction X Y f) x)
  htpy-reflection-transpose-suspension-loop-adjunction x =
    ( preserves-comp-map-Ω f
      ( pointed-map-reflection-suspension X)
      ( map-unit-suspension-loop-adjunction X x)) ∙
    ( ap
      ( map-Ω f)
      ( compute-map-Ω-reflection-suspension-unit-suspension-loop-adjunction
        ( X)
        ( x))) ∙
    ( preserves-inv-map-Ω f (map-unit-suspension-loop-adjunction X x))
```

### The transposition map sends the constant pointed map to the constant pointed map

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  where

  htpy-constant-transpose-suspension-loop-adjunction :
    (x : type-Pointed-Type X) →
    map-pointed-map
      ( transpose-suspension-loop-adjunction X Y
        ( constant-pointed-map (suspension-Pointed-Type X) Y))
      ( x) ＝
    refl
  htpy-constant-transpose-suspension-loop-adjunction x =
    ap-const (point-Pointed-Type Y) (map-unit-suspension-loop-adjunction X x)

  compute-constant-transpose-suspension-loop-adjunction :
    transpose-suspension-loop-adjunction X Y
      ( constant-pointed-map (suspension-Pointed-Type X) Y) ＝
    constant-pointed-map X (Ω Y)
  compute-constant-transpose-suspension-loop-adjunction =
    eq-htpy-pointed-map-Ω
      ( transpose-suspension-loop-adjunction X Y
        ( constant-pointed-map (suspension-Pointed-Type X) Y))
      ( constant-pointed-map X (Ω Y))
      ( htpy-constant-transpose-suspension-loop-adjunction)
```

### The pointwise product of a pointed map out of a suspension with its precomposition by the reflection is constant

Consider a unital pointed multiplication `μ` on `Y` and a pointed map
`f : ΣX →∗ Y`. Then the pointed map `x ↦ μ (f x) (f (r x))` is the constant
pointed map, where `r` is the reflection of `ΣX`. Indeed, its transpose is the
map `x ↦ p ∙ inv p`, where `p` is the value of the transpose of `f` at `x`.

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (μ : (Y ×∗ Y) →∗ Y) (U : unit-laws-pointed-mul-Pointed-Type Y μ)
  (f : suspension-Pointed-Type X →∗ Y)
  where

  htpy-mul-reflection-transpose-suspension-loop-adjunction :
    (x : type-Pointed-Type X) →
    map-pointed-map
      ( transpose-suspension-loop-adjunction X Y
        ( μ ∘∗
          gap-product-Pointed-Type f
            ( f ∘∗ pointed-map-reflection-suspension X)))
      ( x) ＝
    refl
  htpy-mul-reflection-transpose-suspension-loop-adjunction x =
    ( htpy-mul-transpose-suspension-loop-adjunction X Y μ U f
      ( f ∘∗ pointed-map-reflection-suspension X)
      ( x)) ∙
    ( ap
      ( map-pointed-map (transpose-suspension-loop-adjunction X Y f) x ∙_)
      ( htpy-reflection-transpose-suspension-loop-adjunction X Y f x)) ∙
    ( right-inv
      ( map-pointed-map (transpose-suspension-loop-adjunction X Y f) x))

  abstract
    eq-constant-mul-reflection-suspension :
      μ ∘∗
      gap-product-Pointed-Type f (f ∘∗ pointed-map-reflection-suspension X) ＝
      constant-pointed-map (suspension-Pointed-Type X) Y
    eq-constant-mul-reflection-suspension =
      is-injective-is-equiv
        ( is-equiv-transpose-suspension-loop-adjunction X Y)
        ( eq-htpy-pointed-map-Ω
          ( transpose-suspension-loop-adjunction X Y
            ( μ ∘∗
              gap-product-Pointed-Type f
                ( f ∘∗ pointed-map-reflection-suspension X)))
          ( transpose-suspension-loop-adjunction X Y
            ( constant-pointed-map (suspension-Pointed-Type X) Y))
          ( λ x →
            ( htpy-mul-reflection-transpose-suspension-loop-adjunction x) ∙
            ( inv (htpy-constant-transpose-suspension-loop-adjunction X Y x))))
```

### The pointwise product of a pointed map out of a double suspension with its precomposition by the suspension of the reflection is constant

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (μ : (Y ×∗ Y) →∗ Y) (U : unit-laws-pointed-mul-Pointed-Type Y μ)
  (f : suspension-Pointed-Type (suspension-Pointed-Type X) →∗ Y)
  where

  abstract
    eq-constant-mul-suspension-reflection-suspension :
      μ ∘∗
      gap-product-Pointed-Type f
        ( f ∘∗ pointed-map-suspension (pointed-map-reflection-suspension X)) ＝
      constant-pointed-map
        ( suspension-Pointed-Type (suspension-Pointed-Type X))
        ( Y)
    eq-constant-mul-suspension-reflection-suspension =
      is-injective-is-equiv
        ( is-equiv-transpose-suspension-loop-adjunction
          ( suspension-Pointed-Type X)
          ( Y))
        ( ( compute-mul-transpose-suspension-loop-adjunction
            ( suspension-Pointed-Type X)
            ( Y)
            ( μ)
            ( U)
            ( f)
            ( f ∘∗
              pointed-map-suspension (pointed-map-reflection-suspension X))) ∙
          ( ap
            ( λ g →
              pointed-map-mul-Ω Y ∘∗
              gap-product-Pointed-Type
                ( transpose-suspension-loop-adjunction
                  ( suspension-Pointed-Type X)
                  ( Y)
                  ( f))
                ( g))
            ( naturality-domain-transpose-suspension-loop-adjunction Y
              ( pointed-map-reflection-suspension X)
              ( f))) ∙
          ( eq-constant-mul-reflection-suspension X
            ( Ω Y)
            ( pointed-map-mul-Ω Y)
            ( unit-laws-pointed-map-mul-Ω Y)
            ( transpose-suspension-loop-adjunction
              ( suspension-Pointed-Type X)
              ( Y)
              ( f))) ∙
          ( inv
            ( compute-constant-transpose-suspension-loop-adjunction
              ( suspension-Pointed-Type X)
              ( Y))))
```

### The double transposition

Transposing twice gives an equivalence `(Σ²X →∗ Y) ≃ (X →∗ Ω²Y)`, which is
natural in `X` and `Y`.

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  where

  double-transpose-suspension-loop-adjunction :
    (suspension-Pointed-Type (suspension-Pointed-Type X) →∗ Y) →
    (X →∗ Ω (Ω Y))
  double-transpose-suspension-loop-adjunction =
    transpose-suspension-loop-adjunction X (Ω Y) ∘
    transpose-suspension-loop-adjunction (suspension-Pointed-Type X) Y

  is-equiv-double-transpose-suspension-loop-adjunction :
    is-equiv double-transpose-suspension-loop-adjunction
  is-equiv-double-transpose-suspension-loop-adjunction =
    is-equiv-comp
      ( transpose-suspension-loop-adjunction X (Ω Y))
      ( transpose-suspension-loop-adjunction (suspension-Pointed-Type X) Y)
      ( is-equiv-transpose-suspension-loop-adjunction
        ( suspension-Pointed-Type X)
        ( Y))
      ( is-equiv-transpose-suspension-loop-adjunction X (Ω Y))

module _
  {l1 l2 l3 : Level}
  (X : Pointed-Type l1) {Y : Pointed-Type l2} {Y' : Pointed-Type l3}
  (h : Y →∗ Y')
  (f : suspension-Pointed-Type (suspension-Pointed-Type X) →∗ Y)
  where

  naturality-codomain-double-transpose-suspension-loop-adjunction :
    double-transpose-suspension-loop-adjunction X Y' (h ∘∗ f) ＝
    pointed-map-Ω (pointed-map-Ω h) ∘∗
    double-transpose-suspension-loop-adjunction X Y f
  naturality-codomain-double-transpose-suspension-loop-adjunction =
    ( ap
      ( transpose-suspension-loop-adjunction X (Ω Y'))
      ( naturality-codomain-transpose-suspension-loop-adjunction
        ( suspension-Pointed-Type X)
        ( h)
        ( f))) ∙
    ( naturality-codomain-transpose-suspension-loop-adjunction X
      ( pointed-map-Ω h)
      ( transpose-suspension-loop-adjunction (suspension-Pointed-Type X) Y f))

module _
  {l1 l2 l3 : Level}
  {X : Pointed-Type l1} {X' : Pointed-Type l2} (Y : Pointed-Type l3)
  (g : X' →∗ X)
  (f : suspension-Pointed-Type (suspension-Pointed-Type X) →∗ Y)
  where

  naturality-domain-double-transpose-suspension-loop-adjunction :
    double-transpose-suspension-loop-adjunction X' Y
      ( f ∘∗ pointed-map-suspension (pointed-map-suspension g)) ＝
    double-transpose-suspension-loop-adjunction X Y f ∘∗ g
  naturality-domain-double-transpose-suspension-loop-adjunction =
    ( ap
      ( transpose-suspension-loop-adjunction X' (Ω Y))
      ( naturality-domain-transpose-suspension-loop-adjunction Y
        ( pointed-map-suspension g)
        ( f))) ∙
    ( naturality-domain-transpose-suspension-loop-adjunction (Ω Y) g
      ( transpose-suspension-loop-adjunction (suspension-Pointed-Type X) Y f))
```
