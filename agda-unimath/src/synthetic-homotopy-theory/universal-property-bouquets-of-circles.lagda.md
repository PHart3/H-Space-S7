# The universal property of bouquets of circles

```agda
module synthetic-homotopy-theory.universal-property-bouquets-of-circles where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.connected-types
open import foundation.coproduct-types
open import foundation.decidable-equality
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.null-homotopic-maps
open import foundation.precomposition-functions
open import foundation.propositional-truncations
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.unit-type
open import foundation.universal-property-equivalences
open import foundation.universe-levels

open import structured-types.pointed-types

open import synthetic-homotopy-theory.bouquets-of-circles
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.suspension-structures
open import synthetic-homotopy-theory.suspensions-of-types
open import synthetic-homotopy-theory.universal-property-circle
open import synthetic-homotopy-theory.universal-property-suspensions
open import synthetic-homotopy-theory.wedges-of-pointed-types

open import univalent-combinatorics.finite-choice
open import univalent-combinatorics.finite-types
```

</details>

## Idea

A {{#concept "bouquet structure" Agda=bouquet-structure}} indexed by a type `A`
on a type `X` consists of a point `x : X` and a family of loops
`l : A → x ＝ x`. A bouquet structure `(x , l)` on `X` satisfies the
{{#concept "universal property of the bouquet of circles" Agda=universal-property-bouquet-of-circles}}
indexed by `A` if for every type `Z` the map

```text
  (X → Z) → Σ (z : Z), (A → z ＝ z)
```

given by `f ↦ (f x , a ↦ ap f (l a))` is an
[equivalence](foundation-core.equivalences.md).

The [bouquet of circles](synthetic-homotopy-theory.bouquets-of-circles.md)
indexed by `A` satisfies this universal property. The
[circle](synthetic-homotopy-theory.circle.md) satisfies it for `A := 1`, and if
`X` and `Y` satisfy it for `A` and `B`, then their
[wedge](synthetic-homotopy-theory.wedges-of-pointed-types.md) `X ∨ Y` satisfies
it for `A + B`. Any two types satisfying the universal property for `A` are
equivalent. Consequently, if `A` has
[decidable equality](foundation.decidable-equality.md), then every type
satisfying the universal property of the bouquet of circles indexed by `A` is a
[1-type](foundation-core.1-types.md). In particular, finite wedges of circles
are 1-types.

## Definitions

### Bouquet structures

```agda
module _
  {l1 l2 : Level} (A : UU l1) (X : UU l2)
  where

  bouquet-structure : UU (l1 ⊔ l2)
  bouquet-structure = Σ X (λ x → A → x ＝ x)

module _
  {l1 l2 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  where

  base-bouquet-structure : X
  base-bouquet-structure = pr1 s

  loop-bouquet-structure : A → base-bouquet-structure ＝ base-bouquet-structure
  loop-bouquet-structure = pr2 s
```

### The universal property of bouquets of circles

```agda
module _
  {l1 l2 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  where

  ev-bouquet-structure :
    {l3 : Level} (Z : UU l3) → (X → Z) → bouquet-structure A Z
  ev-bouquet-structure Z f =
    ( f (base-bouquet-structure s) , λ a → ap f (loop-bouquet-structure s a))

  universal-property-bouquet-of-circles : UUω
  universal-property-bouquet-of-circles =
    {l : Level} (Z : UU l) → is-equiv (ev-bouquet-structure Z)
```

### Identifications of bouquet structures

An identification of bouquet structures `(x , l) ＝ (y , m)` gives an
identification `p : x ＝ y` such that `l a ∙ p ＝ p ∙ m a` for every `a : A`.

```agda
module _
  {l1 l2 : Level} {A : UU l1} {X : UU l2}
  where

  Eq-bouquet-structure : (s t : bouquet-structure A X) → UU (l1 ⊔ l2)
  Eq-bouquet-structure s t =
    Σ ( base-bouquet-structure s ＝ base-bouquet-structure t)
      ( λ p →
        (a : A) →
        loop-bouquet-structure s a ∙ p ＝ p ∙ loop-bouquet-structure t a)

  Eq-eq-bouquet-structure :
    (s t : bouquet-structure A X) → s ＝ t → Eq-bouquet-structure s t
  Eq-eq-bouquet-structure s .s refl = (refl , λ a → right-unit)
```

## Properties

### Types with the universal property of the bouquet of circles indexed by `A` are equivalent

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} {Y : UU l3}
  (s : bouquet-structure A X) (f : X → Y)
  where

  htpy-ev-bouquet-structure-precomp :
    {l4 : Level} (Z : UU l4) →
    ev-bouquet-structure (ev-bouquet-structure s Y f) Z ~
    ev-bouquet-structure s Z ∘ precomp f Z
  htpy-ev-bouquet-structure-precomp Z h =
    eq-pair-eq-fiber
      ( eq-htpy (λ a → inv (ap-comp h f (loop-bouquet-structure s a))))

  abstract
    is-equiv-eq-ev-bouquet-structure-universal-property-bouquet-of-circles :
      universal-property-bouquet-of-circles s →
      (t : bouquet-structure A Y) → ev-bouquet-structure s Y f ＝ t →
      universal-property-bouquet-of-circles t → is-equiv f
    is-equiv-eq-ev-bouquet-structure-universal-property-bouquet-of-circles
      up-s ._ refl up-t =
      is-equiv-is-equiv-precomp f
        ( λ Z →
          is-equiv-right-factor
            ( ev-bouquet-structure s Z)
            ( precomp f Z)
            ( up-s Z)
            ( is-equiv-htpy'
              ( ev-bouquet-structure (ev-bouquet-structure s Y f) Z)
              ( htpy-ev-bouquet-structure-precomp Z)
              ( up-t Z)))

module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} {Y : UU l3}
  (s : bouquet-structure A X) (up-s : universal-property-bouquet-of-circles s)
  (t : bouquet-structure A Y) (up-t : universal-property-bouquet-of-circles t)
  where

  map-equiv-universal-property-bouquet-of-circles : X → Y
  map-equiv-universal-property-bouquet-of-circles =
    map-inv-is-equiv (up-s Y) t

  is-equiv-map-equiv-universal-property-bouquet-of-circles :
    is-equiv map-equiv-universal-property-bouquet-of-circles
  is-equiv-map-equiv-universal-property-bouquet-of-circles =
    is-equiv-eq-ev-bouquet-structure-universal-property-bouquet-of-circles
      ( s)
      ( map-equiv-universal-property-bouquet-of-circles)
      ( up-s)
      ( t)
      ( is-section-map-inv-is-equiv (up-s Y) t)
      ( up-t)

  equiv-universal-property-bouquet-of-circles : X ≃ Y
  equiv-universal-property-bouquet-of-circles =
    ( map-equiv-universal-property-bouquet-of-circles ,
      is-equiv-map-equiv-universal-property-bouquet-of-circles)
```

### The bouquet of circles satisfies the universal property of the bouquet of circles

```agda
module _
  {l1 : Level} (A : UU l1)
  where

  bouquet-structure-bouquet-of-circles :
    bouquet-structure A (bouquet-of-circles A)
  bouquet-structure-bouquet-of-circles =
    ( base-bouquet-of-circles A , loop-bouquet-of-circles A)

  module _
    {l2 : Level} (Z : UU l2)
    where

    bouquet-structure-suspension-structure :
      suspension-structure (A + unit) Z → bouquet-structure A Z
    bouquet-structure-suspension-structure (n , s , m) =
      ( n , λ a → m (inl a) ∙ inv (m (inr star)))

    suspension-structure-bouquet-structure :
      bouquet-structure A Z → suspension-structure (A + unit) Z
    suspension-structure-bouquet-structure (z , l) =
      ( z , z , rec-coproduct l (λ _ → refl))

    is-section-suspension-structure-bouquet-structure :
      bouquet-structure-suspension-structure ∘
      suspension-structure-bouquet-structure ~
      id
    is-section-suspension-structure-bouquet-structure (z , l) =
      eq-pair-eq-fiber (eq-htpy (λ a → right-unit))

    is-retraction-suspension-structure-bouquet-structure :
      suspension-structure-bouquet-structure ∘
      bouquet-structure-suspension-structure ~
      id
    is-retraction-suspension-structure-bouquet-structure (n , s , m) =
      eq-pair-eq-fiber
        ( eq-refl-meridian-suspension-structure-bouquet-structure
          ( m (inr star))
          ( m)
          ( refl))
      where
      eq-refl-meridian-suspension-structure-bouquet-structure :
        {s' : Z} (p : n ＝ s') (m' : A + unit → n ＝ s') → m' (inr star) ＝ p →
        Id
          { A = Σ Z (λ s'' → A + unit → n ＝ s'')}
          ( n , rec-coproduct (λ a → m' (inl a) ∙ inv p) (λ _ → refl))
          ( s' , m')
      eq-refl-meridian-suspension-structure-bouquet-structure refl m' q =
        eq-pair-eq-fiber
          ( eq-htpy
            ( λ where
              (inl a) → right-unit
              (inr star) → inv q))

    is-equiv-bouquet-structure-suspension-structure :
      is-equiv bouquet-structure-suspension-structure
    is-equiv-bouquet-structure-suspension-structure =
      is-equiv-is-invertible
        ( suspension-structure-bouquet-structure)
        ( is-section-suspension-structure-bouquet-structure)
        ( is-retraction-suspension-structure-bouquet-structure)

    htpy-ev-bouquet-structure-bouquet-of-circles :
      ev-bouquet-structure bouquet-structure-bouquet-of-circles Z ~
      bouquet-structure-suspension-structure ∘
      ev-suspension (suspension-structure-suspension (A + unit)) Z
    htpy-ev-bouquet-structure-bouquet-of-circles f =
      eq-pair-eq-fiber
        ( eq-htpy
          ( λ a →
            ( ap-concat f
              ( meridian-suspension (inl a))
              ( inv (meridian-suspension (inr star)))) ∙
            ( ap
              ( ap f (meridian-suspension (inl a)) ∙_)
              ( ap-inv f (meridian-suspension (inr star))))))

  abstract
    up-bouquet-of-circles :
      universal-property-bouquet-of-circles
        ( bouquet-structure-bouquet-of-circles)
    up-bouquet-of-circles Z =
      is-equiv-htpy
        ( bouquet-structure-suspension-structure Z ∘
          ev-suspension (suspension-structure-suspension (A + unit)) Z)
        ( htpy-ev-bouquet-structure-bouquet-of-circles Z)
        ( is-equiv-comp
          ( bouquet-structure-suspension-structure Z)
          ( ev-suspension (suspension-structure-suspension (A + unit)) Z)
          ( up-suspension Z)
          ( is-equiv-bouquet-structure-suspension-structure Z))
```

### Types with the universal property of a bouquet of circles indexed by a type with decidable equality are 1-types

```agda
module _
  {l1 l2 : Level} {A : UU l1} {X : UU l2}
  (s : bouquet-structure A X) (up-s : universal-property-bouquet-of-circles s)
  (d : has-decidable-equality A)
  where

  abstract
    is-1-type-universal-property-bouquet-of-circles : is-1-type X
    is-1-type-universal-property-bouquet-of-circles =
      is-1-type-equiv
        ( bouquet-of-circles A)
        ( equiv-universal-property-bouquet-of-circles
          ( s)
          ( up-s)
          ( bouquet-structure-bouquet-of-circles A)
          ( up-bouquet-of-circles A))
        ( is-1-type-bouquet-of-circles d)

    is-1-type-product-𝕊¹-universal-property-bouquet-of-circles :
      is-1-type (X × 𝕊¹)
    is-1-type-product-𝕊¹-universal-property-bouquet-of-circles =
      is-trunc-product one-𝕋
        ( is-1-type-universal-property-bouquet-of-circles)
        ( is-1-type-𝕊¹)
```

### The circle satisfies the universal property of the bouquet of circles indexed by the unit type

```agda
bouquet-structure-𝕊¹ : bouquet-structure unit 𝕊¹
bouquet-structure-𝕊¹ = (base-𝕊¹ , λ _ → loop-𝕊¹)

abstract
  up-bouquet-structure-𝕊¹ :
    universal-property-bouquet-of-circles bouquet-structure-𝕊¹
  up-bouquet-structure-𝕊¹ Z =
    is-equiv-comp
      ( λ (α : free-loop Z) → (pr1 α , λ _ → pr2 α))
      ( ev-free-loop free-loop-𝕊¹ Z)
      ( universal-property-𝕊¹ Z)
      ( is-equiv-is-invertible
        ( λ t → (pr1 t , pr2 t star))
        ( refl-htpy)
        ( refl-htpy))
```

### The wedge of two types with the universal property of bouquets of circles

Consider types `X` and `Y` with bouquet structures indexed by `A` and `B`. The
wedge `X ∨ Y` at the base points has a bouquet structure indexed by `A + B`:
its base point is the base point of `X`, the loops indexed by `A` are the loops
of `X`, and the loops indexed by `B` are the loops of `Y` conjugated by the
identification of the two base points. If `X` and `Y` satisfy the universal
property of bouquets of circles, then so does `X ∨ Y`.

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {X : UU l3} {Y : UU l4}
  (s : bouquet-structure A X) (t : bouquet-structure B Y)
  where

  pointed-type-wedge-bouquet-structure : Pointed-Type (l3 ⊔ l4)
  pointed-type-wedge-bouquet-structure =
    (X , base-bouquet-structure s) ∨∗ (Y , base-bouquet-structure t)

  type-wedge-bouquet-structure : UU (l3 ⊔ l4)
  type-wedge-bouquet-structure =
    type-Pointed-Type pointed-type-wedge-bouquet-structure

  inl-wedge-bouquet-structure : X → type-wedge-bouquet-structure
  inl-wedge-bouquet-structure =
    map-inl-wedge-Pointed-Type
      ( X , base-bouquet-structure s)
      ( Y , base-bouquet-structure t)

  inr-wedge-bouquet-structure : Y → type-wedge-bouquet-structure
  inr-wedge-bouquet-structure =
    map-inr-wedge-Pointed-Type
      ( X , base-bouquet-structure s)
      ( Y , base-bouquet-structure t)

  glue-wedge-bouquet-structure :
    inl-wedge-bouquet-structure (base-bouquet-structure s) ＝
    inr-wedge-bouquet-structure (base-bouquet-structure t)
  glue-wedge-bouquet-structure =
    glue-wedge-Pointed-Type
      ( X , base-bouquet-structure s)
      ( Y , base-bouquet-structure t)

  loop-wedge-bouquet-structure :
    A + B →
    inl-wedge-bouquet-structure (base-bouquet-structure s) ＝
    inl-wedge-bouquet-structure (base-bouquet-structure s)
  loop-wedge-bouquet-structure (inl a) =
    ap inl-wedge-bouquet-structure (loop-bouquet-structure s a)
  loop-wedge-bouquet-structure (inr b) =
    ( glue-wedge-bouquet-structure) ∙
    ( ( ap inr-wedge-bouquet-structure (loop-bouquet-structure t b)) ∙
      ( inv glue-wedge-bouquet-structure))

  wedge-bouquet-structure :
    bouquet-structure (A + B) type-wedge-bouquet-structure
  wedge-bouquet-structure =
    ( inl-wedge-bouquet-structure (base-bouquet-structure s) ,
      loop-wedge-bouquet-structure)

  module _
    {l5 : Level} (Z : UU l5)
    where

    pair-of-bouquet-structures-with-equal-base : UU (l1 ⊔ l2 ⊔ l5)
    pair-of-bouquet-structures-with-equal-base =
      Σ ( bouquet-structure A Z)
        ( λ σ →
          Σ ( bouquet-structure B Z)
            ( λ τ →
              unit → base-bouquet-structure σ ＝ base-bouquet-structure τ))

    loop-bouquet-structure-pair-of-bouquet-structures-with-equal-base :
      (x : pair-of-bouquet-structures-with-equal-base) →
      A + B → base-bouquet-structure (pr1 x) ＝ base-bouquet-structure (pr1 x)
    loop-bouquet-structure-pair-of-bouquet-structures-with-equal-base
      ( σ , τ , p) (inl a) =
      loop-bouquet-structure σ a
    loop-bouquet-structure-pair-of-bouquet-structures-with-equal-base
      ( σ , τ , p) (inr b) =
      p star ∙ (loop-bouquet-structure τ b ∙ inv (p star))

    bouquet-structure-pair-of-bouquet-structures-with-equal-base :
      pair-of-bouquet-structures-with-equal-base → bouquet-structure (A + B) Z
    bouquet-structure-pair-of-bouquet-structures-with-equal-base x =
      ( base-bouquet-structure (pr1 x) ,
        loop-bouquet-structure-pair-of-bouquet-structures-with-equal-base x)

    pair-of-bouquet-structures-with-equal-base-bouquet-structure :
      bouquet-structure (A + B) Z → pair-of-bouquet-structures-with-equal-base
    pair-of-bouquet-structures-with-equal-base-bouquet-structure (z , L) =
      ( (z , L ∘ inl) , (z , L ∘ inr) , λ _ → refl)

    is-section-pair-of-bouquet-structures-with-equal-base-bouquet-structure :
      bouquet-structure-pair-of-bouquet-structures-with-equal-base ∘
      pair-of-bouquet-structures-with-equal-base-bouquet-structure ~
      id
    is-section-pair-of-bouquet-structures-with-equal-base-bouquet-structure
      ( z , L) =
      eq-pair-eq-fiber
        ( eq-htpy
          ( λ where
            (inl a) → refl
            (inr b) → right-unit))

    eq-conjugate-pair-of-bouquet-structures-with-equal-base :
      {z z' : Z} (q : z ＝ z') (L : B → z' ＝ z') →
      Id
        { A = Σ (bouquet-structure B Z) (λ τ → unit → z ＝ pr1 τ)}
        ( (z , λ b → q ∙ (L b ∙ inv q)) , λ _ → refl)
        ( (z' , L) , λ _ → q)
    eq-conjugate-pair-of-bouquet-structures-with-equal-base refl L =
      ap
        ( λ L' → ((_ , L') , λ _ → refl))
        ( eq-htpy (λ b → right-unit))

    is-retraction-pair-of-bouquet-structures-with-equal-base-bouquet-structure :
      pair-of-bouquet-structures-with-equal-base-bouquet-structure ∘
      bouquet-structure-pair-of-bouquet-structures-with-equal-base ~
      id
    is-retraction-pair-of-bouquet-structures-with-equal-base-bouquet-structure
      ( σ , (z' , L) , p) =
      ap
        ( pair σ)
        ( eq-conjugate-pair-of-bouquet-structures-with-equal-base (p star) L)

    is-equiv-bouquet-structure-pair-of-bouquet-structures-with-equal-base :
      is-equiv bouquet-structure-pair-of-bouquet-structures-with-equal-base
    is-equiv-bouquet-structure-pair-of-bouquet-structures-with-equal-base =
      is-equiv-is-invertible
        ( pair-of-bouquet-structures-with-equal-base-bouquet-structure)
        ( is-section-pair-of-bouquet-structures-with-equal-base-bouquet-structure)
        ( is-retraction-pair-of-bouquet-structures-with-equal-base-bouquet-structure)

    pair-of-bouquet-structures-with-equal-base-cocone :
      cocone
        ( point (base-bouquet-structure s))
        ( point (base-bouquet-structure t))
        ( Z) →
      pair-of-bouquet-structures-with-equal-base
    pair-of-bouquet-structures-with-equal-base-cocone =
      map-Σ
        ( λ σ →
          Σ ( bouquet-structure B Z)
            ( λ τ →
              unit → base-bouquet-structure σ ＝ base-bouquet-structure τ))
        ( ev-bouquet-structure s Z)
        ( λ h →
          map-Σ
            ( λ τ → unit → h (base-bouquet-structure s) ＝ pr1 τ)
            ( ev-bouquet-structure t Z)
            ( λ k → id))

    htpy-ev-bouquet-structure-wedge-bouquet-structure :
      ev-bouquet-structure wedge-bouquet-structure Z ~
      ( bouquet-structure-pair-of-bouquet-structures-with-equal-base) ∘
      ( pair-of-bouquet-structures-with-equal-base-cocone) ∘
      ( cocone-map
        ( point (base-bouquet-structure s))
        ( point (base-bouquet-structure t))
        ( cocone-pushout
          ( point (base-bouquet-structure s))
          ( point (base-bouquet-structure t))))
    htpy-ev-bouquet-structure-wedge-bouquet-structure f =
      eq-pair-eq-fiber
        ( eq-htpy
          ( λ where
            (inl a) →
              inv
                ( ap-comp f
                  ( inl-wedge-bouquet-structure)
                  ( loop-bouquet-structure s a))
            (inr b) →
              ( ap-concat f
                ( glue-wedge-bouquet-structure)
                ( ( ap
                    ( inr-wedge-bouquet-structure)
                    ( loop-bouquet-structure t b)) ∙
                  ( inv glue-wedge-bouquet-structure))) ∙
              ( ap
                ( ap f glue-wedge-bouquet-structure ∙_)
                ( ( ap-concat f
                    ( ap
                      ( inr-wedge-bouquet-structure)
                      ( loop-bouquet-structure t b))
                    ( inv glue-wedge-bouquet-structure)) ∙
                  ( ap-binary
                    ( _∙_)
                    ( inv
                      ( ap-comp f
                        ( inr-wedge-bouquet-structure)
                        ( loop-bouquet-structure t b)))
                    ( ap-inv f glue-wedge-bouquet-structure))))))

  abstract
    up-wedge-bouquet-structure :
      universal-property-bouquet-of-circles s →
      universal-property-bouquet-of-circles t →
      universal-property-bouquet-of-circles wedge-bouquet-structure
    up-wedge-bouquet-structure up-s up-t Z =
      is-equiv-htpy
        ( ( bouquet-structure-pair-of-bouquet-structures-with-equal-base Z) ∘
          ( pair-of-bouquet-structures-with-equal-base-cocone Z) ∘
          ( cocone-map
            ( point (base-bouquet-structure s))
            ( point (base-bouquet-structure t))
            ( cocone-pushout
              ( point (base-bouquet-structure s))
              ( point (base-bouquet-structure t)))))
        ( htpy-ev-bouquet-structure-wedge-bouquet-structure Z)
        ( is-equiv-comp
          ( bouquet-structure-pair-of-bouquet-structures-with-equal-base Z)
          ( ( pair-of-bouquet-structures-with-equal-base-cocone Z) ∘
            ( cocone-map
              ( point (base-bouquet-structure s))
              ( point (base-bouquet-structure t))
              ( cocone-pushout
                ( point (base-bouquet-structure s))
                ( point (base-bouquet-structure t)))))
          ( is-equiv-comp
            ( pair-of-bouquet-structures-with-equal-base-cocone Z)
            ( cocone-map
              ( point (base-bouquet-structure s))
              ( point (base-bouquet-structure t))
              ( cocone-pushout
                ( point (base-bouquet-structure s))
                ( point (base-bouquet-structure t))))
            ( up-pushout
              ( point (base-bouquet-structure s))
              ( point (base-bouquet-structure t))
              ( Z))
            ( is-equiv-map-Σ
              ( λ σ →
                Σ ( bouquet-structure B Z)
                  ( λ τ →
                    unit →
                    base-bouquet-structure σ ＝ base-bouquet-structure τ))
              ( up-s Z)
              ( λ h →
                is-equiv-map-Σ
                  ( λ τ → unit → h (base-bouquet-structure s) ＝ pr1 τ)
                  ( up-t Z)
                  ( λ k → is-equiv-id))))
          ( is-equiv-bouquet-structure-pair-of-bouquet-structures-with-equal-base
            ( Z)))
```

### Maps out of bouquets of circles that send every loop to the constant loop are null-homotopic

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (up-s : universal-property-bouquet-of-circles s)
  {Z : UU l3} (f : X → Z)
  (H : (a : A) → ap f (loop-bouquet-structure s a) ＝ refl)
  where

  htpy-const-is-refl-ap-loop-bouquet-structure :
    f ~ (λ _ → f (base-bouquet-structure s))
  htpy-const-is-refl-ap-loop-bouquet-structure =
    htpy-eq
      ( is-injective-is-equiv
        ( up-s Z)
        ( eq-pair-eq-fiber
          ( eq-htpy
            ( λ a →
              ( H a) ∙
              ( inv
                ( ap-const
                  ( f (base-bouquet-structure s))
                  ( loop-bouquet-structure s a)))))))

  is-null-homotopic-map-is-refl-ap-loop-bouquet-structure :
    is-null-homotopic-map f
  pr1 is-null-homotopic-map-is-refl-ap-loop-bouquet-structure =
    f (base-bouquet-structure s)
  pr2 is-null-homotopic-map-is-refl-ap-loop-bouquet-structure =
    htpy-const-is-refl-ap-loop-bouquet-structure
```

### Maps out of finite bouquets of circles into 1-connected types are merely null-homotopic

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (up-s : universal-property-bouquet-of-circles s)
  (K : is-finite A)
  {Z : UU l3} (L : is-connected one-𝕋 Z) (f : X → Z)
  where

  abstract
    is-merely-null-homotopic-map-is-finite-bouquet-structure-is-1-connected :
      type-trunc-Prop (is-null-homotopic-map f)
    is-merely-null-homotopic-map-is-finite-bouquet-structure-is-1-connected =
      map-trunc-Prop
        ( is-null-homotopic-map-is-refl-ap-loop-bouquet-structure s up-s f)
        ( finite-choice
          ( K)
          ( λ a →
            mere-eq-is-0-connected
              ( is-connected-eq-is-connected L)
              ( ap f (loop-bouquet-structure s a))
              ( refl)))
```
