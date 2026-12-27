# The dependent universal property of bouquets of circles

```agda
module synthetic-homotopy-theory.dependent-universal-property-bouquets-of-circles where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-dependent-functions
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.type-theoretic-principle-of-choice
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.flattening-lemma-circle
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
```

</details>

## Idea

Let `s := (x₀ , l)` be a
[bouquet structure](synthetic-homotopy-theory.universal-property-bouquets-of-circles.md)
on a type `X`, indexed by `A`. A
{{#concept "dependent bouquet structure" Agda=dependent-bouquet-structure}} on
a type family `E` over `X` is an element `e : E x₀` equipped with
identifications `tr E (l a) e ＝ e` for every `a : A`. Every section `h` of `E`
gives the dependent bouquet structure `(h x₀ , apd h ∘ l)`.

If `s` satisfies the universal property of the bouquet of circles, then it also
satisfies the **dependent universal property** of the bouquet of circles: the map
from sections of `E` to dependent bouquet structures on `E` is an
[equivalence](foundation-core.equivalences.md) for every `E`. Indeed, a map
`X → Σ X E` is a map `f : X → X` with a section of `E ∘ f`, and a bouquet
structure on `Σ X E` is a bouquet structure `t` on `X` with a dependent bouquet
structure over `t`. The evaluation map of `Σ X E` is a map of total spaces over
the evaluation map of `X`, so it is a fiberwise equivalence.

As a consequence we obtain the
{{#concept "flattening lemma" Disambiguation="of bouquets of circles" Agda=is-equiv-ev-flattening-bouquet-structure}}:
for a family `Q` over `X`, a map `Σ X Q → Z` is a map `g : Q x₀ → Z` equipped
with homotopies `g ~ g ∘ tr Q (l a)` for every `a : A`.

## Definitions

### Dependent bouquet structures

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (E : X → UU l3)
  where

  dependent-bouquet-structure : UU (l1 ⊔ l3)
  dependent-bouquet-structure =
    Σ ( E (base-bouquet-structure s))
      ( λ e → (a : A) → tr E (loop-bouquet-structure s a) e ＝ e)

  ev-dependent-bouquet-structure :
    ((x : X) → E x) → dependent-bouquet-structure
  pr1 (ev-dependent-bouquet-structure h) = h (base-bouquet-structure s)
  pr2 (ev-dependent-bouquet-structure h) a = apd h (loop-bouquet-structure s a)
```

### The evaluation map of the flattening lemma

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (Q : X → UU l3) (Z : UU l4)
  where

  fixed-map-tr-bouquet-structure : UU (l1 ⊔ l3 ⊔ l4)
  fixed-map-tr-bouquet-structure =
    Σ ( Q (base-bouquet-structure s) → Z)
      ( λ g → (a : A) → g ~ g ∘ tr Q (loop-bouquet-structure s a))

  ev-flattening-bouquet-structure :
    (Σ X Q → Z) → fixed-map-tr-bouquet-structure
  pr1 (ev-flattening-bouquet-structure k) v = k (base-bouquet-structure s , v)
  pr2 (ev-flattening-bouquet-structure k) a v =
    ap k (eq-pair-Σ (loop-bouquet-structure s a) refl)
```

## Properties

### The action on identifications of a map into a dependent pair type

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {Y : UU l2} (E : Y → UU l3)
  (f : X → Y) (h : (x : X) → E (f x))
  where

  apd-comp-base : {x y : X} (p : x ＝ y) → tr E (ap f p) (h x) ＝ h y
  apd-comp-base refl = refl

  compute-pair-eq-Σ-ap-map-into-Σ :
    {x y : X} (p : x ＝ y) →
    pair-eq-Σ (ap (λ x' → (f x' , h x')) p) ＝ (ap f p , apd-comp-base p)
  compute-pair-eq-Σ-ap-map-into-Σ refl = refl

module _
  {l1 l2 : Level} {X : UU l1} (E : X → UU l2) (h : (x : X) → E x)
  where

  compute-apd-comp-base-id :
    {x y : X} (p : x ＝ y) →
    ap (λ r → tr E r (h x)) (inv (ap-id p)) ∙ apd-comp-base E id h p ＝
    apd h p
  compute-apd-comp-base-id refl = refl
```

### Bouquet structures on dependent pair types

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} (E : X → UU l3)
  where

  bouquet-structure-over : UU (l1 ⊔ l2 ⊔ l3)
  bouquet-structure-over =
    Σ (bouquet-structure A X) (λ t → dependent-bouquet-structure t E)

  bouquet-structure-over-family-of-Eq-Σ :
    (x : X) (e : E x) → ((a : A) → Eq-Σ {B = E} (x , e) (x , e)) →
    bouquet-structure-over
  bouquet-structure-over-family-of-Eq-Σ x e N =
    ( (x , λ a → pr1 (N a)) , (e , λ a → pr2 (N a)))

  map-bouquet-structure-over-bouquet-structure-Σ :
    bouquet-structure A (Σ X E) → bouquet-structure-over
  map-bouquet-structure-over-bouquet-structure-Σ ((x , e) , M) =
    bouquet-structure-over-family-of-Eq-Σ x e (λ a → pair-eq-Σ (M a))

  map-inv-bouquet-structure-over-bouquet-structure-Σ :
    bouquet-structure-over → bouquet-structure A (Σ X E)
  map-inv-bouquet-structure-over-bouquet-structure-Σ ((x , L) , (e , K)) =
    ( (x , e) , λ a → eq-pair-Σ (L a) (K a))

  is-equiv-map-bouquet-structure-over-bouquet-structure-Σ :
    is-equiv map-bouquet-structure-over-bouquet-structure-Σ
  is-equiv-map-bouquet-structure-over-bouquet-structure-Σ =
    is-equiv-is-invertible
      ( map-inv-bouquet-structure-over-bouquet-structure-Σ)
      ( λ ((x , L) , (e , K)) →
        ap
          ( bouquet-structure-over-family-of-Eq-Σ x e)
          ( eq-htpy
            ( λ a → is-retraction-pair-eq-Σ (x , e) (x , e) (L a , K a))))
      ( λ ((x , e) , M) →
        ap
          ( pair (x , e))
          ( eq-htpy (λ a → is-section-pair-eq-Σ (x , e) (x , e) (M a))))
```

### The dependent universal property of bouquets of circles

```agda
module _
  {l1 l2 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (up-s : universal-property-bouquet-of-circles s)
  {l3 : Level} (E : X → UU l3)
  where

  map-fiber-ev-bouquet-structure-Σ :
    (f : X → X) → ((x : X) → E (f x)) →
    dependent-bouquet-structure (ev-bouquet-structure s X f) E
  pr1 (map-fiber-ev-bouquet-structure-Σ f h) = h (base-bouquet-structure s)
  pr2 (map-fiber-ev-bouquet-structure-Σ f h) a =
    apd-comp-base E f h (loop-bouquet-structure s a)

  htpy-map-Σ-map-fiber-ev-bouquet-structure-Σ :
    ( map-bouquet-structure-over-bouquet-structure-Σ E) ∘
    ( ev-bouquet-structure s (Σ X E)) ∘
    ( map-inv-distributive-Π-Σ) ~
    map-Σ
      ( λ t → dependent-bouquet-structure t E)
      ( ev-bouquet-structure s X)
      ( map-fiber-ev-bouquet-structure-Σ)
  htpy-map-Σ-map-fiber-ev-bouquet-structure-Σ (f , h) =
    ap
      ( bouquet-structure-over-family-of-Eq-Σ E
        ( f (base-bouquet-structure s))
        ( h (base-bouquet-structure s)))
      ( eq-htpy
        ( λ a →
          compute-pair-eq-Σ-ap-map-into-Σ E f h (loop-bouquet-structure s a)))

  abstract
    is-fiberwise-equiv-map-fiber-ev-bouquet-structure-Σ :
      (f : X → X) → is-equiv (map-fiber-ev-bouquet-structure-Σ f)
    is-fiberwise-equiv-map-fiber-ev-bouquet-structure-Σ =
      is-fiberwise-equiv-is-equiv-map-Σ
        ( λ t → dependent-bouquet-structure t E)
        ( ev-bouquet-structure s X)
        ( map-fiber-ev-bouquet-structure-Σ)
        ( up-s X)
        ( is-equiv-htpy' _
          ( htpy-map-Σ-map-fiber-ev-bouquet-structure-Σ)
          ( is-equiv-comp _ _
            ( is-equiv-map-inv-distributive-Π-Σ)
            ( is-equiv-comp _ _
              ( up-s (Σ X E))
              ( is-equiv-map-bouquet-structure-over-bouquet-structure-Σ E))))

  map-dependent-bouquet-structure-ev-id :
    dependent-bouquet-structure (ev-bouquet-structure s X id) E →
    dependent-bouquet-structure s E
  map-dependent-bouquet-structure-ev-id =
    tot
      ( λ e →
        map-Π
          ( λ a →
            ( ap
              ( λ r → tr E r e)
              ( inv (ap-id (loop-bouquet-structure s a)))) ∙_))

  is-equiv-map-dependent-bouquet-structure-ev-id :
    is-equiv map-dependent-bouquet-structure-ev-id
  is-equiv-map-dependent-bouquet-structure-ev-id =
    is-equiv-tot-is-fiberwise-equiv
      ( λ e →
        is-equiv-map-Π-is-fiberwise-equiv
          ( λ a →
            is-equiv-concat
              ( ap
                ( λ r → tr E r e)
                ( inv (ap-id (loop-bouquet-structure s a))))
              ( e)))

  abstract
    is-equiv-ev-dependent-bouquet-structure :
      is-equiv (ev-dependent-bouquet-structure s E)
    is-equiv-ev-dependent-bouquet-structure =
      is-equiv-htpy'
        ( map-dependent-bouquet-structure-ev-id ∘
          map-fiber-ev-bouquet-structure-Σ id)
        ( λ h →
          eq-pair-eq-fiber
            ( eq-htpy
              ( λ a →
                compute-apd-comp-base-id E h (loop-bouquet-structure s a))))
        ( is-equiv-comp _ _
          ( is-fiberwise-equiv-map-fiber-ev-bouquet-structure-Σ id)
          ( is-equiv-map-dependent-bouquet-structure-ev-id))
```

### The flattening lemma for bouquets of circles

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (up-s : universal-property-bouquet-of-circles s)
  (Q : X → UU l3) (Z : UU l4)
  where

  htpy-ev-flattening-bouquet-structure :
    ( ( tot
        ( λ g →
          map-Π
            ( λ a →
              htpy-tr-eq-tr-function-type Q Z
                ( loop-bouquet-structure s a)
                ( g)
                ( g)))) ∘
      ( ev-dependent-bouquet-structure s (λ x → Q x → Z)) ∘
      ( ev-pair)) ~
    ev-flattening-bouquet-structure s Q Z
  htpy-ev-flattening-bouquet-structure k =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ a →
          eq-htpy
            ( compute-htpy-tr-eq-tr-function-type-apd Q Z
              ( ev-pair k)
              ( loop-bouquet-structure s a))))

  abstract
    is-equiv-ev-flattening-bouquet-structure :
      is-equiv (ev-flattening-bouquet-structure s Q Z)
    is-equiv-ev-flattening-bouquet-structure =
      is-equiv-htpy' _
        ( htpy-ev-flattening-bouquet-structure)
        ( is-equiv-comp _ _
          ( is-equiv-ev-pair)
          ( is-equiv-comp _ _
            ( is-equiv-ev-dependent-bouquet-structure s up-s (λ x → Q x → Z))
            ( is-equiv-tot-is-fiberwise-equiv
              ( λ g →
                is-equiv-map-Π-is-fiberwise-equiv
                  ( λ a →
                    is-equiv-htpy-tr-eq-tr-function-type Q Z
                      ( loop-bouquet-structure s a)
                      ( g)
                      ( g))))))
```
