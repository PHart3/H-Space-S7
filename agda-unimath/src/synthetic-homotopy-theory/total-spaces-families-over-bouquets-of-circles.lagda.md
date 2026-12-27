# Total spaces of families over bouquets of circles

```agda
module synthetic-homotopy-theory.total-spaces-families-over-bouquets-of-circles where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.dependent-universal-property-equivalences
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.precomposition-dependent-functions
open import foundation.precomposition-functions
open import foundation.transport-along-identifications
open import foundation.univalence
open import foundation.universal-property-equivalences
open import foundation.universe-levels

open import synthetic-homotopy-theory.connected-double-covers-circle
open import synthetic-homotopy-theory.dependent-universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
```

</details>

## Idea

Let `(x₀ , l)` be a
[bouquet structure](synthetic-homotopy-theory.universal-property-bouquets-of-circles.md)
on `X` indexed by `A` that satisfies the universal property of the bouquet of
circles. Consider a type family `Q` over `X` equipped with an
[equivalence](foundation-core.equivalences.md) `e : F ≃ Q x₀` and maps
`π a : F → F` such that the squares

```text
            π a
      F ----------> F
      |             |
    e |             | e
      ∨             ∨
    Q x₀ --------> Q x₀
        tr Q (l a)
```

[commute](foundation-core.commuting-squares-of-maps.md). Then the total space
`Σ X Q` is the graph with vertices `i : F` and an edge from `i` to `π a i` for
every `a : A` and `i : F`. More precisely, `Σ X Q` has the **vertices**
`(x₀ , e i)` and the **edges**

```text
  (x₀ , e i) ＝ (x₀ , e (π a i))
```

lying over the loops `l a`, and a map `Σ X Q → Z` is a map `g : F → Z` equipped
with identifications `g i ＝ g (π a i)`. This is a form of the
[flattening lemma](synthetic-homotopy-theory.dependent-universal-property-bouquets-of-circles.md).

## Definitions

### The vertices and edges of the total space

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (Q : X → UU l3) {F : UU l4} (e : F ≃ Q (base-bouquet-structure s))
  (π : A → F → F)
  (H :
    (a : A) →
    coherence-square-maps
      ( π a)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s a)))
  where

  vertex-total-space-family-bouquet-structure : F → Σ X Q
  vertex-total-space-family-bouquet-structure i =
    ( base-bouquet-structure s , map-equiv e i)

  edge-total-space-family-bouquet-structure :
    (a : A) (i : F) →
    vertex-total-space-family-bouquet-structure i ＝
    vertex-total-space-family-bouquet-structure (π a i)
  edge-total-space-family-bouquet-structure a i =
    ( eq-pair-Σ (loop-bouquet-structure s a) refl) ∙
    ( ap (pair (base-bouquet-structure s)) (H a i))

  compute-ap-pr1-edge-total-space-family-bouquet-structure :
    (a : A) (i : F) →
    ap pr1 (edge-total-space-family-bouquet-structure a i) ＝
    loop-bouquet-structure s a
  compute-ap-pr1-edge-total-space-family-bouquet-structure a i =
    ( compute-ap-pr1-concat-ap-pair
      ( eq-pair-Σ (loop-bouquet-structure s a) refl)
      ( H a i)) ∙
    ( ap-pr1-eq-pair-Σ (loop-bouquet-structure s a) refl)
```

### Maps out of the vertices that are invariant along the edges

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {F : UU l2} (π : A → F → F) (Z : UU l3)
  where

  fixed-map-family-of-maps : UU (l1 ⊔ l2 ⊔ l3)
  fixed-map-family-of-maps = Σ (F → Z) (λ g → (a : A) → g ~ g ∘ π a)

module _
  {l1 l2 l3 l4 l5 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (Q : X → UU l3) {F : UU l4} (e : F ≃ Q (base-bouquet-structure s))
  (π : A → F → F)
  (H :
    (a : A) →
    coherence-square-maps
      ( π a)
      ( map-equiv e)
      ( map-equiv e)
      ( tr Q (loop-bouquet-structure s a)))
  (Z : UU l5)
  where

  ev-vertex-edge-total-space-family-bouquet-structure :
    (Σ X Q → Z) → fixed-map-family-of-maps π Z
  pr1 (ev-vertex-edge-total-space-family-bouquet-structure k) =
    k ∘ vertex-total-space-family-bouquet-structure s Q e π H
  pr2 (ev-vertex-edge-total-space-family-bouquet-structure k) a i =
    ap k (edge-total-space-family-bouquet-structure s Q e π H a i)
```

## Properties

### Maps out of the total space are maps out of the vertices that are invariant along the edges

```agda
  fixed-map-family-of-maps-fixed-map-tr-bouquet-structure :
    fixed-map-tr-bouquet-structure s Q Z → fixed-map-family-of-maps π Z
  fixed-map-family-of-maps-fixed-map-tr-bouquet-structure =
    map-Σ
      ( λ g → (a : A) → g ~ g ∘ π a)
      ( precomp (map-equiv e) Z)
      ( λ f K a i → K a (map-equiv e i) ∙ ap f (H a i))

  abstract
    is-equiv-fixed-map-family-of-maps-fixed-map-tr-bouquet-structure :
      is-equiv fixed-map-family-of-maps-fixed-map-tr-bouquet-structure
    is-equiv-fixed-map-family-of-maps-fixed-map-tr-bouquet-structure =
      is-equiv-map-Σ
        ( λ g → (a : A) → g ~ g ∘ π a)
        ( is-equiv-precomp-equiv e Z)
        ( λ f →
          is-equiv-map-Π-is-fiberwise-equiv
            ( λ a →
              is-equiv-comp
                ( map-Π (λ i → concat' (f (map-equiv e i)) (ap f (H a i))))
                ( precomp-Π
                  ( map-equiv e)
                  ( λ v → f v ＝ f (tr Q (loop-bouquet-structure s a) v)))
                ( is-equiv-precomp-Π-is-equiv
                  ( is-equiv-map-equiv e)
                  ( λ v → f v ＝ f (tr Q (loop-bouquet-structure s a) v)))
                ( is-equiv-map-Π-is-fiberwise-equiv
                  ( λ i →
                    is-equiv-concat' (f (map-equiv e i)) (ap f (H a i))))))

  htpy-ev-vertex-edge-total-space-family-bouquet-structure :
    ev-vertex-edge-total-space-family-bouquet-structure ~
    ( fixed-map-family-of-maps-fixed-map-tr-bouquet-structure) ∘
    ( ev-flattening-bouquet-structure s Q Z)
  htpy-ev-vertex-edge-total-space-family-bouquet-structure k =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ a →
          eq-htpy
            ( λ i →
              ( ap-concat k
                ( eq-pair-Σ (loop-bouquet-structure s a) refl)
                ( ap (pair (base-bouquet-structure s)) (H a i))) ∙
              ( ap
                ( ap k (eq-pair-Σ (loop-bouquet-structure s a) refl) ∙_)
                ( inv
                  ( ap-comp k (pair (base-bouquet-structure s)) (H a i)))))))

  abstract
    is-equiv-ev-vertex-edge-total-space-family-bouquet-structure :
      universal-property-bouquet-of-circles s →
      is-equiv ev-vertex-edge-total-space-family-bouquet-structure
    is-equiv-ev-vertex-edge-total-space-family-bouquet-structure up-s =
      is-equiv-htpy
        ( ( fixed-map-family-of-maps-fixed-map-tr-bouquet-structure) ∘
          ( ev-flattening-bouquet-structure s Q Z))
        ( htpy-ev-vertex-edge-total-space-family-bouquet-structure)
        ( is-equiv-comp
          ( fixed-map-family-of-maps-fixed-map-tr-bouquet-structure)
          ( ev-flattening-bouquet-structure s Q Z)
          ( is-equiv-ev-flattening-bouquet-structure s up-s Q Z)
          ( is-equiv-fixed-map-family-of-maps-fixed-map-tr-bouquet-structure))
```

### Charts of families over bouquets of circles defined by bouquet structures in the universe

A type family `Q` over `X` whose bouquet structure `(Q x₀ , ap Q ∘ l)` in the
universe is identified with `(F , p)` has a chart `F ≃ Q x₀` under which
transport along `l a` is the equivalence `p a`.

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {X : UU l2} (s : bouquet-structure A X)
  (Q : X → UU l3)
  where

  equiv-chart-eq-ev-bouquet-structure-UU :
    (t : bouquet-structure A (UU l3)) →
    ev-bouquet-structure s (UU l3) Q ＝ t →
    base-bouquet-structure t ≃ Q (base-bouquet-structure s)
  equiv-chart-eq-ev-bouquet-structure-UU t r = equiv-eq (inv (ap pr1 r))

  coherence-square-chart-eq-ev-bouquet-structure-UU :
    (t : bouquet-structure A (UU l3))
    (r : ev-bouquet-structure s (UU l3) Q ＝ t) (a : A) →
    coherence-square-maps
      ( map-eq (loop-bouquet-structure t a))
      ( map-equiv (equiv-chart-eq-ev-bouquet-structure-UU t r))
      ( map-equiv (equiv-chart-eq-ev-bouquet-structure-UU t r))
      ( tr Q (loop-bouquet-structure s a))
  coherence-square-chart-eq-ev-bouquet-structure-UU ._ refl a =
    htpy-eq (inv (compute-map-eq-ap (loop-bouquet-structure s a)))
```
