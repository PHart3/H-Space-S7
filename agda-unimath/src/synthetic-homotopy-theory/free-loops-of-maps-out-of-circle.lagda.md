# Free loops of maps out of the circle

```agda
module synthetic-homotopy-theory.free-loops-of-maps-out-of-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.torsorial-type-families
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.connected-double-covers-circle
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

We say that a map `f : 𝕊¹ → X` out of the
[circle](synthetic-homotopy-theory.circle.md)
{{#concept "has the free loop" Disambiguation="map out of the circle" Agda=has-free-loop-map-𝕊¹}}
`(x , l)` if there is an
[identification of free loops](synthetic-homotopy-theory.free-loops.md) from
`(f base , ap f loop)` to `(x , l)`, i.e., an identification `p : f base ＝ x`
such that the square

```text
             ap f loop
    f base ----------> f base
      |                  |
    p |                  | p
      ∨                  ∨
      x ---------------> x
               l
```

commutes. Two maps with the same free loop are
[homotopic](foundation-core.homotopies.md), and if `f` has the free loop
`(x , l)`, then `k ∘ f` has the free loop `(k x , ap k l)`.

## Definitions

```agda
module _
  {l1 : Level} {X : UU l1} (f : 𝕊¹ → X) (α : free-loop X)
  where

  has-free-loop-map-𝕊¹ : UU l1
  has-free-loop-map-𝕊¹ = Eq-free-loop (ev-free-loop free-loop-𝕊¹ X f) α
```

## Properties

### The map obtained from the universal property of the circle has the given free loop

```agda
module _
  {l1 : Level} {X : UU l1} (x : X) (l : x ＝ x)
  where

  has-free-loop-map-apply-universal-property-𝕊¹ :
    has-free-loop-map-𝕊¹ (map-apply-universal-property-𝕊¹ x l) (x , l)
  has-free-loop-map-apply-universal-property-𝕊¹ =
    pr2 (apply-universal-property-𝕊¹ x l)
```

### Free loops of composites

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (k : X → Y) (f : 𝕊¹ → X)
  {x : X} {l : x ＝ x}
  where

  has-free-loop-comp-map-𝕊¹ :
    has-free-loop-map-𝕊¹ f (x , l) →
    has-free-loop-map-𝕊¹ (k ∘ f) (k x , ap k l)
  pr1 (has-free-loop-comp-map-𝕊¹ (p , s)) = ap k p
  pr2 (has-free-loop-comp-map-𝕊¹ (p , s)) =
    map-coherence-square-ap-Id k loop-𝕊¹ p p l s
```

### Changing the free loop of a map out of the circle

```agda
module _
  {l1 : Level} {X : UU l1} (f : 𝕊¹ → X) {x : X} {l l' : x ＝ x}
  where

  has-free-loop-eq-loop-map-𝕊¹ :
    l ＝ l' → has-free-loop-map-𝕊¹ f (x , l) → has-free-loop-map-𝕊¹ f (x , l')
  pr1 (has-free-loop-eq-loop-map-𝕊¹ r E) = pr1 E
  pr2 (has-free-loop-eq-loop-map-𝕊¹ r E) = pr2 E ∙ ap (pr1 E ∙_) r

module _
  {l1 : Level} {X : UU l1} (f : 𝕊¹ → X) {x y : X} {l : x ＝ x} {l' : y ＝ y}
  where

  has-free-loop-concat-map-𝕊¹ :
    has-free-loop-map-𝕊¹ f (x , l) → (q : x ＝ y) → l ∙ q ＝ q ∙ l' →
    has-free-loop-map-𝕊¹ f (y , l')
  pr1 (has-free-loop-concat-map-𝕊¹ (p , s) q t) = p ∙ q
  pr2 (has-free-loop-concat-map-𝕊¹ (p , s) q t) =
    vertical-concat-coherence-square-Id _ p p l q q l' s t
```

### Maps out of the circle with the same free loop are homotopic

```agda
module _
  {l1 : Level} {X : UU l1} (f g : 𝕊¹ → X) (α : free-loop X)
  (E : has-free-loop-map-𝕊¹ f α) (E' : has-free-loop-map-𝕊¹ g α)
  where

  Eq-free-loop-has-free-loop-map-𝕊¹ :
    Eq-free-loop
      ( ev-free-loop free-loop-𝕊¹ X f)
      ( ev-free-loop free-loop-𝕊¹ X g)
  pr1 Eq-free-loop-has-free-loop-map-𝕊¹ = pr1 E ∙ inv (pr1 E')
  pr2 Eq-free-loop-has-free-loop-map-𝕊¹ =
    concat-inv-coherence-square-Id
      ( ap f loop-𝕊¹)
      ( ap g loop-𝕊¹)
      ( pr1 E)
      ( pr1 E')
      ( loop-free-loop α)
      ( pr2 E)
      ( pr2 E')

  htpy-has-free-loop-map-𝕊¹ : f ~ g
  htpy-has-free-loop-map-𝕊¹ =
    map-inv-equiv
      ( equiv-Eq-free-loop-htpy-𝕊¹ f g)
      ( Eq-free-loop-has-free-loop-map-𝕊¹)

  compute-base-htpy-has-free-loop-map-𝕊¹ :
    htpy-has-free-loop-map-𝕊¹ base-𝕊¹ ＝ pr1 E ∙ inv (pr1 E')
  compute-base-htpy-has-free-loop-map-𝕊¹ =
    ap
      ( pr1)
      ( is-section-map-inv-equiv
        ( equiv-Eq-free-loop-htpy-𝕊¹ f g)
        ( Eq-free-loop-has-free-loop-map-𝕊¹))
```

### Null-homotopies of maps out of the circle

A map `f : 𝕊¹ → X` with the free loop `(x , l)` is
[null-homotopic](foundation.null-homotopic-maps.md) if and only if `l ＝ refl`.
More precisely, the type of null-homotopies of `f` is equivalent to the type of
identifications `l ＝ refl`.

```agda
module _
  {l1 : Level} {X : UU l1}
  where

  equiv-eq-refl-coherence-square-Id :
    {x y : X} (p : y ＝ x) (L : y ＝ y) (l : x ＝ x) → L ∙ p ＝ p ∙ l →
    (L ＝ refl) ≃ (l ＝ refl)
  equiv-eq-refl-coherence-square-Id refl L l s =
    equiv-concat (inv s ∙ right-unit) refl

module _
  {l1 : Level} {X : UU l1} (f : 𝕊¹ → X)
  where

  equiv-eq-refl-ap-loop-is-null-homotopic-map-𝕊¹ :
    is-null-homotopic-map f ≃ (ap f loop-𝕊¹ ＝ refl)
  equiv-eq-refl-ap-loop-is-null-homotopic-map-𝕊¹ =
    ( equiv-concat'
      ( ap f loop-𝕊¹)
      ( ap-const (f base-𝕊¹) loop-𝕊¹)) ∘e
    ( equiv-concat
      ( inv right-unit)
      ( ap (λ _ → f base-𝕊¹) loop-𝕊¹)) ∘e
    ( left-unit-law-Σ-is-contr
      ( is-torsorial-Id (f base-𝕊¹))
      ( f base-𝕊¹ , refl)) ∘e
    ( inv-associative-Σ) ∘e
    ( equiv-tot (λ z → equiv-Eq-free-loop-htpy-𝕊¹ f (λ _ → z)))

  equiv-eq-refl-is-null-homotopic-has-free-loop-map-𝕊¹ :
    {x : X} {l : x ＝ x} → has-free-loop-map-𝕊¹ f (x , l) →
    is-null-homotopic-map f ≃ (l ＝ refl)
  equiv-eq-refl-is-null-homotopic-has-free-loop-map-𝕊¹ {x} {l} (p , s) =
    ( equiv-eq-refl-coherence-square-Id p (ap f loop-𝕊¹) l s) ∘e
    ( equiv-eq-refl-ap-loop-is-null-homotopic-map-𝕊¹)
```
