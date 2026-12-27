# Cartesian pairs of endomaps

```agda
module foundation.cartesian-pairs-of-endomaps where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cones-over-cospan-diagrams
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.standard-pullbacks
open import foundation.universe-levels

open import foundation-core.cartesian-product-types
open import foundation-core.function-types
open import foundation-core.homotopies
open import foundation-core.identity-types
open import foundation-core.pullbacks
open import foundation-core.retractions
```

</details>

## Idea

A pair of endomaps `f g : X → X` is
{{#concept "cartesian" Disambiguation="pair of endomaps" Agda=is-cartesian-pair-endomaps}}
if there is a [homotopy](foundation-core.homotopies.md) `H : f ∘ g ~ g ∘ f` for
which the square

```text
        f
    X -----> X
    |        |
  g |        | g
    ∨        ∨
    X -----> X
        f
```

is a [pullback](foundation-core.pullbacks.md). Cartesian pairs are closed under
composition in either variable, by the pasting property of pullbacks.

Suppose that `(f , g)` is a cartesian pair and that `r` is a
[retraction](foundation-core.retractions.md) of the map `w ↦ (g w , f w)`. Then
the map

```text
  (u , v , p) ↦ r (u , v) : standard-pullback f g → X
```

is an [equivalence](foundation-core.equivalences.md), because it is a
retraction of the gap map. Such retractions are also closed under composition
in either variable. A cartesian pair with such a retraction is called a
{{#concept "retractive cartesian pair" Disambiguation="of endomaps" Agda=retractive-cartesian-pair-endomaps}}.

## Definitions

### Cartesian pairs of endomaps

```agda
module _
  {l : Level} {X : UU l} (f g : X → X)
  where

  is-cartesian-pair-endomaps : UU l
  is-cartesian-pair-endomaps =
    Σ (f ∘ g ~ g ∘ f) (λ H → is-pullback f g (g , f , H))

  coherence-is-cartesian-pair-endomaps :
    is-cartesian-pair-endomaps → f ∘ g ~ g ∘ f
  coherence-is-cartesian-pair-endomaps = pr1
```

### The pairing of two endomaps

```agda
module _
  {l : Level} {X : UU l} (f g : X → X)
  where

  map-pair-endomaps : X → X × X
  map-pair-endomaps w = (g w , f w)
```

### Retractive cartesian pairs of endomaps

```agda
module _
  {l : Level} {X : UU l} (f g : X → X)
  where

  retractive-cartesian-pair-endomaps : UU l
  retractive-cartesian-pair-endomaps =
    is-cartesian-pair-endomaps f g × retraction (map-pair-endomaps f g)
```

## Properties

### Retractions of the pairing of a cartesian pair induce equivalences on the standard pullback

```agda
module _
  {l : Level} {X : UU l} (f g : X → X)
  (r : retraction (map-pair-endomaps f g))
  where

  map-standard-pullback-retraction-map-pair-endomaps :
    standard-pullback f g → X
  map-standard-pullback-retraction-map-pair-endomaps (u , v , p) =
    map-retraction (map-pair-endomaps f g) r (u , v)

  is-equiv-map-standard-pullback-retraction-map-pair-endomaps :
    is-cartesian-pair-endomaps f g →
    is-equiv map-standard-pullback-retraction-map-pair-endomaps
  is-equiv-map-standard-pullback-retraction-map-pair-endomaps (H , K) =
    is-equiv-left-factor
      ( map-standard-pullback-retraction-map-pair-endomaps)
      ( gap f g (g , f , H))
      ( is-equiv-htpy id
        ( is-retraction-map-retraction (map-pair-endomaps f g) r)
        ( is-equiv-id))
      ( K)
```

### Cartesian pairs of endomaps are symmetric

```agda
module _
  {l : Level} {X : UU l} (f g : X → X)
  where

  is-cartesian-pair-endomaps-swap :
    is-cartesian-pair-endomaps f g → is-cartesian-pair-endomaps g f
  pr1 (is-cartesian-pair-endomaps-swap (H , K)) = inv-htpy H
  pr2 (is-cartesian-pair-endomaps-swap (H , K)) =
    is-pullback-swap-cone f g (g , f , H) K

  retraction-map-pair-endomaps-swap :
    retraction (map-pair-endomaps f g) → retraction (map-pair-endomaps g f)
  pr1 (retraction-map-pair-endomaps-swap (r , K)) (u , v) = r (v , u)
  pr2 (retraction-map-pair-endomaps-swap (r , K)) = K
```

### Every endomap forms a cartesian pair with the identity map

```agda
module _
  {l : Level} {X : UU l} (f : X → X)
  where

  is-cartesian-pair-endomaps-id : is-cartesian-pair-endomaps f id
  pr1 is-cartesian-pair-endomaps-id = refl-htpy
  pr2 is-cartesian-pair-endomaps-id =
    is-pullback-is-equiv-vertical-maps f id
      ( id , f , refl-htpy)
      ( is-equiv-id)
      ( is-equiv-id)

  retraction-map-pair-endomaps-id : retraction (map-pair-endomaps f id)
  pr1 retraction-map-pair-endomaps-id = pr1
  pr2 retraction-map-pair-endomaps-id = refl-htpy
```

### Cartesian pairs of endomaps are closed under composition

```agda
module _
  {l : Level} {X : UU l} (f g h : X → X)
  where

  is-cartesian-pair-endomaps-comp :
    is-cartesian-pair-endomaps f g → is-cartesian-pair-endomaps f h →
    is-cartesian-pair-endomaps f (g ∘ h)
  pr1 (is-cartesian-pair-endomaps-comp (H , K) (H' , K')) =
    coherence-square-cone f
      ( g ∘ h)
      ( pasting-vertical-cone f g h (g , f , H) (h , f , H'))
  pr2 (is-cartesian-pair-endomaps-comp (H , K) (H' , K')) =
    is-pullback-rectangle-is-pullback-top-square f g h
      ( g , f , H)
      ( h , f , H')
      ( K)
      ( K')

  retraction-map-pair-endomaps-comp :
    f ∘ h ~ h ∘ f →
    retraction (map-pair-endomaps f g) → retraction (map-pair-endomaps f h) →
    retraction (map-pair-endomaps f (g ∘ h))
  pr1 (retraction-map-pair-endomaps-comp H' (r , K) (r' , K')) (u , v) =
    r' (r (u , h v) , v)
  pr2 (retraction-map-pair-endomaps-comp H' (r , K) (r' , K')) w =
    ( ap
      ( λ t → r' (t , f w))
      ( ( ap (λ t → r (g (h w) , t)) (inv (H' w))) ∙ (K (h w)))) ∙
    ( K' w)
```

### Retractive cartesian pairs of endomaps are closed under swapping, identity maps and composition

```agda
module _
  {l : Level} {X : UU l}
  where

  retractive-cartesian-pair-endomaps-swap :
    (f g : X → X) →
    retractive-cartesian-pair-endomaps f g →
    retractive-cartesian-pair-endomaps g f
  pr1 (retractive-cartesian-pair-endomaps-swap f g (K , r)) =
    is-cartesian-pair-endomaps-swap f g K
  pr2 (retractive-cartesian-pair-endomaps-swap f g (K , r)) =
    retraction-map-pair-endomaps-swap f g r

  retractive-cartesian-pair-endomaps-id :
    (f : X → X) → retractive-cartesian-pair-endomaps f id
  pr1 (retractive-cartesian-pair-endomaps-id f) =
    is-cartesian-pair-endomaps-id f
  pr2 (retractive-cartesian-pair-endomaps-id f) =
    retraction-map-pair-endomaps-id f

  retractive-cartesian-pair-endomaps-comp :
    (f g h : X → X) →
    retractive-cartesian-pair-endomaps f g →
    retractive-cartesian-pair-endomaps f h →
    retractive-cartesian-pair-endomaps f (g ∘ h)
  pr1 (retractive-cartesian-pair-endomaps-comp f g h (K , r) (K' , r')) =
    is-cartesian-pair-endomaps-comp f g h K K'
  pr2 (retractive-cartesian-pair-endomaps-comp f g h (K , r) (K' , r')) =
    retraction-map-pair-endomaps-comp f g h
      ( coherence-is-cartesian-pair-endomaps f h K')
      ( r)
      ( r')
```
