# Restrictions of compatible pairs of maps

```agda
module orthogonal-factorization-systems.restrictions-of-compatible-pairs-of-maps where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cones-over-cospan-diagrams
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.injective-maps
open import foundation.postcomposition-functions
open import foundation.precomposition-functions
open import foundation.pullbacks
open import foundation.standard-pullbacks
open import foundation.universe-levels

open import orthogonal-factorization-systems.orthogonal-maps
open import orthogonal-factorization-systems.pullback-hom
open import orthogonal-factorization-systems.types-local-at-maps
```

</details>

## Idea

Consider maps `f : A → B`, `j : B → B'` and `g : X → Y`. A
{{#concept "compatible pair of maps" Agda=compatible-pair-maps}} consists of
maps `t : B' → Y` and `s : B → X` equipped with an
[identification](foundation-core.identity-types.md) `t ∘ j ＝ g ∘ s`, as in the
diagram

```text
         f         s
    A ------> B ------> X
              |         |
            j |         | g
              ∨         ∨
              B' -----> Y.
                   t
```

The
{{#concept "restriction" Disambiguation="of a compatible pair of maps" Agda=restriction-compatible-pair-maps}}
of a compatible pair `(t , s , h)` along `f` is the map `s ∘ f : A → X`. If `f`
is [orthogonal](orthogonal-factorization-systems.orthogonal-maps.md) to `g` and
`Y` is [local](orthogonal-factorization-systems.types-local-at-maps.md) at
`j ∘ f`, then restriction is an [equivalence](foundation-core.equivalences.md)
from compatible pairs to maps `A → X`.

## Definitions

### Compatible pairs of maps

```agda
module _
  {l1 l2 l3 l4 : Level} {B : UU l1} {B' : UU l2} {X : UU l3} {Y : UU l4}
  (j : B → B') (g : X → Y)
  where

  compatible-pair-maps : UU (l1 ⊔ l2 ⊔ l3 ⊔ l4)
  compatible-pair-maps = standard-pullback (precomp j Y) (postcomp B g)
```

### Restrictions of compatible pairs of maps

```agda
module _
  {l1 l2 l3 l4 l5 : Level}
  {A : UU l1} {B : UU l2} {B' : UU l3} {X : UU l4} {Y : UU l5}
  (f : A → B) (j : B → B') (g : X → Y)
  where

  restriction-compatible-pair-maps : compatible-pair-maps j g → A → X
  restriction-compatible-pair-maps c =
    horizontal-map-standard-pullback c ∘ f
```

## Properties

### Restriction of compatible pairs along a map orthogonal to `g` is an equivalence if `Y` is local at `j ∘ f`

```agda
module _
  {l1 l2 l3 l4 l5 : Level}
  {A : UU l1} {B : UU l2} {B' : UU l3} {X : UU l4} {Y : UU l5}
  (f : A → B) (j : B → B') (g : X → Y)
  where

  abstract
    is-equiv-restriction-compatible-pair-maps :
      is-orthogonal-pullback-condition f g → is-local (j ∘ f) Y →
      is-equiv (restriction-compatible-pair-maps f j g)
    is-equiv-restriction-compatible-pair-maps H K =
      is-equiv-horizontal-map-is-pullback
        ( precomp (j ∘ f) Y)
        ( postcomp A g)
        ( pasting-horizontal-cone
          ( precomp j Y)
          ( precomp f Y)
          ( postcomp A g)
          ( cone-pullback-hom f g)
          ( cone-standard-pullback (precomp j Y) (postcomp B g)))
        ( K)
        ( is-pullback-rectangle-is-pullback-left-square
          ( precomp j Y)
          ( precomp f Y)
          ( postcomp A g)
          ( cone-pullback-hom f g)
          ( cone-standard-pullback (precomp j Y) (postcomp B g))
          ( H)
          ( is-pullback-standard-pullback (precomp j Y) (postcomp B g)))
```

### Compatible pairs with homotopic restrictions have homotopic maps

```agda
module _
  {l1 l2 l3 l4 l5 : Level}
  {A : UU l1} {B : UU l2} {B' : UU l3} {X : UU l4} {Y : UU l5}
  (f : A → B) (j : B → B') (g : X → Y)
  (H : is-equiv (restriction-compatible-pair-maps f j g))
  (c c' : compatible-pair-maps j g)
  where

  abstract
    htpy-horizontal-map-htpy-restriction-compatible-pair-maps :
      restriction-compatible-pair-maps f j g c ~
      restriction-compatible-pair-maps f j g c' →
      horizontal-map-standard-pullback c ~ horizontal-map-standard-pullback c'
    htpy-horizontal-map-htpy-restriction-compatible-pair-maps K =
      htpy-eq
        ( ap
          ( horizontal-map-standard-pullback)
          ( is-injective-is-equiv H {c} {c'} (eq-htpy K)))
```
