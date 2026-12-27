# The fracture square of the telescopes of degree maps of the 3-sphere

```agda
module synthetic-homotopy-theory.fracture-square-telescopes-degree-maps-3-sphere where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.multiplication-natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-morphisms-arrows
open import foundation.cones-over-cospan-diagrams
open import foundation.dependent-pair-types
open import foundation.diagonals-of-maps
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.pullbacks
open import foundation.standard-pullbacks
open import foundation.universe-levels

open import orthogonal-factorization-systems.orthogonal-maps
open import orthogonal-factorization-systems.restrictions-of-compatible-pairs-of-maps
open import orthogonal-factorization-systems.types-local-at-maps

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.degree-maps-3-sphere
open import synthetic-homotopy-theory.functoriality-sequential-colimits
open import synthetic-homotopy-theory.pullbacks-degree-maps-3-sphere
open import synthetic-homotopy-theory.pullbacks-sequential-colimits
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.telescopes-degree-maps-3-sphere
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider the
[telescopes](synthetic-homotopy-theory.telescopes-degree-maps-3-sphere.md)
`T₂`, `T₃` and `T₆` of the degree maps of the
[3-sphere](synthetic-homotopy-theory.spheres.md), with their inclusions
`ηₘ : S³ → Tₘ`, and the maps `j₃ : T₃ → T₆` and `j₂ : T₂ → T₆` equipped with
[homotopies](foundation-core.homotopies.md) `α₃ : j₃ ∘ η₃ ~ η₆` and
`α₂ : j₂ ∘ η₂ ~ η₆`. The
{{#concept "fracture square" Disambiguation="of the telescopes of degree maps of the 3-sphere" Agda=is-pullback-cone-fracture-square-telescope-degree-map-sphere-3}}

```text
        η₂
   S³ -----> T₂
   |         |
 η₃|         | j₂
   ∨         ∨
   T₃ -----> T₆
        j₃
```

which commutes by `α₃ ∙h α₂⁻¹`, is a [pullback](foundation-core.pullbacks.md)
square.

Indeed, since
[sequential colimits commute with pullbacks](synthetic-homotopy-theory.pullbacks-sequential-colimits.md),
the standard pullback of `j₃` and `j₂` is the sequential colimit of the
[standard pullbacks](synthetic-homotopy-theory.pullbacks-degree-maps-3-sphere.md)
of the maps `deg 2ⁿ` and `deg 3ⁿ`. The maps of this sequential diagram are
[equivalences](foundation-core.equivalences.md), so its first inclusion is an
equivalence, and its first stage is the standard pullback of `deg 1` along
itself, which is equivalent to `S³` by the
[diagonal](foundation.diagonals-of-maps.md).

## Definitions

### The fracture square

```agda
cone-fracture-square-telescope-degree-map-sphere-3 :
  cone
    ( map-telescope-degree-map-sphere-3 2 3)
    ( map-telescope-degree-map-sphere-3 3 2)
    ( sphere 3)
pr1 cone-fracture-square-telescope-degree-map-sphere-3 =
  inclusion-telescope-degree-map-sphere-3 3
pr1 (pr2 cone-fracture-square-telescope-degree-map-sphere-3) =
  inclusion-telescope-degree-map-sphere-3 2
pr2 (pr2 cone-fracture-square-telescope-degree-map-sphere-3) =
  ( htpy-inclusion-map-telescope-degree-map-sphere-3 2 3) ∙h
  ( inv-htpy (htpy-inclusion-map-telescope-degree-map-sphere-3 3 2))
```

## Properties

### The fracture square is a pullback square

```agda
cocone-standard-pullback-telescope-degree-map-sphere-3 :
  cocone-sequential-diagram
    ( standard-pullback-sequential-diagram-degree-map-sphere-3)
    ( standard-pullback
      ( map-telescope-degree-map-sphere-3 2 3)
      ( map-telescope-degree-map-sphere-3 3 2))
cocone-standard-pullback-telescope-degree-map-sphere-3 =
  cocone-standard-pullback-map-cocone-hom-sequential-diagram
    ( hom-exp-degree-map-sphere-3 2 3)
    ( hom-exp-degree-map-sphere-3 3 2)
    ( cocone-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 3))
    ( cocone-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 2))
    ( cocone-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 6))
    ( map-telescope-degree-map-sphere-3 2 3)
    ( map-telescope-degree-map-sphere-3 3 2)
    ( htpy-cocone-map-hom-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 6)
      ( hom-exp-degree-map-sphere-3 2 3))
    ( htpy-cocone-map-hom-standard-sequential-colimit
      ( sequential-diagram-degree-map-sphere-3 6)
      ( hom-exp-degree-map-sphere-3 3 2))

abstract
  is-equiv-first-map-cocone-standard-pullback-telescope-degree-map-sphere-3 :
    is-equiv
      ( first-map-cocone-sequential-diagram
        ( cocone-standard-pullback-telescope-degree-map-sphere-3))
  is-equiv-first-map-cocone-standard-pullback-telescope-degree-map-sphere-3 =
    is-equiv-first-map-cocone-sequential-colimit-is-equiv
      ( up-cocone-standard-pullback-map-cocone-hom-sequential-diagram
        ( hom-exp-degree-map-sphere-3 2 3)
        ( hom-exp-degree-map-sphere-3 3 2)
        ( cocone-standard-sequential-colimit
          ( sequential-diagram-degree-map-sphere-3 3))
        ( cocone-standard-sequential-colimit
          ( sequential-diagram-degree-map-sphere-3 2))
        ( cocone-standard-sequential-colimit
          ( sequential-diagram-degree-map-sphere-3 6))
        ( map-telescope-degree-map-sphere-3 2 3)
        ( map-telescope-degree-map-sphere-3 3 2)
        ( htpy-cocone-map-hom-standard-sequential-colimit
          ( sequential-diagram-degree-map-sphere-3 6)
          ( hom-exp-degree-map-sphere-3 2 3))
        ( htpy-cocone-map-hom-standard-sequential-colimit
          ( sequential-diagram-degree-map-sphere-3 6)
          ( hom-exp-degree-map-sphere-3 3 2))
        ( up-standard-sequential-colimit)
        ( up-standard-sequential-colimit)
        ( up-standard-sequential-colimit))
      ( is-equiv-map-standard-pullback-sequential-diagram-degree-map-sphere-3)

is-equiv-diagonal-map-degree-map-sphere-3-one :
  is-equiv (diagonal-map (degree-map-sphere-3 1))
is-equiv-diagonal-map-degree-map-sphere-3-one =
  is-equiv-diagonal-map-is-emb
    ( degree-map-sphere-3 1)
    ( is-emb-is-equiv
      ( is-equiv-htpy id htpy-id-degree-map-sphere-3 is-equiv-id))

coherence-triangle-gap-fracture-square-telescope-degree-map-sphere-3 :
  {l : Level} {A : UU l} {a b c d : A}
  (k : a ＝ b) (k' : d ＝ b) (q : b ＝ c) →
  (k ∙ refl) ∙ inv (k' ∙ refl) ＝ (k ∙ q) ∙ inv (k' ∙ q)
coherence-triangle-gap-fracture-square-telescope-degree-map-sphere-3
  k k' refl =
  refl

htpy-gap-fracture-square-telescope-degree-map-sphere-3 :
  ( first-map-cocone-sequential-diagram
    ( cocone-standard-pullback-telescope-degree-map-sphere-3)) ∘
  ( diagonal-map (degree-map-sphere-3 1)) ~
  gap
    ( map-telescope-degree-map-sphere-3 2 3)
    ( map-telescope-degree-map-sphere-3 3 2)
    ( cone-fracture-square-telescope-degree-map-sphere-3)
htpy-gap-fracture-square-telescope-degree-map-sphere-3 x =
  eq-pair-eq-fiber
    ( eq-pair-eq-fiber
      ( coherence-triangle-gap-fracture-square-telescope-degree-map-sphere-3
        ( htpy-htpy-cocone-map-hom-standard-sequential-colimit
          ( sequential-diagram-degree-map-sphere-3 6)
          ( hom-exp-degree-map-sphere-3 2 3)
          ( 0)
          ( x))
        ( htpy-htpy-cocone-map-hom-standard-sequential-colimit
          ( sequential-diagram-degree-map-sphere-3 6)
          ( hom-exp-degree-map-sphere-3 3 2)
          ( 0)
          ( x))
        ( ap
          ( inclusion-telescope-degree-map-sphere-3 6)
          ( htpy-id-degree-map-sphere-3 x))))

is-pullback-cone-fracture-square-telescope-degree-map-sphere-3 :
  is-pullback
    ( map-telescope-degree-map-sphere-3 2 3)
    ( map-telescope-degree-map-sphere-3 3 2)
    ( cone-fracture-square-telescope-degree-map-sphere-3)
is-pullback-cone-fracture-square-telescope-degree-map-sphere-3 =
  is-equiv-htpy'
    ( ( first-map-cocone-sequential-diagram
        ( cocone-standard-pullback-telescope-degree-map-sphere-3)) ∘
      ( diagonal-map (degree-map-sphere-3 1)))
    ( htpy-gap-fracture-square-telescope-degree-map-sphere-3)
    ( is-equiv-comp
      ( first-map-cocone-sequential-diagram
        ( cocone-standard-pullback-telescope-degree-map-sphere-3))
      ( diagonal-map (degree-map-sphere-3 1))
      ( is-equiv-diagonal-map-degree-map-sphere-3-one)
      ( is-equiv-first-map-cocone-standard-pullback-telescope-degree-map-sphere-3))
```

### Maps at which `T₂` and `T₆` are local are orthogonal to the inclusion `S³ → T₃`

```agda
cartesian-hom-arrow-fracture-square-telescope-degree-map-sphere-3 :
  cartesian-hom-arrow
    ( inclusion-telescope-degree-map-sphere-3 3)
    ( map-telescope-degree-map-sphere-3 3 2)
pr1 cartesian-hom-arrow-fracture-square-telescope-degree-map-sphere-3 =
  ( inclusion-telescope-degree-map-sphere-3 2 ,
    map-telescope-degree-map-sphere-3 2 3 ,
    coherence-square-cone
      ( map-telescope-degree-map-sphere-3 2 3)
      ( map-telescope-degree-map-sphere-3 3 2)
      ( cone-fracture-square-telescope-degree-map-sphere-3))
pr2 cartesian-hom-arrow-fracture-square-telescope-degree-map-sphere-3 =
  is-pullback-cone-fracture-square-telescope-degree-map-sphere-3

module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (f : A → B)
  (H : is-local f (telescope-degree-map-sphere-3 2))
  (K : is-local f (telescope-degree-map-sphere-3 (3 *ℕ 2)))
  where

  is-orthogonal-pullback-condition-inclusion-telescope-degree-map-sphere-3 :
    is-orthogonal-pullback-condition f
      ( inclusion-telescope-degree-map-sphere-3 3)
  is-orthogonal-pullback-condition-inclusion-telescope-degree-map-sphere-3 =
    is-orthogonal-pullback-condition-right-base-change f
      ( map-telescope-degree-map-sphere-3 3 2)
      ( inclusion-telescope-degree-map-sphere-3 3)
      ( cartesian-hom-arrow-fracture-square-telescope-degree-map-sphere-3)
      ( is-orthogonal-pullback-condition-is-local-domain-is-local-codomain f
        ( map-telescope-degree-map-sphere-3 3 2)
        ( K)
        ( H))
```

### Restriction of compatible pairs of maps into `S³` and `T₃`

Consider maps `f : A → B` and `j : B → B'` such that `T₂` and `T₆` are local at
`f` and `T₃` is local at `j ∘ f`. Then restriction along `f` is an equivalence
from
[compatible pairs](orthogonal-factorization-systems.restrictions-of-compatible-pairs-of-maps.md)
of maps `t : B' → T₃` and `s : B → S³` to maps `A → S³`.

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {B' : UU l3}
  (f : A → B) (j : B → B')
  (H : is-local f (telescope-degree-map-sphere-3 2))
  (K : is-local f (telescope-degree-map-sphere-3 (3 *ℕ 2)))
  (L : is-local (j ∘ f) (telescope-degree-map-sphere-3 3))
  where

  is-equiv-restriction-compatible-pair-maps-inclusion-telescope-degree-map-sphere-3 :
    is-equiv
      ( restriction-compatible-pair-maps f j
        ( inclusion-telescope-degree-map-sphere-3 3))
  is-equiv-restriction-compatible-pair-maps-inclusion-telescope-degree-map-sphere-3 =
    is-equiv-restriction-compatible-pair-maps f j
      ( inclusion-telescope-degree-map-sphere-3 3)
      ( is-orthogonal-pullback-condition-inclusion-telescope-degree-map-sphere-3
        ( f)
        ( H)
        ( K))
      ( L)
```
