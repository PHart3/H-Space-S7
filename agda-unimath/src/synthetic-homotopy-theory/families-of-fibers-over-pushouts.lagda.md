# Families of fibers over pushouts

```agda
module synthetic-homotopy-theory.families-of-fibers-over-pushouts where
```

<details><summary>Imports</summary>

```agda
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.families-of-equivalences
open import foundation.fibers-of-maps
open import foundation.functoriality-fibers-of-maps
open import foundation.identity-types
open import foundation.span-diagrams
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.equifibered-span-diagrams
open import synthetic-homotopy-theory.equivalences-equifibered-span-diagrams
open import synthetic-homotopy-theory.flattening-lemma-pushouts
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a morphism of spans

```text
         f'       g'
    A' <---- S' ----> B'
    |        |        |
 hA |        | hS     | hB
    ∨        ∨        ∨
    A <----- S -----> B
         f        g
```

such that the induced maps from the [fibers](foundation-core.fibers-of-maps.md)
of `hS` to the fibers of `hA` and to the fibers of `hB` are
[equivalences](foundation-core.equivalences.md), i.e., such that both squares
are [pullbacks](foundation-core.pullbacks.md). Then the fibers of the three
vertical maps form an
[equifibered span diagram](synthetic-homotopy-theory.equifibered-span-diagrams.md)
over the bottom span. If `X` is a
[pushout](synthetic-homotopy-theory.universal-property-pushouts.md) of the
bottom span and `Q` is a type family over `X` whose equifibered span diagram is
equivalent to the equifibered span diagram of fibers, then the total space of
`Q` is a pushout of the top span by the
[flattening lemma](synthetic-homotopy-theory.flattening-lemma-pushouts.md).

## Definitions

### The equifibered span diagram of fibers of a cartesian morphism of spans

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level}
  {S : UU l1} {A : UU l2} {B : UU l3}
  {S' : UU l4} {A' : UU l5} {B' : UU l6}
  (f : S → A) (g : S → B) (f' : S' → A') (g' : S' → B')
  (hS : S' → S) (hA : A' → A) (hB : B' → B)
  (L : coherence-square-maps f' hS hA f)
  (R : coherence-square-maps g' hS hB g)
  (is-equiv-L :
    is-fiberwise-equiv (map-fiber-vertical-map-cone f hA (hS , f' , L)))
  (is-equiv-R :
    is-fiberwise-equiv (map-fiber-vertical-map-cone g hB (hS , g' , R)))
  where

  equifibered-span-diagram-fiber-hom-span :
    equifibered-span-diagram
      ( make-span-diagram f g)
      ( l2 ⊔ l5)
      ( l3 ⊔ l6)
      ( l1 ⊔ l4)
  equifibered-span-diagram-fiber-hom-span =
    ( fiber hA ,
      fiber hB ,
      fiber hS ,
      ( λ s →
        ( map-fiber-vertical-map-cone f hA (hS , f' , L) s , is-equiv-L s)) ,
      ( λ s →
        ( map-fiber-vertical-map-cone g hB (hS , g' , R) s , is-equiv-R s)))
```

### The morphism from the top span to the flattening of the equifibered span diagram of fibers

```agda
  coherence-square-vertical-map-span-flattening-fiber-hom-span :
    coherence-square-maps
      ( map-inv-equiv-total-fiber hS)
      ( f')
      ( vertical-map-span-flattening-equifibered-span-diagram
        ( equifibered-span-diagram-fiber-hom-span))
      ( map-inv-equiv-total-fiber hA)
  coherence-square-vertical-map-span-flattening-fiber-hom-span s =
    is-retraction-map-inv-equiv-total-fiber hA
      ( vertical-map-span-flattening-equifibered-span-diagram
        ( equifibered-span-diagram-fiber-hom-span)
        ( map-inv-equiv-total-fiber hS s))

  coherence-square-horizontal-map-span-flattening-fiber-hom-span :
    coherence-square-maps
      ( g')
      ( map-inv-equiv-total-fiber hS)
      ( map-inv-equiv-total-fiber hB)
      ( horizontal-map-span-flattening-equifibered-span-diagram
        ( equifibered-span-diagram-fiber-hom-span))
  coherence-square-horizontal-map-span-flattening-fiber-hom-span s =
    inv
      ( is-retraction-map-inv-equiv-total-fiber hB
        ( horizontal-map-span-flattening-equifibered-span-diagram
          ( equifibered-span-diagram-fiber-hom-span)
          ( map-inv-equiv-total-fiber hS s)))
```

## Properties

### The total space of a family of fibers over a pushout is a pushout

```agda
  module _
    {l7 l8 : Level} {X : UU l7} (c : cocone f g X)
    (up-c : universal-property-pushout f g c)
    (Q : X → UU l8)
    (e :
      equiv-equifibered-span-diagram
        ( equifibered-span-diagram-fiber-hom-span)
        ( equifibered-span-diagram-family-cocone-span-diagram c Q))
    where

    cocone-total-space-family-fiber-hom-span : cocone f' g' (Σ X Q)
    cocone-total-space-family-fiber-hom-span =
      comp-cocone-hom-span
        ( vertical-map-span-flattening-equifibered-span-diagram
          ( equifibered-span-diagram-fiber-hom-span))
        ( horizontal-map-span-flattening-equifibered-span-diagram
          ( equifibered-span-diagram-fiber-hom-span))
        ( f')
        ( g')
        ( map-inv-equiv-total-fiber hA)
        ( map-inv-equiv-total-fiber hB)
        ( map-inv-equiv-total-fiber hS)
        ( cocone-flattening-equifibered-span-diagram f g c
          ( equifibered-span-diagram-fiber-hom-span)
          ( Q)
          ( e))
        ( coherence-square-vertical-map-span-flattening-fiber-hom-span)
        ( coherence-square-horizontal-map-span-flattening-fiber-hom-span)

    abstract
      universal-property-pushout-total-space-family-fiber-hom-span :
        universal-property-pushout f' g'
          ( cocone-total-space-family-fiber-hom-span)
      universal-property-pushout-total-space-family-fiber-hom-span =
        universal-property-pushout-extended-by-equivalences
          ( vertical-map-span-flattening-equifibered-span-diagram
            ( equifibered-span-diagram-fiber-hom-span))
          ( horizontal-map-span-flattening-equifibered-span-diagram
            ( equifibered-span-diagram-fiber-hom-span))
          ( f')
          ( g')
          ( map-inv-equiv-total-fiber hA)
          ( map-inv-equiv-total-fiber hB)
          ( map-inv-equiv-total-fiber hS)
          ( cocone-flattening-equifibered-span-diagram f g c
            ( equifibered-span-diagram-fiber-hom-span)
            ( Q)
            ( e))
          ( flattening-lemma-equifibered-span-diagram f g c
            ( equifibered-span-diagram-fiber-hom-span)
            ( Q)
            ( e)
            ( up-c))
          ( coherence-square-vertical-map-span-flattening-fiber-hom-span)
          ( coherence-square-horizontal-map-span-flattening-fiber-hom-span)
          ( is-equiv-map-inv-equiv-total-fiber hA)
          ( is-equiv-map-inv-equiv-total-fiber hB)
          ( is-equiv-map-inv-equiv-total-fiber hS)
```

## See also

- [Mather's second cube theorem](synthetic-homotopy-theory.mathers-second-cube-theorem.md)
  is the statement that a base change of a pushout square is a pushout square.
