# Fibers of maps of sequential colimits

```agda
module synthetic-homotopy-theory.fibers-of-maps-sequential-colimits where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.fibers-of-maps
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.equivalences-sequential-diagrams
open import synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams
open import synthetic-homotopy-theory.functoriality-sequential-colimits
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.total-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a
[morphism](synthetic-homotopy-theory.morphisms-sequential-diagrams.md)
`f : A → C` of
[sequential diagrams](synthetic-homotopy-theory.sequential-diagrams.md). The
[fibers](foundation-core.fibers-of-maps.md) of the maps `fₙ` form a
[dependent sequential diagram](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
over `C`, the
{{#concept "fiber" Disambiguation="of a morphism of sequential diagrams" Agda=fiber-hom-sequential-diagram}}
of `f`.

Consider [sequential colimits](synthetic-homotopy-theory.sequential-colimits.md)
`A∞` and `C∞` of `A` and `C`, and the induced map `f∞ : A∞ → C∞`. The type
family of fibers of `f∞` carries a
[fiberwise cocone](synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams.md)
under the fiber of `f`, which sends `(a , q) : fiber fₙ c` to the element

```text
  (iₙ a , f∞ (iₙ a) ＝ iₙ (fₙ a) ＝ iₙ c)
```

of the fiber of `f∞` at `iₙ c`. Its total cocone is a sequential colimit, since
under the equivalences `Σ Cₙ (fiber fₙ) ≃ Aₙ` and `Σ C∞ (fiber f∞) ≃ A∞` it is
the cocone of `A∞`. Thus the fibers of `f∞` are the fiberwise colimit of the
fibers of the maps `fₙ` {{#cite SvDR20}}.

## Definitions

### The fiber of a morphism of sequential diagrams

```agda
module _
  {l1 l2 : Level} {A : sequential-diagram l1} {C : sequential-diagram l2}
  (f : hom-sequential-diagram A C)
  where

  fiber-hom-sequential-diagram : dependent-sequential-diagram C (l1 ⊔ l2)
  pr1 fiber-hom-sequential-diagram n = fiber (map-hom-sequential-diagram C f n)
  pr2 fiber-hom-sequential-diagram n c (a , q) =
    ( map-sequential-diagram A n a ,
      ( inv (naturality-map-hom-sequential-diagram C f n a)) ∙
      ( ap (map-sequential-diagram C n) q))

  equiv-total-sequential-diagram-fiber-hom-sequential-diagram :
    equiv-sequential-diagram
      ( total-sequential-diagram fiber-hom-sequential-diagram)
      ( A)
  pr1 equiv-total-sequential-diagram-fiber-hom-sequential-diagram n =
    equiv-total-fiber (map-hom-sequential-diagram C f n)
  pr2 equiv-total-sequential-diagram-fiber-hom-sequential-diagram n =
    refl-htpy
```

### The fiberwise cocone on the fibers of the induced map of cocones

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {Y : UU l2} {W : UU l3}
  (g : X → Y) (i : W → Y)
  where

  coherence-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram :
    {m m' : W} (r : m ＝ m') {y : Y} (δ : y ＝ i m)
    {x : Y} (γ : x ＝ y) {t : Y} (α : x ＝ t) (β : t ＝ i m') →
    α ∙ β ＝ γ ∙ (δ ∙ ap i r) →
    α ∙ (β ∙ ap i (inv r ∙ refl)) ＝ (γ ∙ refl) ∙ δ
  coherence-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
    refl refl refl α β s =
    ap (α ∙_) right-unit ∙ s

module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (g : X → Y)
  where

  eq-tr-fiber-square :
    {y y' : Y} (κ : y ＝ y') {x x' : X} (p : x ＝ x')
    (h : g x ＝ y) (h' : g x' ＝ y') →
    ap g p ∙ h' ＝ h ∙ κ →
    tr (fiber g) κ (x , h) ＝ (x' , h')
  eq-tr-fiber-square refl refl refl .refl refl = refl

  compute-ap-pr1-pr2-eq-pair-Σ-eq-tr-fiber-square :
    {y y' : Y} (κ : y ＝ y') {x x' : X} (p : x ＝ x')
    (h : g x ＝ y) (h' : g x' ＝ y')
    (s : ap g p ∙ h' ＝ h ∙ κ) →
    ap
      ( map-equiv-total-fiber g)
      ( eq-pair-Σ κ (eq-tr-fiber-square κ p h h' s)) ＝
    p
  compute-ap-pr1-pr2-eq-pair-Σ-eq-tr-fiber-square
    refl refl refl .refl refl =
    refl

module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1} {C : sequential-diagram l2}
  (f : hom-sequential-diagram A C)
  {X : UU l3} {Y : UU l4}
  (c : cocone-sequential-diagram A X) (c' : cocone-sequential-diagram C Y)
  (g : X → Y)
  (K :
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram c g)
      ( map-cocone-hom-sequential-diagram f c'))
  (let i = map-cocone-sequential-diagram c)
  (let i' = map-cocone-sequential-diagram c')
  (let H = coherence-cocone-sequential-diagram c)
  (let H' = coherence-cocone-sequential-diagram c')
  (let a = map-sequential-diagram A)
  where

  map-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram C n) →
    fiber (map-hom-sequential-diagram C f n) y → fiber g (i' n y)
  map-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram n y (x , q) =
    ( i n x , htpy-htpy-cocone-sequential-diagram K n x ∙ ap (i' n) q)

  square-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram :
    (n : ℕ) (x : family-sequential-diagram A n)
    {y : family-sequential-diagram C n}
    (q : map-hom-sequential-diagram C f n x ＝ y) →
    ( ap g (H n x)) ∙
    ( ( htpy-htpy-cocone-sequential-diagram K (succ-ℕ n) (a n x)) ∙
      ( ap
        ( i' (succ-ℕ n))
        ( ( inv (naturality-map-hom-sequential-diagram C f n x)) ∙
          ( ap (map-sequential-diagram C n) q)))) ＝
    ( htpy-htpy-cocone-sequential-diagram K n x ∙ ap (i' n) q) ∙ H' n y
  square-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram n x refl =
    coherence-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram g
      ( i' (succ-ℕ n))
      ( naturality-map-hom-sequential-diagram C f n x)
      ( H' n (map-hom-sequential-diagram C f n x))
      ( htpy-htpy-cocone-sequential-diagram K n x)
      ( ap g (H n x))
      ( htpy-htpy-cocone-sequential-diagram K (succ-ℕ n) (a n x))
      ( coherence-htpy-htpy-cocone-sequential-diagram K n x)

  fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram :
    fiberwise-cocone-dependent-sequential-diagram
      ( fiber-hom-sequential-diagram f)
      ( c')
      ( fiber g)
  pr1 fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram =
    map-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
  pr2 fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram n y (x , q) =
    eq-tr-fiber-square g
      ( H' n y)
      ( H n x)
      ( htpy-htpy-cocone-sequential-diagram K n x ∙ ap (i' n) q)
      ( ( htpy-htpy-cocone-sequential-diagram K (succ-ℕ n) (a n x)) ∙
        ( ap
          ( i' (succ-ℕ n))
          ( ( inv (naturality-map-hom-sequential-diagram C f n x)) ∙
            ( ap (map-sequential-diagram C n) q))))
      ( square-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram n x q)
```

## Properties

### The fibers of the induced map of sequential colimits are the fiberwise colimit of the fibers

```agda
  htpy-cocone-map-equiv-total-fiber-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram :
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram
          ( fiber-hom-sequential-diagram f)
          ( c')
          ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram))
        ( map-equiv-total-fiber g))
      ( map-cocone-hom-sequential-diagram
        ( hom-equiv-sequential-diagram A
          ( equiv-total-sequential-diagram-fiber-hom-sequential-diagram f))
        ( c))
  pr1
    htpy-cocone-map-equiv-total-fiber-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
    n =
    refl-htpy
  pr2
    htpy-cocone-map-equiv-total-fiber-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
    n (y , x , q) =
    ( right-unit) ∙
    ( compute-ap-pr1-pr2-eq-pair-Σ-eq-tr-fiber-square g
      ( H' n y)
      ( H n x)
      ( htpy-htpy-cocone-sequential-diagram K n x ∙ ap (i' n) q)
      ( ( htpy-htpy-cocone-sequential-diagram K (succ-ℕ n) (a n x)) ∙
        ( ap
          ( i' (succ-ℕ n))
          ( ( inv (naturality-map-hom-sequential-diagram C f n x)) ∙
            ( ap (map-sequential-diagram C n) q))))
      ( square-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram n x
        ( q))) ∙
    ( inv right-unit)

  abstract
    up-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram :
      universal-property-sequential-colimit c →
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram
          ( fiber-hom-sequential-diagram f)
          ( c')
          ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram))
    up-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
      up-c =
      universal-property-sequential-colimit-universal-property-sequential-colimit-is-equiv
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram
          ( fiber-hom-sequential-diagram f)
          ( c')
          ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram))
        ( map-cocone-hom-sequential-diagram
          ( hom-equiv-sequential-diagram A
            ( equiv-total-sequential-diagram-fiber-hom-sequential-diagram f))
          ( c))
        ( map-equiv-total-fiber g)
        ( htpy-cocone-map-equiv-total-fiber-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram)
        ( is-equiv-map-equiv-total-fiber g)
        ( up-map-cocone-equiv-sequential-diagram
          ( equiv-total-sequential-diagram-fiber-hom-sequential-diagram f)
          ( c)
          ( up-c))
```

## References

{{#bibliography}}
