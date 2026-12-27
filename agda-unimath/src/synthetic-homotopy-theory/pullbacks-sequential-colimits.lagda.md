# Pullbacks of sequential colimits

```agda
module synthetic-homotopy-theory.pullbacks-sequential-colimits where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.identity-types
open import foundation.standard-pullbacks
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.universal-property-fiber-products
open import foundation.universe-levels

open import synthetic-homotopy-theory.base-change-fiberwise-colimits-total-sequential-diagrams
open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.equivalences-sequential-diagrams
open import synthetic-homotopy-theory.fibers-of-maps-sequential-colimits
open import synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams
open import synthetic-homotopy-theory.functoriality-sequential-colimits
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.total-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider [morphisms](synthetic-homotopy-theory.morphisms-sequential-diagrams.md)
`f : A → C` and `g : B → C` of
[sequential diagrams](synthetic-homotopy-theory.sequential-diagrams.md). The
[standard pullbacks](foundation.standard-pullbacks.md) `Aₙ ×_{Cₙ} Bₙ` of the
maps `fₙ` and `gₙ` form a sequential diagram, the
{{#concept "standard pullback" Disambiguation="of morphisms of sequential diagrams" Agda=standard-pullback-hom-sequential-diagram}}
of `f` and `g`.

Consider [sequential colimits](synthetic-homotopy-theory.sequential-colimits.md)
`A∞`, `B∞` and `C∞` of `A`, `B` and `C` with inclusions `iₙ`, and maps
`f∞ : A∞ → C∞` and `g∞ : B∞ → C∞` equipped with
[homotopies of cocones](synthetic-homotopy-theory.cocones-under-sequential-diagrams.md)
`K : f∞ ∘ iₙ ~ iₙ ∘ fₙ` and `K' : g∞ ∘ iₙ ~ iₙ ∘ gₙ`. Then the standard pullback
`A∞ ×_{C∞} B∞` carries a
[cocone](synthetic-homotopy-theory.cocones-under-sequential-diagrams.md) under
the standard pullback of `f` and `g`, which sends `(x , y , p)` to

```text
  (iₙ x , iₙ y , f∞ (iₙ x) ＝ iₙ (fₙ x) ＝ iₙ (gₙ y) ＝ g∞ (iₙ y)).
```

We show that this cocone is a sequential colimit: sequential colimits commute
with pullbacks.

The standard pullback of `fₙ` and `gₙ` is the type of triples `(c , u , v)`
consisting of `c : Cₙ` and elements `u` and `v` of the
[fibers](foundation-core.fibers-of-maps.md) of `fₙ` and `gₙ` at `c`. Thus the
standard pullback of `f` and `g` is the total sequential diagram of the
[base change](synthetic-homotopy-theory.base-change-fiberwise-colimits-total-sequential-diagrams.md)
of the fiber of `g` along the total sequential diagram of the fiber of `f`.
Since
[the fibers of `f∞` and `g∞` are the fiberwise colimits of the fibers of `f` and `g`](synthetic-homotopy-theory.fibers-of-maps-sequential-colimits.md),
and fiberwise colimits are stable under base change along total sequential
diagrams, the type of triples `(z , u , v)` consisting of `z : C∞` and elements
`u` and `v` of the fibers of `f∞` and `g∞` at `z` is the sequential colimit of
the standard pullback of `f` and `g`.

## Definitions

### The standard pullback of morphisms of sequential diagrams

```agda
module _
  {l1 l2 l3 : Level}
  {A : sequential-diagram l1} {B : sequential-diagram l2}
  {C : sequential-diagram l3}
  (f : hom-sequential-diagram A C) (g : hom-sequential-diagram B C)
  where

  family-standard-pullback-hom-sequential-diagram : ℕ → UU (l1 ⊔ l2 ⊔ l3)
  family-standard-pullback-hom-sequential-diagram n =
    standard-pullback
      ( map-hom-sequential-diagram C f n)
      ( map-hom-sequential-diagram C g n)

  map-standard-pullback-hom-sequential-diagram :
    (n : ℕ) →
    family-standard-pullback-hom-sequential-diagram n →
    family-standard-pullback-hom-sequential-diagram (succ-ℕ n)
  map-standard-pullback-hom-sequential-diagram n (x , y , p) =
    ( map-sequential-diagram A n x ,
      map-sequential-diagram B n y ,
      ( ( inv (naturality-map-hom-sequential-diagram C f n x)) ∙
        ( ap (map-sequential-diagram C n) p)) ∙
      ( naturality-map-hom-sequential-diagram C g n y))

  standard-pullback-hom-sequential-diagram : sequential-diagram (l1 ⊔ l2 ⊔ l3)
  pr1 standard-pullback-hom-sequential-diagram =
    family-standard-pullback-hom-sequential-diagram
  pr2 standard-pullback-hom-sequential-diagram =
    map-standard-pullback-hom-sequential-diagram
```

### Standard pullbacks as iterated total spaces of fibers

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {X : UU l3}
  (f : A → X) (g : B → X)
  where

  map-total-fiber-total-fiber-standard-pullback :
    standard-pullback f g → Σ (Σ X (fiber f)) (fiber g ∘ pr1)
  map-total-fiber-total-fiber-standard-pullback =
    map-inv-associative-Σ ∘ inv-gap-total-product-fibers f g

  abstract
    is-equiv-map-total-fiber-total-fiber-standard-pullback :
      is-equiv map-total-fiber-total-fiber-standard-pullback
    is-equiv-map-total-fiber-total-fiber-standard-pullback =
      is-equiv-comp
        ( map-inv-associative-Σ)
        ( inv-gap-total-product-fibers f g)
        ( is-equiv-is-invertible
          ( gap-total-product-fibers f g)
          ( is-retraction-inv-gap-total-product-fibers f g)
          ( is-section-inv-gap-total-product-fibers f g))
        ( is-equiv-map-inv-associative-Σ)

  map-standard-pullback-total-fiber-total-fiber :
    Σ (Σ X (fiber f)) (fiber g ∘ pr1) → standard-pullback f g
  map-standard-pullback-total-fiber-total-fiber =
    gap-total-product-fibers f g ∘ map-associative-Σ

  abstract
    is-equiv-map-standard-pullback-total-fiber-total-fiber :
      is-equiv map-standard-pullback-total-fiber-total-fiber
    is-equiv-map-standard-pullback-total-fiber-total-fiber =
      is-equiv-comp
        ( gap-total-product-fibers f g)
        ( map-associative-Σ)
        ( is-equiv-map-associative-Σ)
        ( is-pullback-total-product-fibers f g)

  eq-total-fiber-total-fiber-concat :
    {z : X} {x : A} {y : B} (r : z ＝ g y) (p : f x ＝ z) →
    Id
      { A = Σ (Σ X (fiber f)) (fiber g ∘ pr1)}
      ( (z , x , p) , (y , inv r ∙ refl))
      ( (g y , x , p ∙ r) , (y , refl))
  eq-total-fiber-total-fiber-concat {x = x} {y} refl p =
    ap (λ q → ((g y , x , q) , (y , refl))) (inv right-unit)

module _
  {l1 l2 l3 : Level}
  {A : sequential-diagram l1} {B : sequential-diagram l2}
  {C : sequential-diagram l3}
  (f : hom-sequential-diagram A C) (g : hom-sequential-diagram B C)
  where

  equiv-total-fiber-total-fiber-standard-pullback-hom-sequential-diagram :
    equiv-sequential-diagram
      ( standard-pullback-hom-sequential-diagram {A = A} {B} {C} f g)
      ( total-sequential-diagram
        ( base-change-total-dependent-sequential-diagram
          ( fiber-hom-sequential-diagram f)
          ( fiber-hom-sequential-diagram g)))
  pr1 equiv-total-fiber-total-fiber-standard-pullback-hom-sequential-diagram n =
    ( map-total-fiber-total-fiber-standard-pullback
        ( map-hom-sequential-diagram C f n)
        ( map-hom-sequential-diagram C g n) ,
      is-equiv-map-total-fiber-total-fiber-standard-pullback
        ( map-hom-sequential-diagram C f n)
        ( map-hom-sequential-diagram C g n))
  pr2 equiv-total-fiber-total-fiber-standard-pullback-hom-sequential-diagram
    n (x , y , p) =
    eq-total-fiber-total-fiber-concat
      ( map-hom-sequential-diagram C f (succ-ℕ n))
      ( map-hom-sequential-diagram C g (succ-ℕ n))
      ( naturality-map-hom-sequential-diagram C g n y)
      ( ( inv (naturality-map-hom-sequential-diagram C f n x)) ∙
        ( ap (map-sequential-diagram C n) p))
```

### The cocone on the standard pullback of the induced maps of cocones

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level}
  {A : sequential-diagram l1} {B : sequential-diagram l2}
  {C : sequential-diagram l3}
  (f : hom-sequential-diagram A C) (g : hom-sequential-diagram B C)
  {X : UU l4} {Y : UU l5} {Z : UU l6}
  (c : cocone-sequential-diagram A X) (c' : cocone-sequential-diagram B Y)
  (c'' : cocone-sequential-diagram C Z)
  (f∞ : X → Z) (g∞ : Y → Z)
  (K :
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram c f∞)
      ( map-cocone-hom-sequential-diagram f c''))
  (K' :
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram c' g∞)
      ( map-cocone-hom-sequential-diagram g c''))
  where

  cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram :
    cocone-sequential-diagram
      ( total-sequential-diagram
        ( base-change-total-dependent-sequential-diagram
          ( fiber-hom-sequential-diagram f)
          ( fiber-hom-sequential-diagram g)))
      ( Σ (Σ Z (fiber f∞)) (fiber g∞ ∘ pr1))
  cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram =
    total-cocone-fiberwise-cocone-dependent-sequential-diagram
      ( base-change-total-dependent-sequential-diagram
        ( fiber-hom-sequential-diagram f)
        ( fiber-hom-sequential-diagram g))
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram
        ( fiber-hom-sequential-diagram f)
        ( c'')
        ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram f c c'' f∞
          ( K)))
      ( base-change-total-fiberwise-cocone-dependent-sequential-diagram
        ( fiber-hom-sequential-diagram f)
        ( fiber-hom-sequential-diagram g)
        ( c'')
        ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram f c c'' f∞ K)
        ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram g c' c'' g∞
          ( K')))

  cocone-standard-pullback-map-cocone-hom-sequential-diagram :
    cocone-sequential-diagram
      ( standard-pullback-hom-sequential-diagram {A = A} {B} {C} f g)
      ( standard-pullback f∞ g∞)
  cocone-standard-pullback-map-cocone-hom-sequential-diagram =
    cocone-map-sequential-diagram
      ( map-cocone-hom-sequential-diagram
        ( hom-equiv-sequential-diagram
          ( total-sequential-diagram
            ( base-change-total-dependent-sequential-diagram
              ( fiber-hom-sequential-diagram f)
              ( fiber-hom-sequential-diagram g)))
          ( equiv-total-fiber-total-fiber-standard-pullback-hom-sequential-diagram
            ( f)
            ( g)))
        ( cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram))
      ( map-standard-pullback-total-fiber-total-fiber f∞ g∞)
```

## Properties

### Sequential colimits commute with pullbacks

```agda
  abstract
    up-cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram :
      universal-property-sequential-colimit c →
      universal-property-sequential-colimit c' →
      universal-property-sequential-colimit c'' →
      universal-property-sequential-colimit
        ( cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram)
    up-cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram
      up-c up-c' up-c'' =
      up-total-cocone-base-change-total-fiberwise-cocone-dependent-sequential-diagram
        ( fiber-hom-sequential-diagram f)
        ( fiber-hom-sequential-diagram g)
        ( up-c'')
        ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram f c c'' f∞ K)
        ( up-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
          f c c'' f∞ K up-c)
        ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram g c' c'' g∞
          ( K'))
        ( up-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
          g c' c'' g∞ K' up-c')

    up-cocone-standard-pullback-map-cocone-hom-sequential-diagram :
      universal-property-sequential-colimit c →
      universal-property-sequential-colimit c' →
      universal-property-sequential-colimit c'' →
      universal-property-sequential-colimit
        ( cocone-standard-pullback-map-cocone-hom-sequential-diagram)
    up-cocone-standard-pullback-map-cocone-hom-sequential-diagram
      up-c up-c' up-c'' =
      universal-property-sequential-colimit-is-equiv-universal-property-sequential-colimit
        ( map-cocone-hom-sequential-diagram
          ( hom-equiv-sequential-diagram
            ( total-sequential-diagram
              ( base-change-total-dependent-sequential-diagram
                ( fiber-hom-sequential-diagram f)
                ( fiber-hom-sequential-diagram g)))
            ( equiv-total-fiber-total-fiber-standard-pullback-hom-sequential-diagram
              ( f)
              ( g)))
          ( cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram))
        ( cocone-standard-pullback-map-cocone-hom-sequential-diagram)
        ( map-standard-pullback-total-fiber-total-fiber f∞ g∞)
        ( refl-htpy-cocone-sequential-diagram
          ( standard-pullback-hom-sequential-diagram {A = A} {B} {C} f g)
          ( cocone-standard-pullback-map-cocone-hom-sequential-diagram))
        ( up-map-cocone-equiv-sequential-diagram
          ( equiv-total-fiber-total-fiber-standard-pullback-hom-sequential-diagram
            ( f)
            ( g))
          ( cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram)
          ( up-cocone-total-fiber-total-fiber-map-cocone-hom-sequential-diagram
            ( up-c)
            ( up-c')
            ( up-c'')))
        ( is-equiv-map-standard-pullback-total-fiber-total-fiber f∞ g∞)
```
