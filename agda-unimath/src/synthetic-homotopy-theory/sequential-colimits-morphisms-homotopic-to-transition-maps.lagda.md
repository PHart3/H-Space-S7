# Maps of sequential colimits induced by morphisms homotopic to the transition maps

```agda
{-# OPTIONS --lossy-unification #-}

module synthetic-homotopy-theory.sequential-colimits-morphisms-homotopic-to-transition-maps where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.contractible-maps
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.propositions
open import foundation.subuniverse-of-contractible-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.coherent-families-of-cocones-under-fiber-sequential-diagrams
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.dependent-universal-property-sequential-colimits
open import synthetic-homotopy-theory.fibers-of-maps-sequential-colimits
open import synthetic-homotopy-theory.functoriality-sequential-colimits
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.shifts-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
open import synthetic-homotopy-theory.zigzags-dependent-sequential-diagrams
```

</details>

## Idea

Consider a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md) `(A , a)`
such that concatenation of loops is commutative at every point of every `Aₙ`,
and a
[morphism](synthetic-homotopy-theory.morphisms-sequential-diagrams.md) `f` from
`A` to its [shift](synthetic-homotopy-theory.shifts-sequential-diagrams.md)
`A[1]` whose components are [homotopic](foundation-core.homotopies.md) to the
transition maps,

```text
  hₙ : fₙ ~ aₙ.
```

Then the map of
[sequential colimits](synthetic-homotopy-theory.universal-property-sequential-colimits.md)
induced by `f` is an [equivalence](foundation-core.equivalences.md). No
condition is imposed on the naturality squares of `f`: the map induced by `f`
need not be homotopic to the one induced by the shift inclusion.

To prove this, we show that the [fibers](foundation-core.fibers-of-maps.md) of
the induced map are [contractible](foundation-core.contractible-types.md). The
fiber over a point `iₙ y` is the sequential colimit of the fibers

```text
  fiber fₙ y ----> fiber fₙ₊₁ (aₙ₊₁ y) ----> fiber fₙ₊₂ (aₙ₊₂ (aₙ₊₁ y)) ----> ⋯
```

by the description of the
[fibers of maps of sequential colimits](synthetic-homotopy-theory.fibers-of-maps-sequential-colimits.md).
The homotopy `hₙ` gives an identification `aₙ x ＝ y` for every `(x , q)` in
`fiber fₙ y`, so the transition map `fiber fₙ y → fiber fₙ₊₁ (aₙ₊₁ y)` factors
through the map

```text
  (fₙ₊₁ y ＝ aₙ₊₁ y) → fiber fₙ₊₁ (aₙ₊₁ y)
  r ↦ (y , r).
```

This gives a
[zigzag](synthetic-homotopy-theory.zigzags-dependent-sequential-diagrams.md)
between the diagram of fibers and the diagram of the types `fₙ₊₁ y ＝ aₙ₊₁ y`.
The maps of the latter are
[null-homotopic](foundation.null-homotopic-maps.md): the identifications `r`
and `hₙ₊₁ y` differ by a loop `l`, the naturality square of `hₙ₊₂` at `l`
conjugates `ap aₙ₊₂ l` into `ap fₙ₊₂ l`, and conjugation is trivial because
loops commute.

## Properties

### Loops that commute with a conjugating identification

```agda
module _
  {l : Level} {Y : UU l}
  where

  coherence-square-identifications-commutative-concat-loop :
    {a b : Y} (η e : a ＝ b) (α : a ＝ a) (β : b ＝ b) →
    α ∙ η ＝ η ∙ β →
    ((γ δ : a ＝ a) → γ ∙ δ ＝ δ ∙ γ) →
    α ∙ e ＝ e ∙ β
  coherence-square-identifications-commutative-concat-loop
    refl e α .(α ∙ refl) refl H =
    H α e ∙ ap (e ∙_) (inv right-unit)

module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (f g : X → Y) (H : f ~ g)
  (K : (y : Y) (γ δ : y ＝ y) → γ ∙ δ ＝ δ ∙ γ)
  where

  compute-inv-ap-concat-htpy-commutative-concat-loop :
    {w u : X} (p r : w ＝ u) (e : f u ＝ g w) →
    inv (ap f (inv p ∙ r)) ∙ (e ∙ ap g r) ＝ e ∙ ap g p
  compute-inv-ap-concat-htpy-commutative-concat-loop {u = u} refl r e =
    ( inv
      ( left-transpose-eq-concat
        ( ap f r)
        ( e)
        ( e ∙ ap g r)
        ( coherence-square-identifications-commutative-concat-loop
          ( H u)
          ( e)
          ( ap f r)
          ( ap g r)
          ( inv-nat-htpy H r)
          ( K (f u))))) ∙
    ( inv right-unit)
```

### Changing the point of a fiber

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (f : X → Y)
  where

  eq-fiber-inv-ap-concat :
    {y : Y} {x x' : X} (s : x ＝ x') (v : f x ＝ y) →
    Id {A = fiber f y} (x , v) (x' , inv (ap f s) ∙ v)
  eq-fiber-inv-ap-concat refl v = refl
```

### The zigzag between the fibers and the identifications of the components with the transition maps

```agda
module _
  {l : Level} {A : sequential-diagram l}
  (f : hom-sequential-diagram A (shift-once-sequential-diagram A))
  (h :
    (n : ℕ) →
    map-hom-sequential-diagram (shift-once-sequential-diagram A) f n ~
    map-sequential-diagram A n)
  (let a = map-sequential-diagram A)
  (let φ = map-hom-sequential-diagram (shift-once-sequential-diagram A) f)
  (let
    N =
      naturality-map-hom-sequential-diagram (shift-once-sequential-diagram A) f)
  where

  family-Id-transition-map-hom-shift-once-sequential-diagram :
    (n : ℕ) → family-sequential-diagram A (succ-ℕ n) → UU l
  family-Id-transition-map-hom-shift-once-sequential-diagram n y =
    φ (succ-ℕ n) y ＝ a (succ-ℕ n) y

  map-fiber-Id-transition-map-hom-shift-once-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A (succ-ℕ n)) →
    fiber (φ n) y →
    family-Id-transition-map-hom-shift-once-sequential-diagram n y
  map-fiber-Id-transition-map-hom-shift-once-sequential-diagram n y (x , q) =
    ( inv (ap (φ (succ-ℕ n)) (inv (h n x) ∙ q))) ∙
    ( inv (N n x) ∙ ap (a (succ-ℕ n)) q)

  map-Id-transition-map-fiber-hom-shift-once-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A (succ-ℕ n)) →
    family-Id-transition-map-hom-shift-once-sequential-diagram n y →
    fiber (φ (succ-ℕ n)) (a (succ-ℕ n) y)
  map-Id-transition-map-fiber-hom-shift-once-sequential-diagram n y r = (y , r)

  dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram :
    dependent-sequential-diagram (shift-once-sequential-diagram A) l
  pr1
    dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram =
    family-Id-transition-map-hom-shift-once-sequential-diagram
  pr2
    dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram
    n y =
    ( map-fiber-Id-transition-map-hom-shift-once-sequential-diagram
      ( succ-ℕ n)
      ( a (succ-ℕ n) y)) ∘
    ( map-Id-transition-map-fiber-hom-shift-once-sequential-diagram n y)

  zigzag-fiber-Id-transition-map-hom-shift-once-sequential-diagram :
    zigzag-dependent-sequential-diagram
      ( fiber-hom-sequential-diagram f)
      ( dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram)
  pr1 zigzag-fiber-Id-transition-map-hom-shift-once-sequential-diagram =
    map-fiber-Id-transition-map-hom-shift-once-sequential-diagram
  pr1 (pr2 zigzag-fiber-Id-transition-map-hom-shift-once-sequential-diagram) =
    map-Id-transition-map-fiber-hom-shift-once-sequential-diagram
  pr1
    ( pr2
      ( pr2 zigzag-fiber-Id-transition-map-hom-shift-once-sequential-diagram))
    n y (x , q) =
    eq-fiber-inv-ap-concat
      ( φ (succ-ℕ n))
      ( inv (h n x) ∙ q)
      ( inv (N n x) ∙ ap (a (succ-ℕ n)) q)
  pr2
    ( pr2
      ( pr2 zigzag-fiber-Id-transition-map-hom-shift-once-sequential-diagram))
    n y =
    refl-htpy
```

### The maps between the identifications of the components with the transition maps are null-homotopic

```agda
  module _
    (K :
      (n : ℕ) (x : family-sequential-diagram A n) (γ δ : x ＝ x) →
      γ ∙ δ ＝ δ ∙ γ)
    where

    is-null-homotopic-map-dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram :
      (n : ℕ) (y : family-sequential-diagram A (succ-ℕ n)) →
      is-null-homotopic-map
        ( map-dependent-sequential-diagram
          ( dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram)
          ( n)
          ( y))
    pr1
      ( is-null-homotopic-map-dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram
        n y) =
      inv (N (succ-ℕ n) y) ∙ ap (a (succ-ℕ (succ-ℕ n))) (h (succ-ℕ n) y)
    pr2
      ( is-null-homotopic-map-dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram
        n y)
      r =
      compute-inv-ap-concat-htpy-commutative-concat-loop
        ( φ (succ-ℕ (succ-ℕ n)))
        ( a (succ-ℕ (succ-ℕ n)))
        ( h (succ-ℕ (succ-ℕ n)))
        ( K (succ-ℕ (succ-ℕ (succ-ℕ n))))
        ( h (succ-ℕ n) y)
        ( r)
        ( inv (N (succ-ℕ n) y))
```

### The map of sequential colimits induced by a morphism homotopic to the transition maps is an equivalence

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (K :
    (n : ℕ) (x : family-sequential-diagram A n) (γ δ : x ＝ x) →
    γ ∙ δ ＝ δ ∙ γ)
  (f : hom-sequential-diagram A (shift-once-sequential-diagram A))
  (h :
    (n : ℕ) →
    map-hom-sequential-diagram (shift-once-sequential-diagram A) f n ~
    map-sequential-diagram A n)
  {X : UU l2} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  {Y : UU l3}
  {c' : cocone-sequential-diagram (shift-once-sequential-diagram A) Y}
  (up-c' : universal-property-sequential-colimit c')
  (g : X → Y)
  (H :
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram c g)
      ( map-cocone-hom-sequential-diagram f c'))
  where

  abstract
    is-contr-fiber-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map :
      (n : ℕ) (y : family-sequential-diagram A (succ-ℕ n)) →
      is-contr (fiber g (map-cocone-sequential-diagram c' n y))
    is-contr-fiber-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map
      n y =
      is-contr-equiv'
        ( _)
        ( equiv-fiberwise-colimit-fiberwise-cocone-dependent-sequential-diagram
          ( fiber-hom-sequential-diagram f)
          ( up-c')
          ( fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram f c c' g H)
          ( up-total-cocone-fiberwise-cocone-fiber-map-cocone-hom-sequential-diagram
            f c c' g H up-c)
          ( n)
          ( y))
        ( is-contr-standard-sequential-colimit-fiber-sequential-diagram-zigzag-is-null-homotopic-map-dependent-sequential-diagram
          ( zigzag-fiber-Id-transition-map-hom-shift-once-sequential-diagram
            f h)
          ( is-null-homotopic-map-dependent-sequential-diagram-Id-transition-map-hom-shift-once-sequential-diagram
            f h K)
          ( n)
          ( y))

    is-contr-map-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map :
      is-contr-map g
    is-contr-map-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map =
      map-inv-is-equiv
        ( dependent-universal-property-universal-property-sequential-colimit c'
          ( up-c')
          ( λ z → is-contr (fiber g z)))
        ( is-contr-fiber-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map ,
          ( λ n y → eq-is-prop is-property-is-contr))

    is-equiv-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map :
      is-equiv g
    is-equiv-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map =
      is-equiv-is-contr-map
        ( is-contr-map-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map)
```
