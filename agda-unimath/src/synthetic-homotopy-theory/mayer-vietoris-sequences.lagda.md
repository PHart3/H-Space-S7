# Mayer–Vietoris sequences

```agda
module synthetic-homotopy-theory.mayer-vietoris-sequences where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.constant-maps
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.evaluation-functions
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.precomposition-functions
open import foundation.transport-along-identifications
open import foundation.transposition-identifications-along-equivalences
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import structured-types.dependent-products-pointed-types
open import structured-types.pointed-equivalences
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.connecting-maps-loop-spaces-dependent-pair-types
open import synthetic-homotopy-theory.double-loop-spaces
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-function-types
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a [pushout](synthetic-homotopy-theory.universal-property-pushouts.md)
`X` of a span `A <- S -> B` with maps `f` and `g`, and a
[pointed type](structured-types.pointed-types.md) `Y`. A map `X → Y` is a
triple `(u , v , K)` consisting of maps `u : A → Y` and `v : B → Y` and a
[homotopy](foundation-core.homotopies.md) `K : u ∘ f ~ v ∘ g`. Thus the type
`X → Y` is the total space of the family `(u , v) ↦ u ∘ f ~ v ∘ g` over
`(A → Y) × (B → Y)`, and the fiber of this family at the pair of constant maps
is `S → Ω Y`. The
[sequence of loop spaces](synthetic-homotopy-theory.connecting-maps-loop-spaces-dependent-pair-types.md)
of this family is the
{{#concept "Mayer–Vietoris sequence" Disambiguation="of a pushout" Agda=connecting-map-Ω-mayer-vietoris}}

```text
                            d               δ
  Ω (A → Ω Y) × Ω (B → Ω Y) ---> Ω (S → Ω Y) ---> Ω (X → Y) --->
                                                              d
                           ---> Ω (A → Y) × Ω (B → Y) ---> Ω (S → Y)
```

of [loop spaces of function types](synthetic-homotopy-theory.loop-spaces-function-types.md),
where the unlabeled map restricts a loop to `A` and to `B`, the difference map
is `d (α , β) := (α ∘ f)⁻¹ ∙ (β ∘ g)`, and the connecting map `δ` is the action
on loops of the map sending `w : S → Ω Y` to the map `X → Y` given by the
triple `(const , const , w)`. All maps preserve concatenation of loops. We
show that the difference map is trivial on restrictions, that the connecting map
is trivial on differences, and that every loop that is sent to the trivial loop
is in the image of the preceding map.

## Definitions

### The family of gluing homotopies

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A : UU l2} {B : UU l3}
  (f : S → A) (g : S → B) (Y : Pointed-Type l4)
  where

  type-base-mayer-vietoris : UU (l2 ⊔ l3 ⊔ l4)
  type-base-mayer-vietoris =
    (A → type-Pointed-Type Y) × (B → type-Pointed-Type Y)

  point-base-mayer-vietoris : type-base-mayer-vietoris
  pr1 point-base-mayer-vietoris = const A (point-Pointed-Type Y)
  pr2 point-base-mayer-vietoris = const B (point-Pointed-Type Y)

  family-mayer-vietoris : type-base-mayer-vietoris → UU (l1 ⊔ l4)
  family-mayer-vietoris u = pr1 u ∘ f ~ pr2 u ∘ g

  total-mayer-vietoris : Pointed-Type (l1 ⊔ l2 ⊔ l3 ⊔ l4)
  pr1 total-mayer-vietoris = Σ type-base-mayer-vietoris family-mayer-vietoris
  pr1 (pr2 total-mayer-vietoris) = point-base-mayer-vietoris
  pr2 (pr2 total-mayer-vietoris) = refl-htpy

  pointed-map-inclusion-fiber-mayer-vietoris :
    function-Pointed-Type S (Ω Y) →∗ total-mayer-vietoris
  pr1 pointed-map-inclusion-fiber-mayer-vietoris =
    pair point-base-mayer-vietoris
  pr2 pointed-map-inclusion-fiber-mayer-vietoris = refl
```

### The difference map

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A : UU l2} {B : UU l3}
  (f : S → A) (g : S → B) (Y : Pointed-Type l4)
  where

  difference-map-Ω-mayer-vietoris :
    type-Ω (function-Pointed-Type A Y) → type-Ω (function-Pointed-Type B Y) →
    type-Ω (function-Pointed-Type S Y)
  difference-map-Ω-mayer-vietoris α β =
    inv (map-Ω-precomp-function-Pointed-Type f Y α) ∙
    map-Ω-precomp-function-Pointed-Type g Y β
```

### The map from functions out of a cocone to gluing data

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X) (Y : Pointed-Type l5)
  where

  map-total-mayer-vietoris :
    (X → type-Pointed-Type Y) →
    Σ (type-base-mayer-vietoris f g Y) (family-mayer-vietoris f g Y)
  pr1 (pr1 (map-total-mayer-vietoris h)) = h ∘ horizontal-map-cocone f g c
  pr2 (pr1 (map-total-mayer-vietoris h)) = h ∘ vertical-map-cocone f g c
  pr2 (map-total-mayer-vietoris h) = h ·l coherence-square-cocone f g c

  preserves-point-map-total-mayer-vietoris :
    map-total-mayer-vietoris (const X (point-Pointed-Type Y)) ＝
    point-Pointed-Type (total-mayer-vietoris f g Y)
  preserves-point-map-total-mayer-vietoris =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ s →
          ap-const (point-Pointed-Type Y) (coherence-square-cocone f g c s)))

  pointed-map-total-mayer-vietoris :
    function-Pointed-Type X Y →∗ total-mayer-vietoris f g Y
  pr1 pointed-map-total-mayer-vietoris = map-total-mayer-vietoris
  pr2 pointed-map-total-mayer-vietoris =
    preserves-point-map-total-mayer-vietoris

  module _
    (up-c : universal-property-pushout f g c)
    where

    is-equiv-map-total-mayer-vietoris : is-equiv map-total-mayer-vietoris
    is-equiv-map-total-mayer-vietoris =
      is-equiv-comp
        ( map-inv-associative-Σ'
          ( A → type-Pointed-Type Y)
          ( λ _ → B → type-Pointed-Type Y)
          ( λ u v → u ∘ f ~ v ∘ g))
        ( cocone-map f g c)
        ( up-c (type-Pointed-Type Y))
        ( is-equiv-map-equiv
          ( inv-associative-Σ'
            ( A → type-Pointed-Type Y)
            ( λ _ → B → type-Pointed-Type Y)
            ( λ u v → u ∘ f ~ v ∘ g)))

    pointed-equiv-total-mayer-vietoris :
      function-Pointed-Type X Y ≃∗ total-mayer-vietoris f g Y
    pr1 (pr1 pointed-equiv-total-mayer-vietoris) = map-total-mayer-vietoris
    pr2 (pr1 pointed-equiv-total-mayer-vietoris) =
      is-equiv-map-total-mayer-vietoris
    pr2 pointed-equiv-total-mayer-vietoris =
      preserves-point-map-total-mayer-vietoris
```

### The connecting map

```agda
    pointed-map-gluing-mayer-vietoris :
      function-Pointed-Type S (Ω Y) →∗ function-Pointed-Type X Y
    pointed-map-gluing-mayer-vietoris =
      ( pointed-map-inv-pointed-equiv pointed-equiv-total-mayer-vietoris) ∘∗
      ( pointed-map-inclusion-fiber-mayer-vietoris f g Y)

    map-gluing-mayer-vietoris :
      (S → type-Ω Y) → X → type-Pointed-Type Y
    map-gluing-mayer-vietoris =
      map-pointed-map pointed-map-gluing-mayer-vietoris

    connecting-map-Ω-mayer-vietoris :
      type-Ω (function-Pointed-Type S (Ω Y)) →
      type-Ω (function-Pointed-Type X Y)
    connecting-map-Ω-mayer-vietoris = map-Ω pointed-map-gluing-mayer-vietoris
```

## Properties

### Transport in the family of gluing homotopies

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A : UU l2} {B : UU l3}
  (f : S → A) (g : S → B) (Y : Pointed-Type l4)
  (let y∗ = point-Pointed-Type Y)
  where

  compute-tr-family-mayer-vietoris :
    {u : type-base-mayer-vietoris f g Y}
    (p : point-base-mayer-vietoris f g Y ＝ u) (s : S) →
    tr (family-mayer-vietoris f g Y) p refl-htpy s ＝
    inv (htpy-eq (ap pr1 p) (f s)) ∙ htpy-eq (ap pr2 p) (g s)
  compute-tr-family-mayer-vietoris refl s = refl

  compute-tr-family-mayer-vietoris-eq-pair :
    {u : A → type-Pointed-Type Y} {v : B → type-Pointed-Type Y}
    (α : const A y∗ ＝ u) (β : const B y∗ ＝ v) (s : S) →
    tr (family-mayer-vietoris f g Y) (eq-pair α β) refl-htpy s ＝
    htpy-eq
      ( inv (ap (precomp f (type-Pointed-Type Y)) α) ∙
        ap (precomp g (type-Pointed-Type Y)) β)
      ( s)
  compute-tr-family-mayer-vietoris-eq-pair refl refl s = refl

  compute-tr-family-mayer-vietoris-eq-pair-left :
    {u u' : A → type-Pointed-Type Y} {v : B → type-Pointed-Type Y}
    (α : u ＝ u') (K : u ∘ f ~ v ∘ g) (s : S) →
    tr (family-mayer-vietoris f g Y) {x = (u , v)} (eq-pair α refl) K s ＝
    inv (htpy-eq α (f s)) ∙ K s
  compute-tr-family-mayer-vietoris-eq-pair-left refl K s = refl

  compute-tr-family-mayer-vietoris-eq-pair-right :
    {u : A → type-Pointed-Type Y} {v v' : B → type-Pointed-Type Y}
    (β : v ＝ v') (K : u ∘ f ~ v ∘ g) (s : S) →
    tr (family-mayer-vietoris f g Y) {x = (u , v)} (eq-pair refl β) K s ＝
    K s ∙ htpy-eq β (g s)
  compute-tr-family-mayer-vietoris-eq-pair-right refl K s = inv right-unit

  htpy-eq-difference-map-Ω-mayer-vietoris :
    {u : A → type-Pointed-Type Y} {v : B → type-Pointed-Type Y}
    (α : const A y∗ ＝ u) (β : const B y∗ ＝ v) (s : S) →
    htpy-eq
      ( inv (ap (precomp f (type-Pointed-Type Y)) α) ∙
        ap (precomp g (type-Pointed-Type Y)) β)
      ( s) ＝
    inv (htpy-eq α (f s)) ∙ htpy-eq β (g s)
  htpy-eq-difference-map-Ω-mayer-vietoris refl refl s = refl
```

### The action on loops of the map from functions out of a cocone to gluing data

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X) (Y : Pointed-Type l5)
  (let i = horizontal-map-cocone f g c)
  (let j = vertical-map-cocone f g c)
  where

  ap-pr1-ap-map-total-mayer-vietoris :
    {h h' : X → type-Pointed-Type Y} (e : h ＝ h') →
    ap pr1 (ap (map-total-mayer-vietoris f g c Y) e) ＝
    eq-pair
      ( ap (precomp i (type-Pointed-Type Y)) e)
      ( ap (precomp j (type-Pointed-Type Y)) e)
  ap-pr1-ap-map-total-mayer-vietoris refl = refl

  compute-ap-pr1-map-Ω-pointed-map-total-mayer-vietoris :
    (e : type-Ω (function-Pointed-Type X Y)) →
    ap pr1 (map-Ω (pointed-map-total-mayer-vietoris f g c Y) e) ＝
    eq-pair
      ( map-Ω-precomp-function-Pointed-Type i Y e)
      ( map-Ω-precomp-function-Pointed-Type j Y e)
  compute-ap-pr1-map-Ω-pointed-map-total-mayer-vietoris e =
    ( ap-tr-type-Ω pr1
      ( preserves-point-map-total-mayer-vietoris f g c Y)
      ( ap (map-total-mayer-vietoris f g c Y) e)) ∙
    ( ap
      ( λ t → tr-type-Ω t (ap pr1 (ap (map-total-mayer-vietoris f g c Y) e)))
      ( ap-pr1-eq-pair-eq-fiber
        { B = family-mayer-vietoris f g Y}
        ( eq-htpy
          ( λ s →
            ap-const
              ( point-Pointed-Type Y)
              ( coherence-square-cocone f g c s))))) ∙
    ( ap-pr1-ap-map-total-mayer-vietoris e)

  compute-left-map-Ω-pointed-map-total-mayer-vietoris :
    (e : type-Ω (function-Pointed-Type X Y)) →
    ap pr1 (ap pr1 (map-Ω (pointed-map-total-mayer-vietoris f g c Y) e)) ＝
    map-Ω-precomp-function-Pointed-Type i Y e
  compute-left-map-Ω-pointed-map-total-mayer-vietoris e =
    ( ap (ap pr1) (compute-ap-pr1-map-Ω-pointed-map-total-mayer-vietoris e)) ∙
    ( ap-pr1-eq-pair _ _)

  compute-right-map-Ω-pointed-map-total-mayer-vietoris :
    (e : type-Ω (function-Pointed-Type X Y)) →
    ap pr2 (ap pr1 (map-Ω (pointed-map-total-mayer-vietoris f g c Y) e)) ＝
    map-Ω-precomp-function-Pointed-Type j Y e
  compute-right-map-Ω-pointed-map-total-mayer-vietoris e =
    ( ap (ap pr2) (compute-ap-pr1-map-Ω-pointed-map-total-mayer-vietoris e)) ∙
    ( ap-pr2-eq-pair _ _)
```

### The connecting map in terms of gluing data

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X) (Y : Pointed-Type l5)
  (up-c : universal-property-pushout f g c)
  (let i = horizontal-map-cocone f g c)
  (let j = vertical-map-cocone f g c)
  where

  is-section-map-Ω-pointed-map-inv-pointed-equiv-total-mayer-vietoris :
    (x : type-Ω (total-mayer-vietoris f g Y)) →
    map-Ω
      ( pointed-map-total-mayer-vietoris f g c Y)
      ( map-Ω
        ( pointed-map-inv-pointed-equiv
          ( pointed-equiv-total-mayer-vietoris f g c Y up-c))
        ( x)) ＝
    x
  is-section-map-Ω-pointed-map-inv-pointed-equiv-total-mayer-vietoris =
    pr1
      ( pr2
        ( pointed-section-Ω-pointed-section
          ( pointed-map-total-mayer-vietoris f g c Y)
          ( pointed-map-inv-pointed-equiv
            ( pointed-equiv-total-mayer-vietoris f g c Y up-c) ,
            is-pointed-section-pointed-map-inv-pointed-equiv
              ( pointed-equiv-total-mayer-vietoris f g c Y up-c))))

  is-equiv-map-Ω-pointed-map-total-mayer-vietoris :
    is-equiv (map-Ω (pointed-map-total-mayer-vietoris f g c Y))
  is-equiv-map-Ω-pointed-map-total-mayer-vietoris =
    is-equiv-map-equiv
      ( equiv-Ω-pointed-equiv
        ( pointed-equiv-total-mayer-vietoris f g c Y up-c))

  compute-map-Ω-pointed-map-total-connecting-map-Ω-mayer-vietoris :
    (w : type-Ω (function-Pointed-Type S (Ω Y))) →
    map-Ω
      ( pointed-map-total-mayer-vietoris f g c Y)
      ( connecting-map-Ω-mayer-vietoris f g c Y up-c w) ＝
    ap (pair (point-base-mayer-vietoris f g Y)) w
  compute-map-Ω-pointed-map-total-connecting-map-Ω-mayer-vietoris w =
    ( ap
      ( map-Ω (pointed-map-total-mayer-vietoris f g c Y))
      ( preserves-comp-map-Ω
        ( pointed-map-inv-pointed-equiv
          ( pointed-equiv-total-mayer-vietoris f g c Y up-c))
        ( pointed-map-inclusion-fiber-mayer-vietoris f g Y)
        ( w))) ∙
    ( is-section-map-Ω-pointed-map-inv-pointed-equiv-total-mayer-vietoris _)
```

### The connecting map preserves concatenation

```agda
  preserves-mul-connecting-map-Ω-mayer-vietoris :
    (w w' : type-Ω (function-Pointed-Type S (Ω Y))) →
    connecting-map-Ω-mayer-vietoris f g c Y up-c (w ∙ w') ＝
    connecting-map-Ω-mayer-vietoris f g c Y up-c w ∙
    connecting-map-Ω-mayer-vietoris f g c Y up-c w'
  preserves-mul-connecting-map-Ω-mayer-vietoris w w' =
    preserves-mul-map-Ω (pointed-map-gluing-mayer-vietoris f g c Y up-c)
```

### Loops with trivial restrictions are in the image of the connecting map

```agda
  module _
    (e : type-Ω (function-Pointed-Type X Y))
    (r : map-Ω-precomp-function-Pointed-Type i Y e ＝ refl)
    (r' : map-Ω-precomp-function-Pointed-Type j Y e ＝ refl)
    where

    is-refl-ap-pr1-map-Ω-pointed-map-total-is-refl-restriction-mayer-vietoris :
      ap pr1 (map-Ω (pointed-map-total-mayer-vietoris f g c Y) e) ＝ refl
    is-refl-ap-pr1-map-Ω-pointed-map-total-is-refl-restriction-mayer-vietoris =
      ( compute-ap-pr1-map-Ω-pointed-map-total-mayer-vietoris f g c Y e) ∙
      ( ap-binary eq-pair r r')

    loop-fiber-is-refl-restriction-mayer-vietoris :
      type-Ω (function-Pointed-Type S (Ω Y))
    loop-fiber-is-refl-restriction-mayer-vietoris =
      loop-fiber-is-refl-ap-pr1
        ( family-mayer-vietoris f g Y)
        ( point-base-mayer-vietoris f g Y)
        ( refl-htpy)
        ( map-Ω (pointed-map-total-mayer-vietoris f g c Y) e)
        ( is-refl-ap-pr1-map-Ω-pointed-map-total-is-refl-restriction-mayer-vietoris)

    compute-connecting-map-loop-fiber-is-refl-restriction-mayer-vietoris :
      connecting-map-Ω-mayer-vietoris f g c Y up-c
        ( loop-fiber-is-refl-restriction-mayer-vietoris) ＝
      e
    compute-connecting-map-loop-fiber-is-refl-restriction-mayer-vietoris =
      is-injective-is-equiv
        ( is-equiv-map-Ω-pointed-map-total-mayer-vietoris)
        ( ( compute-map-Ω-pointed-map-total-connecting-map-Ω-mayer-vietoris
            ( loop-fiber-is-refl-restriction-mayer-vietoris)) ∙
          ( compute-ap-inclusion-fiber-loop-fiber-is-refl-ap-pr1
            ( family-mayer-vietoris f g Y)
            ( point-base-mayer-vietoris f g Y)
            ( refl-htpy)
            ( map-Ω (pointed-map-total-mayer-vietoris f g c Y) e)
            ( is-refl-ap-pr1-map-Ω-pointed-map-total-is-refl-restriction-mayer-vietoris)))
```

### The difference of the restrictions of a loop is trivial

```agda
  is-refl-difference-map-restriction-Ω-mayer-vietoris :
    (e : type-Ω (function-Pointed-Type X Y)) →
    difference-map-Ω-mayer-vietoris f g Y
      ( map-Ω-precomp-function-Pointed-Type i Y e)
      ( map-Ω-precomp-function-Pointed-Type j Y e) ＝
    refl
  is-refl-difference-map-restriction-Ω-mayer-vietoris e =
    is-injective-is-equiv
      ( funext _ _)
      ( eq-htpy
        ( λ s →
          ( inv
            ( compute-tr-family-mayer-vietoris-eq-pair f g Y
              ( map-Ω-precomp-function-Pointed-Type i Y e)
              ( map-Ω-precomp-function-Pointed-Type j Y e)
              ( s))) ∙
          ( htpy-eq
            ( ( ap
                ( λ p → tr (family-mayer-vietoris f g Y) p refl-htpy)
                ( inv
                  ( compute-ap-pr1-map-Ω-pointed-map-total-mayer-vietoris
                    f g c Y e))) ∙
              ( is-point-connecting-map-ap-pr1
                ( family-mayer-vietoris f g Y)
                ( point-base-mayer-vietoris f g Y)
                ( refl-htpy)
                ( map-Ω (pointed-map-total-mayer-vietoris f g c Y) e)))
            ( s))))
```

### Pairs of loops with trivial difference are restrictions of a loop

```agda
  module _
    (α : type-Ω (function-Pointed-Type A Y))
    (β : type-Ω (function-Pointed-Type B Y))
    (r : difference-map-Ω-mayer-vietoris f g Y α β ＝ refl)
    where

    loop-total-is-refl-difference-map-Ω-mayer-vietoris :
      type-Ω (total-mayer-vietoris f g Y)
    loop-total-is-refl-difference-map-Ω-mayer-vietoris =
      eq-pair-Σ
        ( eq-pair α β)
        ( eq-htpy
          ( λ s →
            ( compute-tr-family-mayer-vietoris-eq-pair f g Y α β s) ∙
            ( htpy-eq (ap htpy-eq r) s)))

    loop-is-refl-difference-map-Ω-mayer-vietoris :
      type-Ω (function-Pointed-Type X Y)
    loop-is-refl-difference-map-Ω-mayer-vietoris =
      map-inv-is-equiv
        ( is-equiv-map-Ω-pointed-map-total-mayer-vietoris)
        ( loop-total-is-refl-difference-map-Ω-mayer-vietoris)

    compute-ap-pr1-map-Ω-loop-is-refl-difference-map-Ω-mayer-vietoris :
      ap pr1
        ( map-Ω
          ( pointed-map-total-mayer-vietoris f g c Y)
          ( loop-is-refl-difference-map-Ω-mayer-vietoris)) ＝
      eq-pair α β
    compute-ap-pr1-map-Ω-loop-is-refl-difference-map-Ω-mayer-vietoris =
      ( ap
        ( ap pr1)
        ( is-section-map-inv-is-equiv
          ( is-equiv-map-Ω-pointed-map-total-mayer-vietoris)
          ( loop-total-is-refl-difference-map-Ω-mayer-vietoris))) ∙
      ( ap-pr1-eq-pair-Σ (eq-pair α β) _)

    compute-left-restriction-loop-is-refl-difference-map-Ω-mayer-vietoris :
      map-Ω-precomp-function-Pointed-Type i Y
        ( loop-is-refl-difference-map-Ω-mayer-vietoris) ＝
      α
    compute-left-restriction-loop-is-refl-difference-map-Ω-mayer-vietoris =
      ( inv (compute-left-map-Ω-pointed-map-total-mayer-vietoris f g c Y _)) ∙
      ( ap
        ( ap pr1)
        ( compute-ap-pr1-map-Ω-loop-is-refl-difference-map-Ω-mayer-vietoris)) ∙
      ( ap-pr1-eq-pair α β)

    compute-right-restriction-loop-is-refl-difference-map-Ω-mayer-vietoris :
      map-Ω-precomp-function-Pointed-Type j Y
        ( loop-is-refl-difference-map-Ω-mayer-vietoris) ＝
      β
    compute-right-restriction-loop-is-refl-difference-map-Ω-mayer-vietoris =
      ( inv (compute-right-map-Ω-pointed-map-total-mayer-vietoris f g c Y _)) ∙
      ( ap
        ( ap pr2)
        ( compute-ap-pr1-map-Ω-loop-is-refl-difference-map-Ω-mayer-vietoris)) ∙
      ( ap-pr2-eq-pair α β)
```

### The connecting map is trivial on differences

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X) (Y : Pointed-Type l5)
  (up-c : universal-property-pushout f g c)
  (let y∗ = point-Pointed-Type Y)
  where

  eq-point-inclusion-fiber-precomp-left-mayer-vietoris :
    (a : A → type-Ω Y) →
    Id
      { A = type-Pointed-Type (total-mayer-vietoris f g Y)}
      ( point-base-mayer-vietoris f g Y , a ∘ f)
      ( point-base-mayer-vietoris f g Y , refl-htpy)
  eq-point-inclusion-fiber-precomp-left-mayer-vietoris a =
    eq-pair-Σ
      ( eq-pair (eq-htpy a) refl)
      ( eq-htpy
        ( λ s →
          ( compute-tr-family-mayer-vietoris-eq-pair-left f g Y
            ( eq-htpy a)
            ( a ∘ f)
            ( s)) ∙
          ( ap (λ t → inv (t (f s)) ∙ a (f s)) (is-section-eq-htpy a)) ∙
          ( left-inv (a (f s)))))

  eq-point-inclusion-fiber-precomp-right-mayer-vietoris :
    (b : B → type-Ω Y) →
    Id
      { A = type-Pointed-Type (total-mayer-vietoris f g Y)}
      ( point-base-mayer-vietoris f g Y , b ∘ g)
      ( point-base-mayer-vietoris f g Y , refl-htpy)
  eq-point-inclusion-fiber-precomp-right-mayer-vietoris b =
    eq-pair-Σ
      ( eq-pair refl (eq-htpy (inv-htpy b)))
      ( eq-htpy
        ( λ s →
          ( compute-tr-family-mayer-vietoris-eq-pair-right f g Y
            ( eq-htpy (inv-htpy b))
            ( b ∘ g)
            ( s)) ∙
          ( ap
            ( λ t → b (g s) ∙ t (g s))
            ( is-section-eq-htpy (inv-htpy b))) ∙
          ( right-inv (b (g s)))))

  is-refl-connecting-map-Ω-precomp-left-mayer-vietoris :
    (γ : type-Ω (function-Pointed-Type A (Ω Y))) →
    connecting-map-Ω-mayer-vietoris f g c Y up-c
      ( map-Ω-precomp-function-Pointed-Type f (Ω Y) γ) ＝
    refl
  is-refl-connecting-map-Ω-precomp-left-mayer-vietoris γ =
    ( inv
      ( preserves-comp-map-Ω
        ( pointed-map-gluing-mayer-vietoris f g c Y up-c)
        ( pointed-map-precomp-function-Pointed-Type f (Ω Y))
        ( γ))) ∙
    ( is-refl-map-Ω-htpy-const
      ( ( pointed-map-gluing-mayer-vietoris f g c Y up-c) ∘∗
        ( pointed-map-precomp-function-Pointed-Type f (Ω Y)))
      ( const X y∗)
      ( λ a →
        ( ap
          ( map-inv-pointed-equiv
            ( pointed-equiv-total-mayer-vietoris f g c Y up-c))
          ( eq-point-inclusion-fiber-precomp-left-mayer-vietoris a)) ∙
        ( preserves-point-pointed-map
          ( pointed-map-inv-pointed-equiv
            ( pointed-equiv-total-mayer-vietoris f g c Y up-c))))
      ( γ))

  is-refl-connecting-map-Ω-precomp-right-mayer-vietoris :
    (γ : type-Ω (function-Pointed-Type B (Ω Y))) →
    connecting-map-Ω-mayer-vietoris f g c Y up-c
      ( map-Ω-precomp-function-Pointed-Type g (Ω Y) γ) ＝
    refl
  is-refl-connecting-map-Ω-precomp-right-mayer-vietoris γ =
    ( inv
      ( preserves-comp-map-Ω
        ( pointed-map-gluing-mayer-vietoris f g c Y up-c)
        ( pointed-map-precomp-function-Pointed-Type g (Ω Y))
        ( γ))) ∙
    ( is-refl-map-Ω-htpy-const
      ( ( pointed-map-gluing-mayer-vietoris f g c Y up-c) ∘∗
        ( pointed-map-precomp-function-Pointed-Type g (Ω Y)))
      ( const X y∗)
      ( λ b →
        ( ap
          ( map-inv-pointed-equiv
            ( pointed-equiv-total-mayer-vietoris f g c Y up-c))
          ( eq-point-inclusion-fiber-precomp-right-mayer-vietoris b)) ∙
        ( preserves-point-pointed-map
          ( pointed-map-inv-pointed-equiv
            ( pointed-equiv-total-mayer-vietoris f g c Y up-c))))
      ( γ))

  is-refl-connecting-map-difference-map-Ω-mayer-vietoris :
    (γ : type-Ω (function-Pointed-Type A (Ω Y)))
    (γ' : type-Ω (function-Pointed-Type B (Ω Y))) →
    connecting-map-Ω-mayer-vietoris f g c Y up-c
      ( difference-map-Ω-mayer-vietoris f g (Ω Y) γ γ') ＝
    refl
  is-refl-connecting-map-difference-map-Ω-mayer-vietoris γ γ' =
    ( preserves-mul-map-Ω (pointed-map-gluing-mayer-vietoris f g c Y up-c)) ∙
    ( ap-binary
      ( _∙_)
      ( ( preserves-inv-map-Ω
          ( pointed-map-gluing-mayer-vietoris f g c Y up-c)
          ( map-Ω-precomp-function-Pointed-Type f (Ω Y) γ)) ∙
        ( ap inv (is-refl-connecting-map-Ω-precomp-left-mayer-vietoris γ)))
      ( is-refl-connecting-map-Ω-precomp-right-mayer-vietoris γ'))
```

### Loops in the kernel of the connecting map are differences

```agda
  module _
    (w : type-Ω (function-Pointed-Type S (Ω Y)))
    (r : connecting-map-Ω-mayer-vietoris f g c Y up-c w ＝ refl)
    where

    is-refl-ap-inclusion-fiber-is-refl-connecting-map-Ω-mayer-vietoris :
      ap (pair (point-base-mayer-vietoris f g Y)) w ＝ refl
    is-refl-ap-inclusion-fiber-is-refl-connecting-map-Ω-mayer-vietoris =
      ( inv
        ( compute-map-Ω-pointed-map-total-connecting-map-Ω-mayer-vietoris
          f g c Y up-c w)) ∙
      ( ap (map-Ω (pointed-map-total-mayer-vietoris f g c Y)) r) ∙
      ( preserves-refl-map-Ω (pointed-map-total-mayer-vietoris f g c Y))

    double-loop-base-is-refl-connecting-map-Ω-mayer-vietoris :
      refl {x = point-base-mayer-vietoris f g Y} ＝ refl
    double-loop-base-is-refl-connecting-map-Ω-mayer-vietoris =
      double-loop-is-trivial-ap-inclusion-fiber
        ( family-mayer-vietoris f g Y)
        ( point-base-mayer-vietoris f g Y)
        ( refl-htpy)
        ( w)
        ( is-refl-ap-inclusion-fiber-is-refl-connecting-map-Ω-mayer-vietoris)

    left-loop-is-refl-connecting-map-Ω-mayer-vietoris :
      type-Ω (function-Pointed-Type A (Ω Y))
    left-loop-is-refl-connecting-map-Ω-mayer-vietoris =
      ap
        ( λ p → htpy-eq (ap pr1 p))
        ( double-loop-base-is-refl-connecting-map-Ω-mayer-vietoris)

    right-loop-is-refl-connecting-map-Ω-mayer-vietoris :
      type-Ω (function-Pointed-Type B (Ω Y))
    right-loop-is-refl-connecting-map-Ω-mayer-vietoris =
      ap
        ( λ p → htpy-eq (ap pr2 p))
        ( double-loop-base-is-refl-connecting-map-Ω-mayer-vietoris)

    abstract
      htpy-eq-loop-is-refl-connecting-map-Ω-mayer-vietoris :
        (s : S) →
        htpy-eq w s ＝
        inv (htpy-eq left-loop-is-refl-connecting-map-Ω-mayer-vietoris (f s)) ∙
        htpy-eq right-loop-is-refl-connecting-map-Ω-mayer-vietoris (g s)
      htpy-eq-loop-is-refl-connecting-map-Ω-mayer-vietoris s =
        ( ap
          ( λ t → htpy-eq t s)
          ( inv
            ( compute-ap-connecting-map-double-loop-is-trivial-ap-inclusion-fiber
              ( family-mayer-vietoris f g Y)
              ( point-base-mayer-vietoris f g Y)
              ( refl-htpy)
              ( w)
              ( is-refl-ap-inclusion-fiber-is-refl-connecting-map-Ω-mayer-vietoris)))) ∙
        ( inv
          ( ap-comp
            ( ev s)
            ( λ p → tr (family-mayer-vietoris f g Y) p refl-htpy)
            ( α))) ∙
        ( inv right-unit) ∙
        ( inv
          ( nat-htpy
            ( λ p → compute-tr-family-mayer-vietoris f g Y p s)
            ( α))) ∙
        ( ap-binary-comp-diagonal
          ( λ x y → inv x ∙ y)
          ( λ p → htpy-eq (ap pr1 p) (f s))
          ( λ p → htpy-eq (ap pr2 p) (g s))
          ( α)) ∙
        ( ap-binary
          ( _∙_)
          ( ( compute-ap-inv-right-unit-Ω²
              ( ap (λ p → htpy-eq (ap pr1 p) (f s)) α)) ∙
            ( ap
              ( inv)
              ( ap-comp (ev (f s)) (λ p → htpy-eq (ap pr1 p)) α)))
          ( ( ap-id (ap (λ p → htpy-eq (ap pr2 p) (g s)) α)) ∙
            ( ap-comp (ev (g s)) (λ p → htpy-eq (ap pr2 p)) α)))
        where
        α : refl {x = point-base-mayer-vietoris f g Y} ＝ refl
        α = double-loop-base-is-refl-connecting-map-Ω-mayer-vietoris

    compute-difference-map-is-refl-connecting-map-Ω-mayer-vietoris :
      difference-map-Ω-mayer-vietoris f g (Ω Y)
        ( left-loop-is-refl-connecting-map-Ω-mayer-vietoris)
        ( right-loop-is-refl-connecting-map-Ω-mayer-vietoris) ＝
      w
    compute-difference-map-is-refl-connecting-map-Ω-mayer-vietoris =
      is-injective-is-equiv
        ( funext _ _)
        ( eq-htpy
          ( λ s →
            ( htpy-eq-difference-map-Ω-mayer-vietoris f g (Ω Y)
              ( left-loop-is-refl-connecting-map-Ω-mayer-vietoris)
              ( right-loop-is-refl-connecting-map-Ω-mayer-vietoris)
              ( s)) ∙
            ( inv (htpy-eq-loop-is-refl-connecting-map-Ω-mayer-vietoris s))))
```

### The connecting map is natural in pointed maps of coefficients

We assume that concatenation of loops in the codomain is commutative.

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A : UU l2} {B : UU l3}
  (f : S → A) (g : S → B) (Y : Pointed-Type l4)
  where

  map-postcomp-total-mayer-vietoris :
    {Y' : Pointed-Type l5} (φ : Y →∗ Y') →
    type-Pointed-Type (total-mayer-vietoris f g Y) →
    type-Pointed-Type (total-mayer-vietoris f g Y')
  pr1 (pr1 (map-postcomp-total-mayer-vietoris φ ((u , v) , K))) =
    map-pointed-map φ ∘ u
  pr2 (pr1 (map-postcomp-total-mayer-vietoris φ ((u , v) , K))) =
    map-pointed-map φ ∘ v
  pr2 (map-postcomp-total-mayer-vietoris φ ((u , v) , K)) =
    map-pointed-map φ ·l K

  compute-point-map-postcomp-total-mayer-vietoris :
    {Y' : Pointed-Type l5} (φ : Y →∗ Y') (a : S → type-Ω Y) →
    map-postcomp-total-mayer-vietoris φ (point-base-mayer-vietoris f g Y , a) ＝
    (point-base-mayer-vietoris f g Y' , map-Ω φ ∘ a)
  compute-point-map-postcomp-total-mayer-vietoris (φ , refl) a = refl

module _
  {l1 l2 l3 l4 l5 l6 : Level} {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  (f : S → A) (g : S → B) (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  {Y : Pointed-Type l5} {Y' : Pointed-Type l6} (φ : Y →∗ Y')
  where

  htpy-postcomp-map-gluing-mayer-vietoris :
    (a : S → type-Ω Y) →
    map-pointed-map φ ∘ map-gluing-mayer-vietoris f g c Y up-c a ＝
    map-gluing-mayer-vietoris f g c Y' up-c (map-Ω φ ∘ a)
  htpy-postcomp-map-gluing-mayer-vietoris a =
    map-eq-transpose-equiv
      ( equiv-pointed-equiv (pointed-equiv-total-mayer-vietoris f g c Y' up-c))
      ( ( eq-pair-eq-fiber
          ( eq-htpy
            ( λ s →
              ap-comp
                ( map-pointed-map φ)
                ( map-gluing-mayer-vietoris f g c Y up-c a)
                ( coherence-square-cocone f g c s)))) ∙
        ( ap
          ( map-postcomp-total-mayer-vietoris f g Y φ)
          ( is-section-map-inv-pointed-equiv
            ( pointed-equiv-total-mayer-vietoris f g c Y up-c)
            ( point-base-mayer-vietoris f g Y , a))) ∙
        ( compute-point-map-postcomp-total-mayer-vietoris f g Y φ a))

  naturality-postcomp-connecting-map-Ω-mayer-vietoris :
    ((p q : type-Ω Y') → p ∙ q ＝ q ∙ p) →
    (w : type-Ω (function-Pointed-Type S (Ω Y))) →
    map-Ω-postcomp-function-Pointed-Type X φ
      ( connecting-map-Ω-mayer-vietoris f g c Y up-c w) ＝
    connecting-map-Ω-mayer-vietoris f g c Y' up-c
      ( map-Ω-postcomp-function-Pointed-Type S (pointed-map-Ω φ) w)
  naturality-postcomp-connecting-map-Ω-mayer-vietoris H w =
    ( inv
      ( preserves-comp-map-Ω
        ( pointed-map-postcomp-function-Pointed-Type X φ)
        ( pointed-map-gluing-mayer-vietoris f g c Y up-c)
        ( w))) ∙
    ( htpy-map-Ω-htpy-commutative-concat
      ( commutative-concat-Ω-function-Pointed-Type X Y' H)
      ( ( pointed-map-postcomp-function-Pointed-Type X φ) ∘∗
        ( pointed-map-gluing-mayer-vietoris f g c Y up-c))
      ( ( pointed-map-gluing-mayer-vietoris f g c Y' up-c) ∘∗
        ( pointed-map-postcomp-function-Pointed-Type S (pointed-map-Ω φ)))
      ( htpy-postcomp-map-gluing-mayer-vietoris)
      ( w)) ∙
    ( preserves-comp-map-Ω
      ( pointed-map-gluing-mayer-vietoris f g c Y' up-c)
      ( pointed-map-postcomp-function-Pointed-Type S (pointed-map-Ω φ))
      ( w))
```

### The connecting map is natural in morphisms of spans

Consider a morphism of spans with components `i : A' → A`, `j : B' → B` and
`k : S' → S`, pushouts `X'` and `X` of the two spans, and a map `m : X' → X`
that is the induced map of pushouts, in the sense that the cocone `c ∘ m` is
homotopic to the composite of `c` with the morphism of spans. Then
`δ' (w ∘ k) ＝ δ w ∘ m`, provided that concatenation of loops in `Y` is
commutative.

```agda
module _
  {l1 l2 l3 l4 l5 l6 l7 : Level}
  {S : UU l1} {A : UU l2} {B : UU l3} {S' : UU l4} {A' : UU l5} {B' : UU l6}
  (f : S → A) (g : S → B) (f' : S' → A') (g' : S' → B')
  (i : A' → A) (j : B' → B) (k : S' → S)
  (coh-l : coherence-square-maps k f' f i)
  (coh-r : coherence-square-maps g' k j g)
  (Y : Pointed-Type l7)
  (let y∗ = point-Pointed-Type Y)
  where

  map-hom-span-total-mayer-vietoris :
    type-Pointed-Type (total-mayer-vietoris f g Y) →
    type-Pointed-Type (total-mayer-vietoris f' g' Y)
  map-hom-span-total-mayer-vietoris ((u , v) , K) =
    map-inv-associative-Σ'
      ( A' → type-Pointed-Type Y)
      ( λ _ → B' → type-Pointed-Type Y)
      ( λ u' v' → u' ∘ f' ~ v' ∘ g')
      ( comp-cocone-hom-span f g f' g' i j k (u , v , K) coh-l coh-r)

  compute-point-map-hom-span-total-mayer-vietoris :
    (a : S → type-Ω Y) →
    map-hom-span-total-mayer-vietoris (point-base-mayer-vietoris f g Y , a) ＝
    (point-base-mayer-vietoris f' g' Y , a ∘ k)
  compute-point-map-hom-span-total-mayer-vietoris a =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ s →
          ( ap-binary
            ( _∙_)
            ( ap (_∙ a (k s)) (ap-const y∗ (coh-l s)))
            ( ap-const y∗ (coh-r s))) ∙
          ( right-unit)))

module _
  {l1 l2 l3 l4 l5 l6 l7 l8 l9 : Level}
  {S : UU l1} {A : UU l2} {B : UU l3} {X : UU l4}
  {S' : UU l5} {A' : UU l6} {B' : UU l7} {X' : UU l8}
  (f : S → A) (g : S → B) (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  (f' : S' → A') (g' : S' → B') (c' : cocone f' g' X')
  (up-c' : universal-property-pushout f' g' c')
  (i : A' → A) (j : B' → B) (k : S' → S)
  (coh-l : coherence-square-maps k f' f i)
  (coh-r : coherence-square-maps g' k j g)
  (m : X' → X)
  (T :
    htpy-cocone f' g'
      ( cocone-map f' g' c' m)
      ( comp-cocone-hom-span f g f' g' i j k c coh-l coh-r))
  (Y : Pointed-Type l9)
  where

  htpy-map-hom-span-total-mayer-vietoris :
    (h : X → type-Pointed-Type Y) →
    map-total-mayer-vietoris f' g' c' Y (h ∘ m) ＝
    map-hom-span-total-mayer-vietoris f g f' g' i j k coh-l coh-r Y
      ( map-total-mayer-vietoris f g c Y h)
  htpy-map-hom-span-total-mayer-vietoris h =
    ap
      ( map-inv-associative-Σ'
        ( A' → type-Pointed-Type Y)
        ( λ _ → B' → type-Pointed-Type Y)
        ( λ u' v' → u' ∘ f' ~ v' ∘ g'))
      ( ( cocone-map-comp f' g' c' m h) ∙
        ( ap
          ( λ d → cocone-map f' g' d h)
          ( eq-htpy-cocone f' g'
            ( cocone-map f' g' c' m)
            ( comp-cocone-hom-span f g f' g' i j k c coh-l coh-r)
            ( T))) ∙
        ( cocone-map-comp-cocone-hom-span f g f' g' i j k c coh-l coh-r h))

  htpy-precomp-map-gluing-mayer-vietoris :
    (a : S → type-Ω Y) →
    map-gluing-mayer-vietoris f g c Y up-c a ∘ m ＝
    map-gluing-mayer-vietoris f' g' c' Y up-c' (a ∘ k)
  htpy-precomp-map-gluing-mayer-vietoris a =
    map-eq-transpose-equiv
      ( equiv-pointed-equiv
        ( pointed-equiv-total-mayer-vietoris f' g' c' Y up-c'))
      ( ( htpy-map-hom-span-total-mayer-vietoris
          ( map-gluing-mayer-vietoris f g c Y up-c a)) ∙
        ( ap
          ( map-hom-span-total-mayer-vietoris f g f' g' i j k coh-l coh-r Y)
          ( is-section-map-inv-pointed-equiv
            ( pointed-equiv-total-mayer-vietoris f g c Y up-c)
            ( point-base-mayer-vietoris f g Y , a))) ∙
        ( compute-point-map-hom-span-total-mayer-vietoris
          f g f' g' i j k coh-l coh-r Y a))

  naturality-precomp-connecting-map-Ω-mayer-vietoris :
    ((p q : type-Ω Y) → p ∙ q ＝ q ∙ p) →
    (w : type-Ω (function-Pointed-Type S (Ω Y))) →
    map-Ω-precomp-function-Pointed-Type m Y
      ( connecting-map-Ω-mayer-vietoris f g c Y up-c w) ＝
    connecting-map-Ω-mayer-vietoris f' g' c' Y up-c'
      ( map-Ω-precomp-function-Pointed-Type k (Ω Y) w)
  naturality-precomp-connecting-map-Ω-mayer-vietoris H w =
    ( inv
      ( preserves-comp-map-Ω
        ( pointed-map-precomp-function-Pointed-Type m Y)
        ( pointed-map-gluing-mayer-vietoris f g c Y up-c)
        ( w))) ∙
    ( htpy-map-Ω-htpy-commutative-concat
      ( commutative-concat-Ω-function-Pointed-Type X' Y H)
      ( ( pointed-map-precomp-function-Pointed-Type m Y) ∘∗
        ( pointed-map-gluing-mayer-vietoris f g c Y up-c))
      ( ( pointed-map-gluing-mayer-vietoris f' g' c' Y up-c') ∘∗
        ( pointed-map-precomp-function-Pointed-Type k (Ω Y)))
      ( htpy-precomp-map-gluing-mayer-vietoris)
      ( w)) ∙
    ( preserves-comp-map-Ω
      ( pointed-map-gluing-mayer-vietoris f' g' c' Y up-c')
      ( pointed-map-precomp-function-Pointed-Type k (Ω Y))
      ( w))
```
