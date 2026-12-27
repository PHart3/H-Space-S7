# Base change of fiberwise colimits along total sequential diagrams

```agda
{-# OPTIONS --lossy-unification #-}

module synthetic-homotopy-theory.base-change-fiberwise-colimits-total-sequential-diagrams where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.coherent-families-of-cocones-under-fiber-sequential-diagrams
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.equivalences-sequential-diagrams
open import synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams
open import synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams
open import synthetic-homotopy-theory.functoriality-sequential-colimits
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.shifts-sequential-diagrams
open import synthetic-homotopy-theory.total-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider two
[dependent sequential diagrams](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
`G` and `D` over a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md) `A`. The
{{#concept "base change" Disambiguation="of a dependent sequential diagram along a total sequential diagram" Agda=base-change-total-dependent-sequential-diagram}}
of `D` along the projection of the
[total sequential diagram](synthetic-homotopy-theory.total-sequential-diagrams.md)
of `G` is the dependent sequential diagram over `Σ A G` with families
`(y , g) ↦ Dₙ y`. Its total sequential diagram is

```text
  Σ (y : A₀), G₀ y × D₀ y ----> Σ (y : A₁), G₁ y × D₁ y ----> ⋯ .
```

Consider a [sequential colimit](synthetic-homotopy-theory.sequential-colimits.md)
`X` of `A` and
[fiberwise cocones](synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams.md)
under `G` and `D` with vertices `P` and `Q`, whose total cocones are sequential
colimits. Then the fiberwise cocone under `D` induces a fiberwise cocone under
the base change of `D` over the total cocone of `G`, with vertex
`(x , p) ↦ Q x`, and its total cocone is again a sequential colimit. In other
words, the type `Σ (x : X), P x × Q x` is the sequential colimit of the diagram
above: fiberwise colimits are stable under base change along total sequential
diagrams.

The proof uses that the
[fiber sequential diagrams](synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams.md)
of the base change of `D` at `(y , g)` are equivalent to the fiber sequential
diagrams of `D` at `y`, so that a
[coherent family of sequential colimits](synthetic-homotopy-theory.coherent-families-of-cocones-under-fiber-sequential-diagrams.md)
for `D` restricts to one for the base change of `D`.

## Definitions

### The base change of a dependent sequential diagram along a total sequential diagram

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (G : dependent-sequential-diagram A l2)
  (D : dependent-sequential-diagram A l3)
  where

  base-change-total-dependent-sequential-diagram :
    dependent-sequential-diagram (total-sequential-diagram G) l3
  pr1 base-change-total-dependent-sequential-diagram n (y , g) =
    family-dependent-sequential-diagram D n y
  pr2 base-change-total-dependent-sequential-diagram n (y , g) =
    map-dependent-sequential-diagram D n y
```

### The base change of a fiberwise cocone along a total cocone

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level} {A : sequential-diagram l1}
  (G : dependent-sequential-diagram A l2)
  (D : dependent-sequential-diagram A l3)
  {X : UU l4} (c : cocone-sequential-diagram A X)
  {P : X → UU l5} {Q : X → UU l6}
  (d : fiberwise-cocone-dependent-sequential-diagram G c P)
  (d' : fiberwise-cocone-dependent-sequential-diagram D c Q)
  where

  base-change-total-fiberwise-cocone-dependent-sequential-diagram :
    fiberwise-cocone-dependent-sequential-diagram
      ( base-change-total-dependent-sequential-diagram G D)
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d)
      ( Q ∘ pr1)
  pr1 base-change-total-fiberwise-cocone-dependent-sequential-diagram
    n (y , g) =
    map-fiberwise-cocone-dependent-sequential-diagram D c d' n y
  pr2 base-change-total-fiberwise-cocone-dependent-sequential-diagram
    n (y , g) z =
    ( compute-tr-pr1-eq-pair-Σ Q
      ( coherence-cocone-sequential-diagram c n y)
      ( coherence-map-fiberwise-cocone-dependent-sequential-diagram G c d n y g)
      ( map-fiberwise-cocone-dependent-sequential-diagram D c d' n y z)) ∙
    ( coherence-map-fiberwise-cocone-dependent-sequential-diagram D c d' n y z)
```

### The fiber sequential diagrams of a base change

The fiber sequential diagram of the base change of `D` at `(y , g)` is
equivalent to the fiber sequential diagram of `D` at `y`.

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (G : dependent-sequential-diagram A l2)
  (D : dependent-sequential-diagram A l3)
  (let E = base-change-total-dependent-sequential-diagram G D)
  where

  map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram :
    (k n : ℕ) (t : family-total-sequential-diagram G n) →
    family-fiber-sequential-diagram-dependent-sequential-diagram E k n t →
    family-fiber-sequential-diagram-dependent-sequential-diagram D k n (pr1 t)
  map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
    zero-ℕ n t =
    id
  map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
    ( succ-ℕ k) n t =
    map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      ( k)
      ( succ-ℕ n)
      ( map-total-sequential-diagram G n t)

  naturality-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram :
    (k n : ℕ) (t : family-total-sequential-diagram G n) →
    ( map-fiber-sequential-diagram-dependent-sequential-diagram D k n (pr1 t)) ∘
    ( map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      ( k)
      ( n)
      ( t)) ~
    ( map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      ( succ-ℕ k)
      ( n)
      ( t)) ∘
    ( map-fiber-sequential-diagram-dependent-sequential-diagram E k n t)
  naturality-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
    zero-ℕ n t =
    refl-htpy
  naturality-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
    ( succ-ℕ k) n t =
    naturality-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      ( k)
      ( succ-ℕ n)
      ( map-total-sequential-diagram G n t)

  is-equiv-map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram :
    (k n : ℕ) (t : family-total-sequential-diagram G n) →
    is-equiv
      ( map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
        ( k)
        ( n)
        ( t))
  is-equiv-map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
    zero-ℕ n t =
    is-equiv-id
  is-equiv-map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
    ( succ-ℕ k) n t =
    is-equiv-map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      ( k)
      ( succ-ℕ n)
      ( map-total-sequential-diagram G n t)

  equiv-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram :
    (n : ℕ) (t : family-total-sequential-diagram G n) →
    equiv-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram E n t)
      ( fiber-sequential-diagram-dependent-sequential-diagram D n (pr1 t))
  pr1
    ( equiv-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      n t)
    k =
    ( map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
        ( k)
        ( n)
        ( t) ,
      is-equiv-map-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
        ( k)
        ( n)
        ( t))
  pr2
    ( equiv-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      n t)
    k =
    naturality-hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
      ( k)
      ( n)
      ( t)

  hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram :
    (n : ℕ) (t : family-total-sequential-diagram G n) →
    hom-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram E n t)
      ( fiber-sequential-diagram-dependent-sequential-diagram D n (pr1 t))
  hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
    n t =
    hom-equiv-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram D n (pr1 t))
      ( equiv-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
        ( n)
        ( t))
```

## Properties

### Transport of precomposed cocones in a family over a total space

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {X : UU l1} {P : X → UU l2} (Q : X → UU l3)
  {Z : sequential-diagram l4} {Y : sequential-diagram l5}
  (f : hom-sequential-diagram Z Y)
  where

  eq-cocone-map-tr-pr1-map-cocone-hom-sequential-diagram :
    {x x' : X} (p : x ＝ x') {u : P x} {u' : P x'} (q : tr P p u ＝ u')
    (M : cocone-sequential-diagram Y (Q x))
    (M' : cocone-sequential-diagram Y (Q x')) →
    cocone-map-sequential-diagram M (tr Q p) ＝ M' →
    cocone-map-sequential-diagram
      ( map-cocone-hom-sequential-diagram f M)
      ( tr (Q ∘ pr1) (eq-pair-Σ p q)) ＝
    map-cocone-hom-sequential-diagram f M'
  eq-cocone-map-tr-pr1-map-cocone-hom-sequential-diagram refl refl M ._ refl =
    eq-htpy-cocone-sequential-diagram Z
      ( cocone-map-sequential-diagram
        ( map-cocone-hom-sequential-diagram f M)
        ( id))
      ( map-cocone-hom-sequential-diagram f
        ( cocone-map-sequential-diagram M id))
      ( htpy-cocone-map-map-cocone-hom-sequential-diagram f M id)

  compute-htpy-eq-cocone-map-tr-pr1-map-cocone-hom-sequential-diagram :
    {x x' : X} (p : x ＝ x') {u : P x} {u' : P x'} (q : tr P p u ＝ u')
    (M : cocone-sequential-diagram Y (Q x))
    (M' : cocone-sequential-diagram Y (Q x'))
    (T : cocone-map-sequential-diagram M (tr Q p) ＝ M')
    (k : ℕ) (w : family-sequential-diagram Z k) →
    htpy-htpy-cocone-sequential-diagram
      ( htpy-eq-cocone-sequential-diagram Z
        ( cocone-map-sequential-diagram
          ( map-cocone-hom-sequential-diagram f M)
          ( tr (Q ∘ pr1) (eq-pair-Σ p q)))
        ( map-cocone-hom-sequential-diagram f M')
        ( eq-cocone-map-tr-pr1-map-cocone-hom-sequential-diagram p q M M' T))
      ( k)
      ( w) ＝
    ( compute-tr-pr1-eq-pair-Σ Q p q
      ( map-cocone-sequential-diagram M k
        ( map-hom-sequential-diagram Y f k w))) ∙
    ( htpy-htpy-cocone-sequential-diagram
      ( htpy-eq-cocone-sequential-diagram Y
        ( cocone-map-sequential-diagram M (tr Q p))
        ( M')
        ( T))
      ( k)
      ( map-hom-sequential-diagram Y f k w))
  compute-htpy-eq-cocone-map-tr-pr1-map-cocone-hom-sequential-diagram
    refl refl M ._ refl k =
    htpy-eq
      ( htpy-eq
        ( ap
          ( pr1)
          ( is-section-map-inv-equiv
            ( extensionality-cocone-sequential-diagram Z
              ( cocone-map-sequential-diagram
                ( map-cocone-hom-sequential-diagram f M)
                ( id))
              ( map-cocone-hom-sequential-diagram f
                ( cocone-map-sequential-diagram M id)))
            ( htpy-cocone-map-map-cocone-hom-sequential-diagram f M id)))
        ( k))

module _
  {l1 l2 l3 : Level} {X : UU l1} {P : X → UU l2} (Q : X → UU l3)
  where

  compute-ap-tr-pr1-eq-pair-Σ-concat :
    {x x' : X} (p : x ＝ x') {u : P x} {u' : P x'} (q : tr P p u ＝ u')
    {m m' : Q x} (r : m ＝ m') {v : Q x'} (s : tr Q p m' ＝ v) →
    ( ap (tr (Q ∘ pr1) (eq-pair-Σ p q)) (r ∙ refl)) ∙
    ( compute-tr-pr1-eq-pair-Σ Q p q m' ∙ s) ＝
    ( compute-tr-pr1-eq-pair-Σ Q p q m) ∙ (ap (tr Q p) r ∙ s)
  compute-ap-tr-pr1-eq-pair-Σ-concat refl refl refl s = refl

module _
  {l1 l2 l3 l4 : Level} {X : UU l1} {P : X → UU l2}
  {Q : X → UU l3} {Q' : X → UU l4}
  (f : (x : X) → Q x → Q' x)
  where

  compute-inv-preserves-tr-pr1-eq-pair-Σ :
    {x x' : X} (p : x ＝ x') {u : P x} {u' : P x'} (q : tr P p u ＝ u')
    {m : Q x} {m' : Q x'} (r : tr Q p m ＝ m') →
    ( inv-preserves-tr
      { A = Q ∘ pr1}
      { B = Q' ∘ pr1}
      ( λ t → f (pr1 t))
      ( eq-pair-Σ p q)
      ( m)) ∙
    ( ap (f x') (compute-tr-pr1-eq-pair-Σ Q p q m ∙ r)) ＝
    ( compute-tr-pr1-eq-pair-Σ Q' p q (f x m)) ∙
    ( inv-preserves-tr f p m ∙ ap (f x') r)
  compute-inv-preserves-tr-pr1-eq-pair-Σ refl refl refl = refl
```

### Base change commutes with postcomposition by families of maps

```agda
module _
  {l1 l2 l3 l4 l5 l6 l7 : Level} {A : sequential-diagram l1}
  (G : dependent-sequential-diagram A l2)
  (D : dependent-sequential-diagram A l3)
  {X : UU l4} (c : cocone-sequential-diagram A X)
  {P : X → UU l5} {Q : X → UU l6} {Q' : X → UU l7}
  (d : fiberwise-cocone-dependent-sequential-diagram G c P)
  (d' : fiberwise-cocone-dependent-sequential-diagram D c Q)
  (f : (x : X) → Q x → Q' x)
  where

  compute-fiberwise-cocone-map-base-change-total-fiberwise-cocone-dependent-sequential-diagram :
    fiberwise-cocone-map-dependent-sequential-diagram
      ( base-change-total-dependent-sequential-diagram G D)
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d)
      ( base-change-total-fiberwise-cocone-dependent-sequential-diagram G D c
        ( d)
        ( d'))
      ( λ t → f (pr1 t)) ＝
    base-change-total-fiberwise-cocone-dependent-sequential-diagram G D c d
      ( fiberwise-cocone-map-dependent-sequential-diagram D c d' f)
  compute-fiberwise-cocone-map-base-change-total-fiberwise-cocone-dependent-sequential-diagram =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ n →
          eq-htpy
            ( λ (y , g) →
              eq-htpy
                ( λ z →
                  compute-inv-preserves-tr-pr1-eq-pair-Σ f
                    ( coherence-cocone-sequential-diagram c n y)
                    ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                      G c d n y g)
                    ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                      D c d' n y z)))))
```

### The base change of a coherent family of cocones

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level} {A : sequential-diagram l1}
  (G : dependent-sequential-diagram A l2)
  (D : dependent-sequential-diagram A l3)
  {X : UU l4} (c : cocone-sequential-diagram A X)
  {P : X → UU l5} {Q : X → UU l6}
  (d : fiberwise-cocone-dependent-sequential-diagram G c P)
  (L : family-cocone-over-cocone-fiber-sequential-diagram D c Q)
  (T : coherence-family-cocone-over-cocone-fiber-sequential-diagram D c Q L)
  (let E = base-change-total-dependent-sequential-diagram G D)
  (let c' = total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d)
  where

  base-change-total-family-cocone-over-cocone-fiber-sequential-diagram :
    family-cocone-over-cocone-fiber-sequential-diagram E c' (Q ∘ pr1)
  base-change-total-family-cocone-over-cocone-fiber-sequential-diagram n t =
    map-cocone-hom-sequential-diagram
      ( hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
        ( G)
        ( D)
        ( n)
        ( t))
      ( L n (pr1 t))

  coherence-base-change-total-family-cocone-over-cocone-fiber-sequential-diagram :
    coherence-family-cocone-over-cocone-fiber-sequential-diagram E c' (Q ∘ pr1)
      ( base-change-total-family-cocone-over-cocone-fiber-sequential-diagram)
  coherence-base-change-total-family-cocone-over-cocone-fiber-sequential-diagram
    n (y , g) =
    eq-cocone-map-tr-pr1-map-cocone-hom-sequential-diagram Q
      ( hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
        ( G)
        ( D)
        ( succ-ℕ n)
        ( map-total-sequential-diagram G n (y , g)))
      ( coherence-cocone-sequential-diagram c n y)
      ( coherence-map-fiberwise-cocone-dependent-sequential-diagram G c d n y g)
      ( shift-once-cocone-sequential-diagram (L n y))
      ( L (succ-ℕ n) (map-sequential-diagram A n y))
      ( T n y)

  compute-fiberwise-cocone-base-change-total-coherent-family-cocone-over-cocone-fiber-sequential-diagram :
    fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
      ( E)
      ( c')
      ( base-change-total-family-cocone-over-cocone-fiber-sequential-diagram)
      ( coherence-base-change-total-family-cocone-over-cocone-fiber-sequential-diagram) ＝
    base-change-total-fiberwise-cocone-dependent-sequential-diagram G D c d
      ( fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
        D c L T)
  compute-fiberwise-cocone-base-change-total-coherent-family-cocone-over-cocone-fiber-sequential-diagram =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ n →
          eq-htpy
            ( λ (y , g) →
              eq-htpy
                ( λ z →
                  ( ap
                    ( ( ap
                        ( tr
                          ( Q ∘ pr1)
                          ( coherence-cocone-sequential-diagram c' n (y , g)))
                        ( ( coherence-cocone-sequential-diagram (L n y) 0 z) ∙
                          ( refl))) ∙_)
                    ( compute-htpy-eq-cocone-map-tr-pr1-map-cocone-hom-sequential-diagram
                      ( Q)
                      ( hom-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
                        ( G)
                        ( D)
                        ( succ-ℕ n)
                        ( map-total-sequential-diagram G n (y , g)))
                      ( coherence-cocone-sequential-diagram c n y)
                      ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                        G c d n y g)
                      ( shift-once-cocone-sequential-diagram (L n y))
                      ( L (succ-ℕ n) (map-sequential-diagram A n y))
                      ( T n y)
                      ( 0)
                      ( map-dependent-sequential-diagram D n y z))) ∙
                  ( compute-ap-tr-pr1-eq-pair-Σ-concat Q
                    ( coherence-cocone-sequential-diagram c n y)
                    ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                      G c d n y g)
                    ( coherence-cocone-sequential-diagram (L n y) 0 z)
                    ( htpy-htpy-cocone-sequential-diagram
                      ( htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram
                        D c L T n y)
                      ( 0)
                      ( map-dependent-sequential-diagram D n y z)))))))

  up-base-change-total-family-cocone-over-cocone-fiber-sequential-diagram :
    ( (n : ℕ) (y : family-sequential-diagram A n) →
      universal-property-sequential-colimit (L n y)) →
    (n : ℕ) (t : family-total-sequential-diagram G n) →
    universal-property-sequential-colimit
      ( base-change-total-family-cocone-over-cocone-fiber-sequential-diagram
        ( n)
        ( t))
  up-base-change-total-family-cocone-over-cocone-fiber-sequential-diagram
    up-L n t =
    up-map-cocone-equiv-sequential-diagram
      ( equiv-fiber-sequential-diagram-base-change-total-dependent-sequential-diagram
        ( G)
        ( D)
        ( n)
        ( t))
      ( L n (pr1 t))
      ( up-L n (pr1 t))
```

### The base change of the fiberwise cocone of a coherent family of sequential colimits is a fiberwise colimit

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {A : sequential-diagram l1}
  (G : dependent-sequential-diagram A l2)
  (D : dependent-sequential-diagram A l3)
  {X : UU l4} (c : cocone-sequential-diagram A X)
  {P : X → UU l5} {Q : X → UU l3}
  (d : fiberwise-cocone-dependent-sequential-diagram G c P)
  (up-d :
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d))
  (L : family-cocone-over-cocone-fiber-sequential-diagram D c Q)
  (up-L :
    (n : ℕ) (y : family-sequential-diagram A n) →
    universal-property-sequential-colimit (L n y))
  (T : coherence-family-cocone-over-cocone-fiber-sequential-diagram D c Q L)
  where

  abstract
    up-total-cocone-base-change-total-coherent-family-cocone-over-cocone-fiber-sequential-diagram :
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram
          ( base-change-total-dependent-sequential-diagram G D)
          ( total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d)
          ( base-change-total-fiberwise-cocone-dependent-sequential-diagram
            G D c d
            ( fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
              D c L T)))
    up-total-cocone-base-change-total-coherent-family-cocone-over-cocone-fiber-sequential-diagram =
      up-total-cocone-eq-fiberwise-cocone-dependent-sequential-diagram
        ( base-change-total-dependent-sequential-diagram G D)
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d)
        ( compute-fiberwise-cocone-base-change-total-coherent-family-cocone-over-cocone-fiber-sequential-diagram
          G D c d L T)
        ( up-total-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
          ( base-change-total-dependent-sequential-diagram G D)
          ( up-d)
          ( Q ∘ pr1)
          ( base-change-total-family-cocone-over-cocone-fiber-sequential-diagram
            G D c d L T)
          ( up-base-change-total-family-cocone-over-cocone-fiber-sequential-diagram
            G D c d L T up-L)
          ( coherence-base-change-total-family-cocone-over-cocone-fiber-sequential-diagram
            G D c d L T))
```

### Fiberwise colimits are stable under base change along total sequential diagrams

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level} {A : sequential-diagram l1}
  (G : dependent-sequential-diagram A l2)
  (D : dependent-sequential-diagram A l3)
  {X : UU l4} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  {P : X → UU l5} {Q : X → UU l6}
  (d : fiberwise-cocone-dependent-sequential-diagram G c P)
  (up-d :
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d))
  (d' : fiberwise-cocone-dependent-sequential-diagram D c Q)
  (up-d' :
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram D c d'))
  (let E = base-change-total-dependent-sequential-diagram G D)
  (let c' = total-cocone-fiberwise-cocone-dependent-sequential-diagram G c d)
  (let
    d₀ =
      fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram D up-c)
  (let
    up-d₀ =
      up-total-cocone-fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram
        ( D)
        ( up-c))
  (let
    f =
      map-universal-property-fiberwise-cocone-dependent-sequential-diagram D c
        ( d₀)
        ( up-d₀)
        ( d'))
  where

  abstract
    up-total-cocone-base-change-total-fiberwise-cocone-dependent-sequential-diagram :
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram E c'
          ( base-change-total-fiberwise-cocone-dependent-sequential-diagram
            G D c d d'))
    up-total-cocone-base-change-total-fiberwise-cocone-dependent-sequential-diagram =
      up-total-cocone-eq-fiberwise-cocone-dependent-sequential-diagram E c'
        ( ( compute-fiberwise-cocone-map-base-change-total-fiberwise-cocone-dependent-sequential-diagram
            G D c d d₀ f) ∙
          ( ap
            ( base-change-total-fiberwise-cocone-dependent-sequential-diagram
              G D c d)
            ( compute-map-universal-property-fiberwise-cocone-dependent-sequential-diagram
              D c d₀ up-d₀ d')))
        ( universal-property-sequential-colimit-is-equiv-universal-property-sequential-colimit
          ( total-cocone-fiberwise-cocone-dependent-sequential-diagram E c'
            ( base-change-total-fiberwise-cocone-dependent-sequential-diagram
              G D c d d₀))
          ( total-cocone-fiberwise-cocone-dependent-sequential-diagram E c'
            ( fiberwise-cocone-map-dependent-sequential-diagram E c'
              ( base-change-total-fiberwise-cocone-dependent-sequential-diagram
                G D c d d₀)
              ( λ t → f (pr1 t))))
          ( tot (λ t → f (pr1 t)))
          ( htpy-cocone-map-total-cocone-fiberwise-cocone-dependent-sequential-diagram
            ( E)
            ( c')
            ( base-change-total-fiberwise-cocone-dependent-sequential-diagram
              G D c d d₀)
            ( λ t → f (pr1 t)))
          ( up-total-cocone-base-change-total-coherent-family-cocone-over-cocone-fiber-sequential-diagram
            ( G)
            ( D)
            ( c)
            ( d)
            ( up-d)
            ( family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
              ( D)
              ( up-c))
            ( up-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
              ( D)
              ( up-c))
            ( coherence-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
              ( D)
              ( up-c)))
          ( is-equiv-tot-is-fiberwise-equiv
            ( λ t →
              is-fiberwise-equiv-map-universal-property-fiberwise-cocone-dependent-sequential-diagram
                D c d₀ up-d₀ d' up-d' (pr1 t))))
```
