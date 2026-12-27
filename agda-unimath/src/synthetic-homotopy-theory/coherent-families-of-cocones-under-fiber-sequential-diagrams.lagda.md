# Coherent families of cocones under fiber sequential diagrams

```agda
{-# OPTIONS --lossy-unification #-}

module synthetic-homotopy-theory.coherent-families-of-cocones-under-fiber-sequential-diagrams where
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
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.families-descent-data-sequential-colimits
open import synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams
open import synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams
open import synthetic-homotopy-theory.flattening-lemma-sequential-colimits
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.shifts-sequential-diagrams
open import synthetic-homotopy-theory.total-cocones-families-sequential-diagrams
open import synthetic-homotopy-theory.total-spaces-fiberwise-colimits-dependent-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a
[dependent sequential diagram](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
`B` over a [sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)
`(A , a)`, a
[cocone](synthetic-homotopy-theory.cocones-under-sequential-diagrams.md) `c`
under `A` with vertex `X`, inclusions `iₙ` and coherences `Hₙ`, and a type
family `P : X → 𝒰`. A
{{#concept "coherent family of cocones" Disambiguation="under the fiber sequential diagrams of a dependent sequential diagram" Agda=family-cocone-over-cocone-fiber-sequential-diagram Agda=coherence-family-cocone-over-cocone-fiber-sequential-diagram}}
under the
[fiber sequential diagrams](synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams.md)
of `B` over `c` with vertex `P` consists of cocones `L n y` with vertex
`P (iₙ y)` under the fiber sequential diagram

```text
  Bₙ y ----> Bₙ₊₁ (aₙ y) ----> Bₙ₊₂ (aₙ₊₁ (aₙ y)) ----> ⋯
```

of `B` at every `y : Aₙ`, equipped with
[identifications](foundation-core.identity-types.md)

```text
  tr P (Hₙ y) ∘ (L n y)[1] ＝ L (n + 1) (aₙ y)
```

of cocones under the fiber sequential diagram of `B` at `aₙ y`. The `0`-th legs
and coherences of a coherent family of cocones form a
[fiberwise cocone](synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams.md)
under `B` over `c`.

Suppose that `c` is a
[sequential colimit](synthetic-homotopy-theory.universal-property-sequential-colimits.md)
and that every cocone `L n y` is a sequential colimit. Then the total cocone of
this fiberwise cocone is a sequential colimit. Thus `Σ X P` is the sequential
colimit of the
[total sequential diagram](synthetic-homotopy-theory.total-sequential-diagrams.md)
of `B`. This is a reformulation of the fact that
[sequential colimits commute with dependent pair types](synthetic-homotopy-theory.total-spaces-fiberwise-colimits-dependent-sequential-diagrams.md)
{{#cite SvDR20}} for type families whose fibers are sequential colimits of the
fiber sequential diagrams, without reference to the standard sequential
colimits. The family determined by the
[fiberwise colimit](synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams.md)
of `B` carries such a coherent family of cocones.

## Definitions

### Coherent families of cocones under the fiber sequential diagrams

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X) (P : X → UU l4)
  where

  family-cocone-over-cocone-fiber-sequential-diagram : UU (l1 ⊔ l2 ⊔ l4)
  family-cocone-over-cocone-fiber-sequential-diagram =
    (n : ℕ) (y : family-sequential-diagram A n) →
    cocone-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram B n y)
      ( P (map-cocone-sequential-diagram c n y))

  coherence-family-cocone-over-cocone-fiber-sequential-diagram :
    family-cocone-over-cocone-fiber-sequential-diagram → UU (l1 ⊔ l2 ⊔ l4)
  coherence-family-cocone-over-cocone-fiber-sequential-diagram L =
    (n : ℕ) (y : family-sequential-diagram A n) →
    cocone-map-sequential-diagram
      ( shift-once-cocone-sequential-diagram (L n y))
      ( tr P (coherence-cocone-sequential-diagram c n y)) ＝
    L (succ-ℕ n) (map-sequential-diagram A n y)
```

### The fiberwise cocone of a coherent family of cocones

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X) {P : X → UU l4}
  (L : family-cocone-over-cocone-fiber-sequential-diagram B c P)
  (T : coherence-family-cocone-over-cocone-fiber-sequential-diagram B c P L)
  where

  htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram
        ( shift-once-cocone-sequential-diagram (L n y))
        ( tr P (coherence-cocone-sequential-diagram c n y)))
      ( L (succ-ℕ n) (map-sequential-diagram A n y))
  htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram n y =
    htpy-eq-cocone-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram B
        ( succ-ℕ n)
        ( map-sequential-diagram A n y))
      ( cocone-map-sequential-diagram
        ( shift-once-cocone-sequential-diagram (L n y))
        ( tr P (coherence-cocone-sequential-diagram c n y)))
      ( L (succ-ℕ n) (map-sequential-diagram A n y))
      ( T n y)

  fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram :
    fiberwise-cocone-dependent-sequential-diagram B c P
  pr1
    fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
    n y =
    map-cocone-sequential-diagram (L n y) 0
  pr2
    fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
    n y z =
    ( ap
      ( tr P (coherence-cocone-sequential-diagram c n y))
      ( coherence-cocone-sequential-diagram (L n y) 0 z)) ∙
    ( htpy-htpy-cocone-sequential-diagram
      ( htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram n y)
      ( 0)
      ( map-dependent-sequential-diagram B n y z))
```

### The family of cocones of a family of maps out of the standard fiberwise colimit

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X) (P : X → UU l4)
  where

  family-cocone-over-cocone-map-fiberwise-colimit-dependent-sequential-diagram :
    ( (n : ℕ) (y : family-sequential-diagram A n) →
      family-fiberwise-colimit-dependent-sequential-diagram B n y →
      P (map-cocone-sequential-diagram c n y)) →
    family-cocone-over-cocone-fiber-sequential-diagram B c P
  family-cocone-over-cocone-map-fiberwise-colimit-dependent-sequential-diagram
    e n y =
    cocone-map-sequential-diagram
      ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
      ( e n y)
```

## Properties

### Coherent families of cocones on families of equivalences out of the standard fiberwise colimit

We first treat the case where the cocones are the images of the standard cocones
under a family of equivalences `e n y : B∞ n y ≃ P (iₙ y)`. Then the coherence
of the family is a commuting square

```text
              e n y
     B∞ n y ---------> P (iₙ y)
        |                 |
        | ≃               | tr P (Hₙ y)
        ∨                 ∨
  B∞ (n + 1) (aₙ y) ---> P (iₙ₊₁ (aₙ y)),
           e (n + 1) (aₙ y)
```

so that `P` is a family with descent data given by the fiberwise colimit of `B`.

```agda
module _
  {l1 l2 l3 l4 : Level}
  {V : UU l1} {V' : UU l2} {Q : UU l3} {Q' : UU l4}
  (e : V → Q) (t : Q → Q') (e' : V' → Q') (s : V → V')
  (G : t ∘ e ~ e' ∘ s)
  where

  compute-inv-inv-htpy-concat-ap-concat :
    {v₀ v₁ : V} (g : v₀ ＝ v₁) {w : V'} (κ : s v₁ ＝ w) →
    inv (inv (G v₀)) ∙ ap e' (ap s g ∙ κ) ＝
    ap t (ap e g) ∙ (G v₁ ∙ ap e' κ)
  compute-inv-inv-htpy-concat-ap-concat {v₀} refl refl =
    ap (_∙ refl) (inv-inv (G v₀))

module _
  {l1 l2 l3 l4 : Level} {X : UU l1} (P : X → UU l2)
  {A' : UU l3} {V' : A' → UU l4}
  (f : A' → X) (g : (a' : A') → V' a' → P (f a'))
  where

  compute-concat-eq-pair-Σ-ap-map-Σ-ap-pair :
    {x : X} {u : P x} {a' : A'} (p : x ＝ f a') {v v' : V' a'}
    (q : tr P p u ＝ g a' v) (r : v ＝ v') →
    eq-pair-Σ p q ∙ ap (map-Σ P f g) (ap (pair a') r) ＝
    eq-pair-Σ p (q ∙ ap (g a') r)
  compute-concat-eq-pair-Σ-ap-map-Σ-ap-pair p q refl =
    right-unit ∙ ap (eq-pair-Σ p) (inv right-unit)

module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  (P : X → UU l2)
  (e :
    (n : ℕ) (y : family-sequential-diagram A n) →
    family-fiberwise-colimit-dependent-sequential-diagram B n y →
    P (map-cocone-sequential-diagram c n y))
  (is-equiv-e :
    (n : ℕ) (y : family-sequential-diagram A n) → is-equiv (e n y))
  (T :
    coherence-family-cocone-over-cocone-fiber-sequential-diagram B c P
      ( family-cocone-over-cocone-map-fiberwise-colimit-dependent-sequential-diagram
        B c P e))
  (let
    L =
      family-cocone-over-cocone-map-fiberwise-colimit-dependent-sequential-diagram
        B c P e)
  (let a = map-sequential-diagram A)
  (let H = coherence-cocone-sequential-diagram c)
  where

  htpy-cocone-comp-coherence-family-cocone-over-cocone-map-fiberwise-colimit :
    (n : ℕ) (y : family-sequential-diagram A n) →
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram
        ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( tr P (H n y) ∘ e n y))
      ( cocone-map-sequential-diagram
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B
          ( succ-ℕ n)
          ( a n y))
        ( e (succ-ℕ n) (a n y)))
  pr1
    ( htpy-cocone-comp-coherence-family-cocone-over-cocone-map-fiberwise-colimit
      n y) =
    htpy-htpy-cocone-sequential-diagram
      ( htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram B c
        ( L)
        ( T)
        ( n)
        ( y))
  pr2
    ( htpy-cocone-comp-coherence-family-cocone-over-cocone-map-fiberwise-colimit
      n y)
    k z =
    ( ap
      ( _∙
        htpy-htpy-cocone-sequential-diagram
          ( htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram
            B c L T n y)
          ( succ-ℕ k)
          ( _))
      ( ap-comp
        ( tr P (H n y))
        ( e n y)
        ( coherence-cocone-sequential-diagram
          ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( k)
          ( z)))) ∙
    ( coherence-htpy-htpy-cocone-sequential-diagram
      ( htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram B c
        ( L)
        ( T)
        ( n)
        ( y))
      ( k)
      ( z))

  abstract
    is-equiv-htpy-cocone-htpy-square-family-map-fiberwise-colimit :
      (n : ℕ) (y : family-sequential-diagram A n) →
      is-equiv
        ( htpy-cocone-htpy-comp-map-cocone-sequential-diagram
          ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( cocone-fiberwise-colimit-dependent-sequential-diagram B
            ( succ-ℕ n)
            ( a n y))
          ( map-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram B n
            ( y))
          ( tr P (H n y) ∘ e n y)
          ( e (succ-ℕ n) (a n y)))
    is-equiv-htpy-cocone-htpy-square-family-map-fiberwise-colimit n y =
      is-equiv-htpy-cocone-htpy-comp-map-cocone-sequential-diagram
        ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B
          ( succ-ℕ n)
          ( a n y))
        ( up-shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( map-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( e (succ-ℕ n) (a n y))
        ( tr P (H n y) ∘ e n y)

  htpy-square-family-map-fiberwise-colimit :
    (n : ℕ) (y : family-sequential-diagram A n) →
    tr P (H n y) ∘ e n y ~
    e (succ-ℕ n) (a n y) ∘
    map-fiberwise-colimit-dependent-sequential-diagram B n y
  htpy-square-family-map-fiberwise-colimit n y =
    map-inv-is-equiv
      ( is-equiv-htpy-cocone-htpy-square-family-map-fiberwise-colimit n y)
      ( htpy-cocone-comp-coherence-family-cocone-over-cocone-map-fiberwise-colimit
        ( n)
        ( y))

  compute-htpy-square-family-map-fiberwise-colimit :
    (n : ℕ) (y : family-sequential-diagram A n) (k : ℕ)
    (z :
      family-fiber-sequential-diagram-dependent-sequential-diagram B k
        ( succ-ℕ n)
        ( a n y)) →
    ( htpy-square-family-map-fiberwise-colimit n y
      ( map-cocone-sequential-diagram
        ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( k)
        ( z))) ∙
    ( ap
      ( e (succ-ℕ n) (a n y))
      ( htpy-htpy-cocone-sequential-diagram
        ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( k)
        ( z))) ＝
    htpy-htpy-cocone-sequential-diagram
      ( htpy-coherence-family-cocone-over-cocone-fiber-sequential-diagram B c
        ( L)
        ( T)
        ( n)
        ( y))
      ( k)
      ( z)
  compute-htpy-square-family-map-fiberwise-colimit n y k =
    htpy-eq
      ( htpy-eq
        ( ap
          ( pr1)
          ( is-section-map-inv-is-equiv
            ( is-equiv-htpy-cocone-htpy-square-family-map-fiberwise-colimit n y)
            ( htpy-cocone-comp-coherence-family-cocone-over-cocone-map-fiberwise-colimit
              ( n)
              ( y))))
        ( k))

  family-with-descent-data-family-map-fiberwise-colimit :
    family-with-descent-data-sequential-colimit c l2
  pr1 family-with-descent-data-family-map-fiberwise-colimit = P
  pr1 (pr2 family-with-descent-data-family-map-fiberwise-colimit) =
    descent-data-fiberwise-colimit-dependent-sequential-diagram B
  pr1 (pr2 (pr2 family-with-descent-data-family-map-fiberwise-colimit)) n y =
    ( e n y , is-equiv-e n y)
  pr2 (pr2 (pr2 family-with-descent-data-family-map-fiberwise-colimit)) n y =
    inv-htpy (htpy-square-family-map-fiberwise-colimit n y)

  htpy-cocone-total-cocone-family-map-fiberwise-colimit :
    htpy-cocone-sequential-diagram
      ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
        ( B)
        ( total-cocone-family-with-descent-data-sequential-colimit
          ( family-with-descent-data-family-map-fiberwise-colimit)))
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
        ( fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
          B c L T))
  pr1 htpy-cocone-total-cocone-family-map-fiberwise-colimit n = refl-htpy
  pr2 htpy-cocone-total-cocone-family-map-fiberwise-colimit n (y , z) =
    ( right-unit) ∙
    ( compute-concat-eq-pair-Σ-ap-map-Σ-ap-pair P
      ( map-cocone-sequential-diagram c (succ-ℕ n))
      ( e (succ-ℕ n))
      ( H n y)
      ( inv
        ( inv
          ( htpy-square-family-map-fiberwise-colimit n y
            ( map-cocone-sequential-diagram
              ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
              ( 0)
              ( z)))))
      ( naturality-fiber-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( B)
        ( n)
        ( y)
        ( z))) ∙
    ( ap
      ( eq-pair-Σ (H n y))
      ( ( compute-inv-inv-htpy-concat-ap-concat
          ( e n y)
          ( tr P (H n y))
          ( e (succ-ℕ n) (a n y))
          ( map-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( htpy-square-family-map-fiberwise-colimit n y)
          ( coherence-cocone-sequential-diagram
            ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
            ( 0)
            ( z))
          ( htpy-htpy-cocone-sequential-diagram
            ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram B
              ( n)
              ( y))
            ( 0)
            ( map-dependent-sequential-diagram B n y z))) ∙
        ( ap
          ( ( ap
              ( tr P (H n y))
              ( ap
                ( e n y)
                ( coherence-cocone-sequential-diagram
                  ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
                  ( 0)
                  ( z)))) ∙_)
          ( compute-htpy-square-family-map-fiberwise-colimit n y 0
            ( map-dependent-sequential-diagram B n y z)))))

  abstract
    up-total-cocone-coherent-family-cocone-over-cocone-map-fiberwise-colimit :
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
          ( fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
            B c L T))
    up-total-cocone-coherent-family-cocone-over-cocone-map-fiberwise-colimit =
      universal-property-sequential-colimit-htpy-cocone-sequential-diagram
        ( htpy-cocone-total-cocone-family-map-fiberwise-colimit)
        ( up-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
          ( B)
          ( total-cocone-family-with-descent-data-sequential-colimit
            ( family-with-descent-data-family-map-fiberwise-colimit))
          ( flattening-lemma-descent-data-sequential-colimit c
            ( family-with-descent-data-family-map-fiberwise-colimit)
            ( up-c)))
```

### The total cocone of a coherent family of sequential colimits is a sequential colimit

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  (P : X → UU l2)
  (L : family-cocone-over-cocone-fiber-sequential-diagram B c P)
  (up-L :
    (n : ℕ) (y : family-sequential-diagram A n) →
    universal-property-sequential-colimit (L n y))
  where

  map-family-cocone-over-cocone-fiber-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    family-fiberwise-colimit-dependent-sequential-diagram B n y →
    P (map-cocone-sequential-diagram c n y)
  map-family-cocone-over-cocone-fiber-sequential-diagram n y =
    map-universal-property-sequential-colimit
      ( up-standard-sequential-colimit)
      ( L n y)

  abstract
    is-equiv-map-family-cocone-over-cocone-fiber-sequential-diagram :
      (n : ℕ) (y : family-sequential-diagram A n) →
      is-equiv (map-family-cocone-over-cocone-fiber-sequential-diagram n y)
    is-equiv-map-family-cocone-over-cocone-fiber-sequential-diagram n y =
      is-equiv-universal-property-sequential-colimit-universal-property-sequential-colimit
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( L n y)
        ( map-family-cocone-over-cocone-fiber-sequential-diagram n y)
        ( htpy-cocone-universal-property-sequential-colimit
          ( up-standard-sequential-colimit)
          ( L n y))
        ( up-standard-sequential-colimit)
        ( up-L n y)

  compute-family-cocone-over-cocone-map-family-cocone-over-cocone-fiber-sequential-diagram :
    family-cocone-over-cocone-map-fiberwise-colimit-dependent-sequential-diagram
      B c P map-family-cocone-over-cocone-fiber-sequential-diagram ＝
    L
  compute-family-cocone-over-cocone-map-family-cocone-over-cocone-fiber-sequential-diagram =
    eq-htpy
      ( λ n →
        eq-htpy
          ( λ y →
            is-section-map-inv-is-equiv
              ( up-standard-sequential-colimit
                ( P (map-cocone-sequential-diagram c n y)))
              ( L n y)))

  abstract
    up-total-cocone-eq-family-cocone-over-cocone-fiber-sequential-diagram :
      (L' : family-cocone-over-cocone-fiber-sequential-diagram B c P) →
      family-cocone-over-cocone-map-fiberwise-colimit-dependent-sequential-diagram
        B c P map-family-cocone-over-cocone-fiber-sequential-diagram ＝
      L' →
      (T :
        coherence-family-cocone-over-cocone-fiber-sequential-diagram B c P L') →
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
          ( fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
            B c L' T))
    up-total-cocone-eq-family-cocone-over-cocone-fiber-sequential-diagram
      ._ refl T =
      up-total-cocone-coherent-family-cocone-over-cocone-map-fiberwise-colimit
        ( B)
        ( up-c)
        ( P)
        ( map-family-cocone-over-cocone-fiber-sequential-diagram)
        ( is-equiv-map-family-cocone-over-cocone-fiber-sequential-diagram)
        ( T)

    up-total-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram :
      (T :
        coherence-family-cocone-over-cocone-fiber-sequential-diagram B c P L) →
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
          ( fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
            B c L T))
    up-total-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram =
      up-total-cocone-eq-family-cocone-over-cocone-fiber-sequential-diagram L
        ( compute-family-cocone-over-cocone-map-family-cocone-over-cocone-fiber-sequential-diagram)
```

### The standard coherent family of cocones

The family determined by the fiberwise colimit of `B` carries a coherent family
of cocones, each of which is a sequential colimit.

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  (let
    P∗ =
      family-with-descent-data-fiberwise-colimit-dependent-sequential-diagram
        ( B)
        ( up-c))
  (let P = family-cocone-fiberwise-colimit-dependent-sequential-diagram B up-c)
  (let a = map-sequential-diagram A)
  where

  family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram :
    family-cocone-over-cocone-fiber-sequential-diagram B c P
  family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram =
    family-cocone-over-cocone-map-fiberwise-colimit-dependent-sequential-diagram
      ( B)
      ( c)
      ( P)
      ( map-equiv-descent-data-family-with-descent-data-sequential-colimit P∗)

  abstract
    up-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram :
      (n : ℕ) (y : family-sequential-diagram A n) →
      universal-property-sequential-colimit
        ( family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
          ( n)
          ( y))
    up-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
      n y =
      universal-property-sequential-colimit-is-equiv-universal-property-sequential-colimit
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
          ( n)
          ( y))
        ( map-equiv-descent-data-family-with-descent-data-sequential-colimit P∗
          ( n)
          ( y))
        ( refl-htpy-cocone-sequential-diagram
          ( fiber-sequential-diagram-dependent-sequential-diagram B n y)
          ( family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
            ( n)
            ( y)))
        ( up-standard-sequential-colimit)
        ( is-equiv-map-equiv-descent-data-family-with-descent-data-sequential-colimit
          ( P∗)
          ( n)
          ( y))

  coherence-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram :
    coherence-family-cocone-over-cocone-fiber-sequential-diagram B c P
      ( family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram)
  coherence-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram
    n y =
    ( inv
      ( cocone-map-comp-sequential-diagram
        ( fiber-sequential-diagram-dependent-sequential-diagram B
          ( succ-ℕ n)
          ( a n y))
        ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( map-equiv-descent-data-family-with-descent-data-sequential-colimit P∗
          ( n)
          ( y))
        ( tr P (coherence-cocone-sequential-diagram c n y)))) ∙
    ( ap
      ( cocone-map-sequential-diagram
        ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y))
      ( eq-htpy
        ( inv-htpy
          ( coherence-square-equiv-descent-data-family-with-descent-data-sequential-colimit
            ( P∗)
            ( n)
            ( y))))) ∙
    ( cocone-map-comp-sequential-diagram
      ( fiber-sequential-diagram-dependent-sequential-diagram B
        ( succ-ℕ n)
        ( a n y))
      ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
      ( map-fiberwise-colimit-dependent-sequential-diagram B n y)
      ( map-equiv-descent-data-family-with-descent-data-sequential-colimit P∗
        ( succ-ℕ n)
        ( a n y))) ∙
    ( ap
      ( λ d →
        cocone-map-sequential-diagram d
          ( map-equiv-descent-data-family-with-descent-data-sequential-colimit
            ( P∗)
            ( succ-ℕ n)
            ( a n y)))
      ( eq-htpy-cocone-sequential-diagram
        ( fiber-sequential-diagram-dependent-sequential-diagram B
          ( succ-ℕ n)
          ( a n y))
        ( cocone-map-sequential-diagram
          ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( map-fiberwise-colimit-dependent-sequential-diagram B n y))
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B
          ( succ-ℕ n)
          ( a n y))
        ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram B n
          ( y))))

  fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram :
    fiberwise-cocone-dependent-sequential-diagram B c P
  fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram =
    fiberwise-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
      ( B)
      ( c)
      ( family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram)
      ( coherence-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram)

  abstract
    up-total-cocone-fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram :
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
          ( fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram))
    up-total-cocone-fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram =
      up-total-cocone-coherent-family-cocone-over-cocone-fiber-sequential-diagram
        ( B)
        ( up-c)
        ( P)
        ( family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram)
        ( up-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram)
        ( coherence-family-cocone-over-cocone-fiberwise-colimit-dependent-sequential-diagram)
```

### The fibers of a fiberwise colimit are the sequential colimits of the fiber sequential diagrams

Consider a fiberwise cocone under `B` over a sequential colimit `c` with vertex
`P`, whose total cocone is a sequential colimit. By uniqueness of fiberwise
colimits, the type `P (iₙ y)` is equivalent to the standard sequential colimit
of the fiber sequential diagram of `B` at `y`.

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  {P : X → UU l4}
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  (up-d :
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d))
  (n : ℕ) (y : family-sequential-diagram A n)
  where

  equiv-fiberwise-colimit-fiberwise-cocone-dependent-sequential-diagram :
    family-fiberwise-colimit-dependent-sequential-diagram B n y ≃
    P (map-cocone-sequential-diagram c n y)
  equiv-fiberwise-colimit-fiberwise-cocone-dependent-sequential-diagram =
    ( ( map-universal-property-fiberwise-cocone-dependent-sequential-diagram
        ( B)
        ( c)
        ( fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram B
          ( up-c))
        ( up-total-cocone-fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram
          ( B)
          ( up-c))
        ( d)
        ( map-cocone-sequential-diagram c n y)) ,
      ( is-fiberwise-equiv-map-universal-property-fiberwise-cocone-dependent-sequential-diagram
        ( B)
        ( c)
        ( fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram B
          ( up-c))
        ( up-total-cocone-fiberwise-cocone-fiberwise-colimit-dependent-sequential-diagram
          ( B)
          ( up-c))
        ( d)
        ( up-d)
        ( map-cocone-sequential-diagram c n y))) ∘e
    ( equiv-equiv-descent-data-family-with-descent-data-sequential-colimit
      ( family-with-descent-data-fiberwise-colimit-dependent-sequential-diagram
        ( B)
        ( up-c))
      ( n)
      ( y))
```

## References

{{#bibliography}}
