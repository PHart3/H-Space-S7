# Fiberwise cocones under dependent sequential diagrams

```agda
module synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-dependent-functions
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.dependent-cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.dependent-universal-property-sequential-colimits
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.total-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a
[dependent sequential diagram](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
`(B , b)` over a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md) `(A , a)`,
a [cocone](synthetic-homotopy-theory.cocones-under-sequential-diagrams.md) `c`
under `A` with vertex `X`, inclusions `iₙ` and coherences `Hₙ`, and a type
family `P : X → 𝒰`. A
{{#concept "fiberwise cocone" Disambiguation="under a dependent sequential diagram" Agda=fiberwise-cocone-dependent-sequential-diagram}}
under `B` over `c` with vertex `P` consists of maps

```text
  jₙ y : Bₙ y → P (iₙ y)
```

equipped with
[identifications](foundation-core.identity-types.md)

```text
  Jₙ y z : tr P (Hₙ y) (jₙ y z) ＝ jₙ₊₁ (aₙ y) (bₙ y z).
```

A fiberwise cocone induces a cocone under the
[total sequential diagram](synthetic-homotopy-theory.total-sequential-diagrams.md)
of `B` with vertex `Σ X P`, which we call its
{{#concept "total cocone" Disambiguation="of a fiberwise cocone under a dependent sequential diagram" Agda=total-cocone-fiberwise-cocone-dependent-sequential-diagram}}.
If the total cocone is a
[sequential colimit](synthetic-homotopy-theory.universal-property-sequential-colimits.md),
then `P` is a _fiberwise colimit_ of `B`. In this case, postcomposition is an
[equivalence](foundation-core.equivalences.md) from the families of maps
`(x : X) → P x → P' x` to the fiberwise cocones under `B` over `c` with vertex
`P'`, for every type family `P'` over `X`. Consequently, fiberwise colimits are
unique.

## Definitions

### Fiberwise cocones under dependent sequential diagrams

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X) (P : X → UU l4)
  where

  coherence-fiberwise-cocone-dependent-sequential-diagram :
    ( (n : ℕ) (y : family-sequential-diagram A n) →
      family-dependent-sequential-diagram B n y →
      P (map-cocone-sequential-diagram c n y)) →
    UU (l1 ⊔ l2 ⊔ l4)
  coherence-fiberwise-cocone-dependent-sequential-diagram j =
    (n : ℕ) (y : family-sequential-diagram A n)
    (z : family-dependent-sequential-diagram B n y) →
    tr P (coherence-cocone-sequential-diagram c n y) (j n y z) ＝
    j (succ-ℕ n)
      ( map-sequential-diagram A n y)
      ( map-dependent-sequential-diagram B n y z)

  fiberwise-cocone-dependent-sequential-diagram : UU (l1 ⊔ l2 ⊔ l4)
  fiberwise-cocone-dependent-sequential-diagram =
    Σ ( (n : ℕ) (y : family-sequential-diagram A n) →
        family-dependent-sequential-diagram B n y →
        P (map-cocone-sequential-diagram c n y))
      ( coherence-fiberwise-cocone-dependent-sequential-diagram)

module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X) {P : X → UU l4}
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  where

  map-fiberwise-cocone-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n) →
    family-dependent-sequential-diagram B n y →
    P (map-cocone-sequential-diagram c n y)
  map-fiberwise-cocone-dependent-sequential-diagram = pr1 d

  coherence-map-fiberwise-cocone-dependent-sequential-diagram :
    coherence-fiberwise-cocone-dependent-sequential-diagram B c P
      ( map-fiberwise-cocone-dependent-sequential-diagram)
  coherence-map-fiberwise-cocone-dependent-sequential-diagram = pr2 d
```

### The total cocone of a fiberwise cocone

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X) {P : X → UU l4}
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  where

  total-cocone-fiberwise-cocone-dependent-sequential-diagram :
    cocone-sequential-diagram (total-sequential-diagram B) (Σ X P)
  pr1 total-cocone-fiberwise-cocone-dependent-sequential-diagram n =
    map-Σ P
      ( map-cocone-sequential-diagram c n)
      ( map-fiberwise-cocone-dependent-sequential-diagram B c d n)
  pr2 total-cocone-fiberwise-cocone-dependent-sequential-diagram n (y , z) =
    eq-pair-Σ
      ( coherence-cocone-sequential-diagram c n y)
      ( coherence-map-fiberwise-cocone-dependent-sequential-diagram B c d n y z)
```

### Transporting the universal property of the total cocone along identifications of fiberwise cocones

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X) {P : X → UU l4}
  where

  up-total-cocone-eq-fiberwise-cocone-dependent-sequential-diagram :
    {d d' : fiberwise-cocone-dependent-sequential-diagram B c P} → d ＝ d' →
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d) →
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d')
  up-total-cocone-eq-fiberwise-cocone-dependent-sequential-diagram refl up-d =
    up-d
```

### Postcomposing fiberwise cocones with families of maps

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X)
  {P : X → UU l4} {P' : X → UU l5}
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  where

  fiberwise-cocone-map-dependent-sequential-diagram :
    ((x : X) → P x → P' x) →
    fiberwise-cocone-dependent-sequential-diagram B c P'
  pr1 (fiberwise-cocone-map-dependent-sequential-diagram f) n y z =
    f ( map-cocone-sequential-diagram c n y)
      ( map-fiberwise-cocone-dependent-sequential-diagram B c d n y z)
  pr2 (fiberwise-cocone-map-dependent-sequential-diagram f) n y z =
    ( inv-preserves-tr f
      ( coherence-cocone-sequential-diagram c n y)
      ( map-fiberwise-cocone-dependent-sequential-diagram B c d n y z)) ∙
    ( ap
      ( f (map-cocone-sequential-diagram c (succ-ℕ n) _))
      ( coherence-map-fiberwise-cocone-dependent-sequential-diagram B c d n y
        ( z)))
```

## Properties

### The total cocone of a postcomposed fiberwise cocone

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {P : X → UU l2} {P' : X → UU l3}
  (f : (x : X) → P x → P' x)
  where

  compute-ap-tot-eq-pair-Σ :
    {x x' : X} (p : x ＝ x') {u : P x} {u' : P x'} (q : tr P p u ＝ u') →
    ap (tot f) (eq-pair-Σ p q) ＝
    eq-pair-Σ p (inv-preserves-tr f p u ∙ ap (f x') q)
  compute-ap-tot-eq-pair-Σ refl refl = refl

module _
  {l1 l2 l3 l4 l5 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X)
  {P : X → UU l4} {P' : X → UU l5}
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  (f : (x : X) → P x → P' x)
  where

  htpy-cocone-map-total-cocone-fiberwise-cocone-dependent-sequential-diagram :
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d)
        ( tot f))
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
        ( fiberwise-cocone-map-dependent-sequential-diagram B c d f))
  pr1
    htpy-cocone-map-total-cocone-fiberwise-cocone-dependent-sequential-diagram
    n =
    refl-htpy
  pr2
    htpy-cocone-map-total-cocone-fiberwise-cocone-dependent-sequential-diagram
    n (y , z) =
    ( right-unit) ∙
    ( compute-ap-tot-eq-pair-Σ f
      ( coherence-cocone-sequential-diagram c n y)
      ( coherence-map-fiberwise-cocone-dependent-sequential-diagram B c d n y
        ( z)))
```

### Fiberwise cocones are dependent cocones over the total cocone

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {P : X → UU l2} (P' : X → UU l3)
  where

  compute-tr-pr1-eq-pair-Σ :
    {x x' : X} (p : x ＝ x') {u : P x} {u' : P x'} (q : tr P p u ＝ u')
    (v : P' x) →
    tr (P' ∘ pr1) (eq-pair-Σ p q) v ＝ tr P' p v
  compute-tr-pr1-eq-pair-Σ refl refl v = refl

  compute-apd-ind-Σ-eq-pair-Σ :
    (f : (x : X) → P x → P' x)
    {x x' : X} (p : x ＝ x') {u : P x} {u' : P x'} (q : tr P p u ＝ u') →
    apd (ind-Σ f) (eq-pair-Σ p q) ＝
    ( compute-tr-pr1-eq-pair-Σ p q (f x u)) ∙
    ( inv-preserves-tr f p u ∙ ap (f x') q)
  compute-apd-ind-Σ-eq-pair-Σ f refl refl = refl

module _
  {l1 l2 l3 l4 l5 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X)
  {P : X → UU l4} (P' : X → UU l5)
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  where

  dependent-cocone-fiberwise-cocone-dependent-sequential-diagram :
    fiberwise-cocone-dependent-sequential-diagram B c P' →
    dependent-cocone-sequential-diagram
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d)
      ( P' ∘ pr1)
  pr1 (dependent-cocone-fiberwise-cocone-dependent-sequential-diagram d') n =
    ind-Σ (map-fiberwise-cocone-dependent-sequential-diagram B c d' n)
  pr2
    ( dependent-cocone-fiberwise-cocone-dependent-sequential-diagram d')
    n (y , z) =
    ( compute-tr-pr1-eq-pair-Σ P'
      ( coherence-cocone-sequential-diagram c n y)
      ( coherence-map-fiberwise-cocone-dependent-sequential-diagram B c d n y z)
      ( map-fiberwise-cocone-dependent-sequential-diagram B c d' n y z)) ∙
    ( coherence-map-fiberwise-cocone-dependent-sequential-diagram B c d' n y z)

  fiberwise-cocone-dependent-cocone-dependent-sequential-diagram :
    dependent-cocone-sequential-diagram
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d)
      ( P' ∘ pr1) →
    fiberwise-cocone-dependent-sequential-diagram B c P'
  pr1 (fiberwise-cocone-dependent-cocone-dependent-sequential-diagram e) n y z =
    map-dependent-cocone-sequential-diagram (P' ∘ pr1) e n (y , z)
  pr2 (fiberwise-cocone-dependent-cocone-dependent-sequential-diagram e) n y z =
    ( inv
      ( compute-tr-pr1-eq-pair-Σ P'
        ( coherence-cocone-sequential-diagram c n y)
        ( coherence-map-fiberwise-cocone-dependent-sequential-diagram B c d n y
          ( z))
        ( map-dependent-cocone-sequential-diagram (P' ∘ pr1) e n (y , z)))) ∙
    ( coherence-triangle-dependent-cocone-sequential-diagram (P' ∘ pr1) e n
      ( y , z))

  abstract
    is-equiv-dependent-cocone-fiberwise-cocone-dependent-sequential-diagram :
      is-equiv dependent-cocone-fiberwise-cocone-dependent-sequential-diagram
    is-equiv-dependent-cocone-fiberwise-cocone-dependent-sequential-diagram =
      is-equiv-is-invertible
        ( fiberwise-cocone-dependent-cocone-dependent-sequential-diagram)
        ( λ e →
          eq-pair-eq-fiber
            ( eq-htpy
              ( λ n →
                eq-htpy
                  ( λ (y , z) →
                    is-section-inv-concat
                      ( compute-tr-pr1-eq-pair-Σ P'
                        ( coherence-cocone-sequential-diagram c n y)
                        ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                          B c d n y z)
                        ( map-dependent-cocone-sequential-diagram
                          ( P' ∘ pr1)
                          ( e)
                          ( n)
                          ( y , z)))
                      ( coherence-triangle-dependent-cocone-sequential-diagram
                        ( P' ∘ pr1)
                        ( e)
                        ( n)
                        ( y , z))))))
        ( λ d' →
          eq-pair-eq-fiber
            ( eq-htpy
              ( λ n →
                eq-htpy
                  ( λ y →
                    eq-htpy
                      ( λ z →
                        is-retraction-inv-concat
                          ( compute-tr-pr1-eq-pair-Σ P'
                            ( coherence-cocone-sequential-diagram c n y)
                            ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                              B c d n y z)
                            ( map-fiberwise-cocone-dependent-sequential-diagram
                              B c d' n y z))
                          ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                            B c d' n y z))))))

  triangle-dependent-cocone-fiberwise-cocone-map-dependent-sequential-diagram :
    ( dependent-cocone-map-sequential-diagram
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d)
      ( P' ∘ pr1)) ∘
    ( ind-Σ) ~
    ( dependent-cocone-fiberwise-cocone-dependent-sequential-diagram) ∘
    ( fiberwise-cocone-map-dependent-sequential-diagram B c d)
  triangle-dependent-cocone-fiberwise-cocone-map-dependent-sequential-diagram
    f =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ n →
          eq-htpy
            ( λ (y , z) →
              compute-apd-ind-Σ-eq-pair-Σ P' f
                ( coherence-cocone-sequential-diagram c n y)
                ( coherence-map-fiberwise-cocone-dependent-sequential-diagram
                  B c d n y z))))
```

### The universal property of fiberwise colimits

If the total cocone of a fiberwise cocone with vertex `P` is a sequential
colimit, then postcomposition is an equivalence from the families of maps
`(x : X) → P x → P' x` to the fiberwise cocones with vertex `P'`.

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X)
  {P : X → UU l4} (P' : X → UU l5)
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  (up-d :
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d))
  where

  abstract
    is-equiv-fiberwise-cocone-map-dependent-sequential-diagram :
      is-equiv
        ( fiberwise-cocone-map-dependent-sequential-diagram B c {P' = P'} d)
    is-equiv-fiberwise-cocone-map-dependent-sequential-diagram =
      is-equiv-top-map-triangle
        ( ( dependent-cocone-map-sequential-diagram
            ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d)
            ( P' ∘ pr1)) ∘
          ( ind-Σ))
        ( dependent-cocone-fiberwise-cocone-dependent-sequential-diagram B c P'
          ( d))
        ( fiberwise-cocone-map-dependent-sequential-diagram B c d)
        ( triangle-dependent-cocone-fiberwise-cocone-map-dependent-sequential-diagram
          B c P' d)
        ( is-equiv-dependent-cocone-fiberwise-cocone-dependent-sequential-diagram
          B c P' d)
        ( is-equiv-comp _ _
          ( is-equiv-ind-Σ)
          ( dependent-universal-property-universal-property-sequential-colimit
            ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d)
            ( up-d)
            ( P' ∘ pr1)))
```

### Fiberwise colimits are unique

Consider two fiberwise cocones `d` and `d'` under `B` over `c` with vertices `P`
and `P'`, whose total cocones are sequential colimits. Then there is a unique
family of maps `f : (x : X) → P x → P' x` such that `f ∘ d ＝ d'`, and it is a
family of equivalences.

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} (c : cocone-sequential-diagram A X)
  {P : X → UU l4} {P' : X → UU l5}
  (d : fiberwise-cocone-dependent-sequential-diagram B c P)
  (up-d :
    universal-property-sequential-colimit
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d))
  (d' : fiberwise-cocone-dependent-sequential-diagram B c P')
  where

  map-universal-property-fiberwise-cocone-dependent-sequential-diagram :
    (x : X) → P x → P' x
  map-universal-property-fiberwise-cocone-dependent-sequential-diagram =
    map-inv-is-equiv
      ( is-equiv-fiberwise-cocone-map-dependent-sequential-diagram B c P' d
        ( up-d))
      ( d')

  compute-map-universal-property-fiberwise-cocone-dependent-sequential-diagram :
    fiberwise-cocone-map-dependent-sequential-diagram B c d
      ( map-universal-property-fiberwise-cocone-dependent-sequential-diagram) ＝
    d'
  compute-map-universal-property-fiberwise-cocone-dependent-sequential-diagram =
    is-section-map-inv-is-equiv
      ( is-equiv-fiberwise-cocone-map-dependent-sequential-diagram B c P' d
        ( up-d))
      ( d')

  abstract
    is-fiberwise-equiv-map-universal-property-fiberwise-cocone-dependent-sequential-diagram :
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d') →
      (x : X) →
      is-equiv
        ( map-universal-property-fiberwise-cocone-dependent-sequential-diagram
          ( x))
    is-fiberwise-equiv-map-universal-property-fiberwise-cocone-dependent-sequential-diagram
      up-d' =
      is-fiberwise-equiv-is-equiv-tot
        ( is-equiv-universal-property-sequential-colimit-universal-property-sequential-colimit
          ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d)
          ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c d')
          ( tot
            ( map-universal-property-fiberwise-cocone-dependent-sequential-diagram))
          ( tr
            ( λ t →
              htpy-cocone-sequential-diagram
                ( cocone-map-sequential-diagram
                  ( total-cocone-fiberwise-cocone-dependent-sequential-diagram
                    B c d)
                  ( tot
                    ( map-universal-property-fiberwise-cocone-dependent-sequential-diagram)))
                ( total-cocone-fiberwise-cocone-dependent-sequential-diagram
                  B c t))
            ( compute-map-universal-property-fiberwise-cocone-dependent-sequential-diagram)
            ( htpy-cocone-map-total-cocone-fiberwise-cocone-dependent-sequential-diagram
              B c d
              ( map-universal-property-fiberwise-cocone-dependent-sequential-diagram)))
          ( up-d)
          ( up-d'))
```
