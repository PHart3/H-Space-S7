# Eilenberg–Mac Lane spaces of abelian groups

```agda
module synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.embeddings
open import foundation.equivalences
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.propositional-maps
open import foundation.sets
open import foundation.truncated-maps
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.truncations
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.concrete-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.torsors

open import structured-types.pointed-equivalences
open import structured-types.pointed-maps
open import structured-types.pointed-types
open import structured-types.truncations-pointed-types

open import synthetic-homotopy-theory.banded-types
open import synthetic-homotopy-theory.eckmann-hilton-argument
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.iterated-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.looping-pointed-maps
open import synthetic-homotopy-theory.pointed-maps-connected-types
open import synthetic-homotopy-theory.pointed-maps-realizing-homomorphisms-abelian-groups
open import synthetic-homotopy-theory.suspensions-of-pointed-types
open import synthetic-homotopy-theory.suspensions-of-types
open import synthetic-homotopy-theory.truncated-suspensions-loop-spaces
```

</details>

## Idea

Let `A` be an [abelian group](group-theory.abelian-groups.md). The
{{#concept "Eilenberg–Mac Lane spaces" Disambiguation="of an abelian group" Agda=eilenberg-mac-lane-space-Ab}}
`K(A , n)` for `n ≥ 1` are defined recursively:

- `K(A , 1)` is the type of [`A`-torsors](group-theory.torsors.md), pointed at
  the principal torsor.
- `K(A , n+1)` is the `(n+1)`-[truncation](foundation.truncations.md) of the
  [suspension](synthetic-homotopy-theory.suspensions-of-pointed-types.md) of
  `K(A , n)`.

The pointed type `K(A , n)` is `(n-1)`-connected and `n`-truncated, and there
are [pointed equivalences](structured-types.pointed-equivalences.md)

```text
  Ω K(A , n+1) ≃∗ K(A , n).
```

Indeed, `K(A , n)` has merely central loops, so its type of
[banded types](synthetic-homotopy-theory.banded-types.md) is a delooping, and
every such delooping is the
[truncated suspension](synthetic-homotopy-theory.truncated-suspensions-loop-spaces.md).

In the formalization the Eilenberg–Mac Lane spaces are indexed from zero:
`eilenberg-mac-lane-space-Ab A n` is the space `K(A , n+1)`.

## Definitions

```agda
module _
  {l : Level} (A : Ab l)
  where

  eilenberg-mac-lane-space-Ab : ℕ → Pointed-Type (lsuc l)
  eilenberg-mac-lane-space-Ab zero-ℕ =
    ( Torsor-Group (group-Ab A) l , principal-Torsor-Group (group-Ab A))
  eilenberg-mac-lane-space-Ab (succ-ℕ n) =
    trunc-Pointed-Type
      ( truncation-level-ℕ (succ-ℕ (succ-ℕ n)))
      ( suspension-Pointed-Type (eilenberg-mac-lane-space-Ab n))

  type-eilenberg-mac-lane-space-Ab : ℕ → UU (lsuc l)
  type-eilenberg-mac-lane-space-Ab n =
    type-Pointed-Type (eilenberg-mac-lane-space-Ab n)
```

## Properties

### The Eilenberg–Mac Lane space `K(A , n+1)` is `n`-connected

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-connected-eilenberg-mac-lane-space-Ab :
      (n : ℕ) →
      is-connected (truncation-level-ℕ n) (type-eilenberg-mac-lane-space-Ab A n)
    is-connected-eilenberg-mac-lane-space-Ab zero-ℕ =
      is-0-connected-Torsor-Group (group-Ab A)
    is-connected-eilenberg-mac-lane-space-Ab (succ-ℕ n) =
      is-connected-type-trunc-succ-is-connected
        ( is-connected-succ-suspension-is-connected
          ( is-connected-eilenberg-mac-lane-space-Ab n))

    is-0-connected-eilenberg-mac-lane-space-Ab :
      (n : ℕ) → is-0-connected (type-eilenberg-mac-lane-space-Ab A n)
    is-0-connected-eilenberg-mac-lane-space-Ab n =
      is-0-connected-is-connected-truncation-level-ℕ n
        ( is-connected-eilenberg-mac-lane-space-Ab n)

    is-1-connected-eilenberg-mac-lane-space-Ab-succ :
      (n : ℕ) →
      is-connected one-𝕋 (type-eilenberg-mac-lane-space-Ab A (succ-ℕ n))
    is-1-connected-eilenberg-mac-lane-space-Ab-succ n =
      is-1-connected-is-connected-truncation-level-succ-ℕ n
        ( is-connected-eilenberg-mac-lane-space-Ab (succ-ℕ n))
```

### The Eilenberg–Mac Lane space `K(A , n+1)` is `(n+1)`-truncated

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-trunc-eilenberg-mac-lane-space-Ab :
      (n : ℕ) →
      is-trunc
        ( truncation-level-ℕ (succ-ℕ n))
        ( type-eilenberg-mac-lane-space-Ab A n)
    is-trunc-eilenberg-mac-lane-space-Ab zero-ℕ =
      is-1-type-classifying-type-Concrete-Group
        ( concrete-group-Group (group-Ab A))
    is-trunc-eilenberg-mac-lane-space-Ab (succ-ℕ n) = is-trunc-type-trunc
```

### Concatenation of loops in `K(A , 1)` is commutative

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    commutative-concat-Ω-eilenberg-mac-lane-space-Ab-zero :
      (p q : type-Ω (eilenberg-mac-lane-space-Ab A zero-ℕ)) → p ∙ q ＝ q ∙ p
    commutative-concat-Ω-eilenberg-mac-lane-space-Ab-zero p q =
      is-injective-equiv
        ( equiv-Eq-equiv-Torsor-Group
          ( group-Ab A)
          ( principal-Torsor-Group (group-Ab A)))
        ( ( preserves-mul-equiv-Eq-equiv-Torsor-Group (group-Ab A) {p} {q}) ∙
          ( commutative-add-Ab A _ _) ∙
          ( inv
            ( preserves-mul-equiv-Eq-equiv-Torsor-Group (group-Ab A) {q} {p})))
```

### The Eilenberg–Mac Lane spaces have merely central loops

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    has-merely-central-loops-eilenberg-mac-lane-space-Ab :
      (n : ℕ) →
      has-merely-central-loops-Pointed-Type (eilenberg-mac-lane-space-Ab A n)
    has-merely-central-loops-eilenberg-mac-lane-space-Ab zero-ℕ =
      has-merely-central-loops-commutative-concat-Ω
        ( eilenberg-mac-lane-space-Ab A zero-ℕ)
        ( is-0-connected-eilenberg-mac-lane-space-Ab A zero-ℕ)
        ( is-trunc-eilenberg-mac-lane-space-Ab A zero-ℕ)
        ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab-zero A)
    has-merely-central-loops-eilenberg-mac-lane-space-Ab (succ-ℕ n) =
      has-merely-central-loops-is-0-connected-Ω
        ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
        ( is-0-connected-is-connected-truncation-level-ℕ n
          ( is-connected-eq-is-connected
            ( is-connected-eilenberg-mac-lane-space-Ab A (succ-ℕ n))))

    is-set-pointed-endomap-eilenberg-mac-lane-space-Ab :
      (n : ℕ) →
      is-set
        ( eilenberg-mac-lane-space-Ab A n →∗ eilenberg-mac-lane-space-Ab A n)
    is-set-pointed-endomap-eilenberg-mac-lane-space-Ab n =
      is-set-pointed-map-is-connected-is-trunc
        ( truncation-level-minus-one-ℕ n)
        ( eilenberg-mac-lane-space-Ab A n)
        ( eilenberg-mac-lane-space-Ab A n)
        ( is-connected-eilenberg-mac-lane-space-Ab A n)
        ( is-trunc-eilenberg-mac-lane-space-Ab A n)
```

### The loop space of `K(A , n+1)` is `K(A , n)`

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  pointed-equiv-Ω-banded-type-eilenberg-mac-lane-space-Ab :
    Ω (banded-type-Pointed-Type (eilenberg-mac-lane-space-Ab A n)) ≃∗
    eilenberg-mac-lane-space-Ab A n
  pointed-equiv-Ω-banded-type-eilenberg-mac-lane-space-Ab =
    pointed-equiv-Ω-banded-type
      ( eilenberg-mac-lane-space-Ab A n)
      ( is-0-connected-eilenberg-mac-lane-space-Ab A n)
      ( is-set-pointed-endomap-eilenberg-mac-lane-space-Ab A n)
      ( has-merely-central-loops-eilenberg-mac-lane-space-Ab A n)

  pointed-equiv-Ω-eilenberg-mac-lane-space-Ab :
    Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)) ≃∗
    eilenberg-mac-lane-space-Ab A n
  pointed-equiv-Ω-eilenberg-mac-lane-space-Ab =
    pointed-equiv-Ω-trunc-suspension-delooping
      ( truncation-level-minus-one-ℕ n)
      ( eilenberg-mac-lane-space-Ab A n)
      ( banded-type-Pointed-Type (eilenberg-mac-lane-space-Ab A n))
      ( inv-pointed-equiv
        ( pointed-equiv-Ω-banded-type-eilenberg-mac-lane-space-Ab))
      ( is-0-connected-banded-type (eilenberg-mac-lane-space-Ab A n))
      ( is-0-connected-equiv
        ( equiv-pointed-equiv
          ( pointed-equiv-Ω-banded-type-eilenberg-mac-lane-space-Ab))
        ( is-0-connected-eilenberg-mac-lane-space-Ab A n))
      ( is-connected-equiv
        ( equiv-pointed-equiv
          ( pointed-equiv-Ω-banded-type-eilenberg-mac-lane-space-Ab))
        ( is-connected-eilenberg-mac-lane-space-Ab A n))
      ( is-trunc-succ-is-trunc-Id-is-0-connected
        ( truncation-level-ℕ (succ-ℕ n))
        ( point-banded-type (eilenberg-mac-lane-space-Ab A n))
        ( is-0-connected-banded-type (eilenberg-mac-lane-space-Ab A n))
        ( is-trunc-equiv
          ( truncation-level-ℕ (succ-ℕ n))
          ( type-eilenberg-mac-lane-space-Ab A n)
          ( equiv-pointed-equiv
            ( pointed-equiv-Ω-banded-type-eilenberg-mac-lane-space-Ab))
          ( is-trunc-eilenberg-mac-lane-space-Ab A n)))
```

### The type of `(n+1)`-fold loops of `K(A , n+1)` is `A`

The equivalence maps concatenation of loops to addition in `A`.

```agda
module _
  {l : Level} (A : Ab l)
  where

  map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab :
    (n : ℕ) →
    type-Ω (iterated-loop-space' n (eilenberg-mac-lane-space-Ab A n)) →
    type-Ab A
  map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab zero-ℕ =
    map-equiv
      ( equiv-Eq-equiv-Torsor-Group
        ( group-Ab A)
        ( principal-Torsor-Group (group-Ab A)))
  map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab (succ-ℕ n) =
    ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n) ∘
    ( map-Ω
      ( pointed-map-iterated-loop-space' n
        ( pointed-map-pointed-equiv
          ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))))

  abstract
    is-equiv-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab :
      (n : ℕ) →
      is-equiv (map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n)
    is-equiv-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab zero-ℕ =
      is-equiv-map-equiv
        ( equiv-Eq-equiv-Torsor-Group
          ( group-Ab A)
          ( principal-Torsor-Group (group-Ab A)))
    is-equiv-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab (succ-ℕ n) =
      is-equiv-comp
        ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n)
        ( map-Ω
          ( pointed-map-iterated-loop-space' n
            ( pointed-map-pointed-equiv
              ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))))
        ( is-equiv-map-Ω-pointed-map-iterated-loop-space' n
          ( pointed-map-pointed-equiv
            ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
          ( is-equiv-map-pointed-equiv
            ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n)))
        ( is-equiv-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n)

  equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab :
    (n : ℕ) →
    type-Ω (iterated-loop-space' n (eilenberg-mac-lane-space-Ab A n)) ≃
    type-Ab A
  equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n =
    ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n ,
      is-equiv-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n)

  abstract
    preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab :
      (n : ℕ)
      (p q :
        type-Ω (iterated-loop-space' n (eilenberg-mac-lane-space-Ab A n))) →
      map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n (p ∙ q) ＝
      add-Ab A
        ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n p)
        ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n q)
    preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab
      zero-ℕ p q =
      preserves-mul-equiv-Eq-equiv-Torsor-Group (group-Ab A) {p} {q}
    preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab
      ( succ-ℕ n) p q =
      ( ap
        ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n)
        ( preserves-mul-map-Ω
          ( pointed-map-iterated-loop-space' n
            ( pointed-map-pointed-equiv
              ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))))) ∙
      ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab n
        ( _)
        ( _))
```

### The functorial action of Eilenberg–Mac Lane spaces on homomorphisms

```agda
module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (f : hom-Ab A B) (n : ℕ)
  where

  pointed-map-hom-eilenberg-mac-lane-space-Ab :
    eilenberg-mac-lane-space-Ab A n →∗ eilenberg-mac-lane-space-Ab B n
  pointed-map-hom-eilenberg-mac-lane-space-Ab =
    pointed-map-hom-Ab-iterated-Ω n
      ( eilenberg-mac-lane-space-Ab A n)
      ( A)
      ( eilenberg-mac-lane-space-Ab B n)
      ( B)
      ( is-connected-eilenberg-mac-lane-space-Ab A n)
      ( is-trunc-eilenberg-mac-lane-space-Ab B n)
      ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
      ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
      ( f)

  map-hom-eilenberg-mac-lane-space-Ab :
    type-eilenberg-mac-lane-space-Ab A n → type-eilenberg-mac-lane-space-Ab B n
  map-hom-eilenberg-mac-lane-space-Ab =
    map-pointed-map pointed-map-hom-eilenberg-mac-lane-space-Ab

  compute-map-Ω-pointed-map-hom-eilenberg-mac-lane-space-Ab :
    (p : type-Ω (iterated-loop-space' n (eilenberg-mac-lane-space-Ab A n))) →
    map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n
      ( map-Ω
        ( pointed-map-iterated-loop-space' n
          ( pointed-map-hom-eilenberg-mac-lane-space-Ab))
        ( p)) ＝
    map-hom-Ab A B f
      ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n p)
  compute-map-Ω-pointed-map-hom-eilenberg-mac-lane-space-Ab =
    compute-map-Ω-pointed-map-hom-Ab-iterated-Ω n
      ( eilenberg-mac-lane-space-Ab A n)
      ( A)
      ( eilenberg-mac-lane-space-Ab B n)
      ( B)
      ( is-connected-eilenberg-mac-lane-space-Ab A n)
      ( is-trunc-eilenberg-mac-lane-space-Ab B n)
      ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
      ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
      ( f)
```

### The functorial action of Eilenberg–Mac Lane spaces is compatible with the equivalences `Ω K(A , n+1) ≃∗ K(A , n)`

```agda
module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (f : hom-Ab A B) (n : ℕ)
  where

  abstract
    naturality-pointed-equiv-Ω-eilenberg-mac-lane-space-Ab :
      ( pointed-map-pointed-equiv
        ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab B n)) ∘∗
      ( pointed-map-Ω
        ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B f (succ-ℕ n))) ＝
      ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B f n) ∘∗
      ( pointed-map-pointed-equiv
        ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
    naturality-pointed-equiv-Ω-eilenberg-mac-lane-space-Ab =
      eq-pointed-map-htpy-map-Ω-pointed-map-iterated-loop-space' n
        ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
        ( eilenberg-mac-lane-space-Ab B n)
        ( is-connected-eq-is-connected
          ( is-connected-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
        ( is-trunc-eilenberg-mac-lane-space-Ab B n)
        ( _)
        ( _)
        ( λ p →
          is-injective-is-equiv
            ( is-equiv-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab
              ( B)
              ( n))
            ( ( ap
                ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
                ( preserves-comp-map-Ω-pointed-map-iterated-loop-space' n
                  ( pointed-map-pointed-equiv
                    ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab B n))
                  ( pointed-map-Ω
                    ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B f
                      ( succ-ℕ n)))
                  ( p))) ∙
              ( compute-map-Ω-pointed-map-hom-eilenberg-mac-lane-space-Ab A B f
                ( succ-ℕ n)
                ( p)) ∙
              ( inv
                ( ( ap
                    ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
                    ( preserves-comp-map-Ω-pointed-map-iterated-loop-space' n
                      ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B f n)
                      ( pointed-map-pointed-equiv
                        ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
                      ( p))) ∙
                  ( compute-map-Ω-pointed-map-hom-eilenberg-mac-lane-space-Ab
                    ( A)
                    ( B)
                    ( f)
                    ( n)
                    ( _))))))

  htpy-naturality-pointed-equiv-Ω-eilenberg-mac-lane-space-Ab :
    ( map-pointed-equiv (pointed-equiv-Ω-eilenberg-mac-lane-space-Ab B n)) ∘
    ( map-Ω (pointed-map-hom-eilenberg-mac-lane-space-Ab A B f (succ-ℕ n))) ~
    ( map-hom-eilenberg-mac-lane-space-Ab A B f n) ∘
    ( map-pointed-equiv (pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
  htpy-naturality-pointed-equiv-Ω-eilenberg-mac-lane-space-Ab =
    htpy-eq
      ( ap
        ( map-pointed-map)
        ( naturality-pointed-equiv-Ω-eilenberg-mac-lane-space-Ab))
```

### Recognition of Eilenberg–Mac Lane spaces

Consider an `n`-connected pointed type `X` and an equivalence from its type of
`(n+1)`-fold loops to the underlying type of an abelian group `A` that maps
concatenation to addition. Then `X` is pointed equivalent to `K(A , n+1)`.

```agda
module _
  {l1 l2 : Level} (n : ℕ) (X : Pointed-Type l1) (A : Ab l2)
  (H : is-connected (truncation-level-ℕ n) (type-Pointed-Type X))
  (τ : type-Ω (iterated-loop-space' n X) ≃ type-Ab A)
  (μ :
    (p q : type-Ω (iterated-loop-space' n X)) →
    map-equiv τ (p ∙ q) ＝ add-Ab A (map-equiv τ p) (map-equiv τ q))
  where

  pointed-map-eilenberg-mac-lane-space-is-connected :
    X →∗ eilenberg-mac-lane-space-Ab A n
  pointed-map-eilenberg-mac-lane-space-is-connected =
    pointed-map-hom-Ab-iterated-Ω n X A
      ( eilenberg-mac-lane-space-Ab A n)
      ( A)
      ( H)
      ( is-trunc-eilenberg-mac-lane-space-Ab A n)
      ( τ)
      ( μ)
      ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( id-hom-Ab A)

  is-equiv-map-pointed-map-eilenberg-mac-lane-space-is-connected :
    is-equiv (map-pointed-map pointed-map-eilenberg-mac-lane-space-is-connected)
  is-equiv-map-pointed-map-eilenberg-mac-lane-space-is-connected =
    is-equiv-map-pointed-map-hom-Ab-iterated-Ω n X A
      ( eilenberg-mac-lane-space-Ab A n)
      ( A)
      ( H)
      ( is-trunc-eilenberg-mac-lane-space-Ab A n)
      ( τ)
      ( μ)
      ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
      ( id-hom-Ab A)
      ( is-connected-eilenberg-mac-lane-space-Ab A n)
      ( is-equiv-id)

  pointed-equiv-eilenberg-mac-lane-space-is-connected :
    X ≃∗ eilenberg-mac-lane-space-Ab A n
  pr1 pointed-equiv-eilenberg-mac-lane-space-is-connected =
    ( map-pointed-map pointed-map-eilenberg-mac-lane-space-is-connected ,
      is-equiv-map-pointed-map-eilenberg-mac-lane-space-is-connected)
  pr2 pointed-equiv-eilenberg-mac-lane-space-is-connected =
    preserves-point-pointed-map
      ( pointed-map-eilenberg-mac-lane-space-is-connected)
```

### Concatenation of loops in `K(A , n+2)` is commutative

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    commutative-concat-Ω-eilenberg-mac-lane-space-Ab-succ :
      (p q : type-Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n))) →
      p ∙ q ＝ q ∙ p
    commutative-concat-Ω-eilenberg-mac-lane-space-Ab-succ p q =
      is-injective-is-equiv
        ( is-equiv-map-Ω-pointed-map-iterated-loop-space' 0
          ( pointed-map-inv-pointed-equiv
            ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
          ( is-equiv-map-inv-equiv
            ( equiv-pointed-equiv
              ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))))
        ( ( preserves-mul-map-Ω
            ( pointed-map-inv-pointed-equiv
              ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
            { p}
            { q}) ∙
          ( eckmann-hilton-Ω²
            { A = eilenberg-mac-lane-space-Ab A (succ-ℕ (succ-ℕ n))}
            ( map-Ω
              ( pointed-map-inv-pointed-equiv
                ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
              ( p))
            ( map-Ω
              ( pointed-map-inv-pointed-equiv
                ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
              ( q))) ∙
          ( inv
            ( preserves-mul-map-Ω
              ( pointed-map-inv-pointed-equiv
                ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
              { q}
              { p})))
```

```agda
module _
  {l : Level} (A : Ab l)
  where

  commutative-concat-Ω-eilenberg-mac-lane-space-Ab :
    (n : ℕ) (p q : type-Ω (eilenberg-mac-lane-space-Ab A n)) → p ∙ q ＝ q ∙ p
  commutative-concat-Ω-eilenberg-mac-lane-space-Ab zero-ℕ =
    commutative-concat-Ω-eilenberg-mac-lane-space-Ab-zero A
  commutative-concat-Ω-eilenberg-mac-lane-space-Ab (succ-ℕ n) =
    commutative-concat-Ω-eilenberg-mac-lane-space-Ab-succ A n
```

### The map `K(A , 2) → K(B , 2)` induced by an injective homomorphism is 1-truncated

```agda
module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (f : hom-Ab A B)
  (H : is-injective (map-hom-Ab A B f))
  where

  abstract
    is-emb-map-Ω-pointed-map-iterated-loop-space'-hom-eilenberg-mac-lane-space-Ab :
      (n : ℕ) →
      is-emb
        ( map-Ω
          ( pointed-map-iterated-loop-space' n
            ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B f n)))
    is-emb-map-Ω-pointed-map-iterated-loop-space'-hom-eilenberg-mac-lane-space-Ab
      n =
      is-emb-is-injective
        ( is-set-equiv
          ( type-Ab B)
          ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
          ( is-set-type-Ab B))
        ( λ {p} {q} r →
          is-injective-equiv
            ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A n)
            ( H
              ( ( inv
                  ( compute-map-Ω-pointed-map-hom-eilenberg-mac-lane-space-Ab
                    A B f n p)) ∙
                ( ap
                  ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B n)
                  ( r)) ∙
                ( compute-map-Ω-pointed-map-hom-eilenberg-mac-lane-space-Ab
                  A B f n q))))

    is-1-truncated-map-map-hom-eilenberg-mac-lane-space-Ab-one :
      is-trunc-map one-𝕋 (map-hom-eilenberg-mac-lane-space-Ab A B f 1)
    is-1-truncated-map-map-hom-eilenberg-mac-lane-space-Ab-one =
      is-trunc-map-succ-is-trunc-map-map-Ω-is-0-connected zero-𝕋
        ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B f 1)
        ( is-0-connected-eilenberg-mac-lane-space-Ab A 1)
        ( is-trunc-map-succ-is-trunc-map-map-Ω-is-0-connected neg-one-𝕋
          ( pointed-map-Ω (pointed-map-hom-eilenberg-mac-lane-space-Ab A B f 1))
          ( is-connected-eq-is-connected
            ( is-1-connected-eilenberg-mac-lane-space-Ab-succ A 0))
          ( is-prop-map-is-emb
            ( is-emb-map-Ω-pointed-map-iterated-loop-space'-hom-eilenberg-mac-lane-space-Ab
              ( 1))))
```
