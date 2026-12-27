# Iterated loop spaces

```agda
module synthetic-homotopy-theory.iterated-loop-spaces where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.iterating-functions
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.universe-levels

open import foundation-core.iterated-successors-truncation-levels

open import structured-types.h-spaces
open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
```

</details>

## Idea

The
{{#concept "iterated loop space" Disambiguation="of a pointed type" Agda=iterated-loop-space}}
`ΩⁿA` of a [pointed type](structured-types.pointed-types.md) `A` is obtained by
[iteratively](foundation.iterating-functions.md) applying the
[loop space](synthetic-homotopy-theory.loop-spaces.md) operation `Ω` to `A`.

## Definitions

### Iterated loop spaces

```agda
module _
  {l : Level}
  where

  iterated-loop-space : ℕ → Pointed-Type l → Pointed-Type l
  iterated-loop-space n = iterate n Ω

  type-iterated-loop-space : ℕ → Pointed-Type l → UU l
  type-iterated-loop-space n A = type-Pointed-Type (iterated-loop-space n A)

  point-iterated-loop-space :
    (n : ℕ) (A : Pointed-Type l) → type-iterated-loop-space n A
  point-iterated-loop-space n A = point-Pointed-Type (iterated-loop-space n A)
```

### Iterated loop spaces of loop spaces

There is a second way to iterate the loop space operation, by recursion on the
inside: `Ω'⁰ A := A` and `Ω'ⁿ⁺¹ A := Ω'ⁿ (Ω A)`. It is convenient for proofs by
induction that first pass to the loop space.

```agda
module _
  {l : Level}
  where

  iterated-loop-space' : ℕ → Pointed-Type l → Pointed-Type l
  iterated-loop-space' n = iterate' n Ω

  type-iterated-loop-space' : ℕ → Pointed-Type l → UU l
  type-iterated-loop-space' n A = type-Pointed-Type (iterated-loop-space' n A)

  point-iterated-loop-space' :
    (n : ℕ) (A : Pointed-Type l) → type-iterated-loop-space' n A
  point-iterated-loop-space' n A =
    point-Pointed-Type (iterated-loop-space' n A)
```

### The functorial action of iterated loop spaces of loop spaces

```agda
pointed-map-iterated-loop-space' :
  {l1 l2 : Level} (n : ℕ) {A : Pointed-Type l1} {B : Pointed-Type l2} →
  (A →∗ B) → iterated-loop-space' n A →∗ iterated-loop-space' n B
pointed-map-iterated-loop-space' zero-ℕ f = f
pointed-map-iterated-loop-space' (succ-ℕ n) f =
  pointed-map-iterated-loop-space' n (pointed-map-Ω f)
```

### The functorial action of iterated loop spaces of loop spaces preserves composition

```agda
preserves-comp-pointed-map-iterated-loop-space' :
  {l1 l2 l3 : Level} (n : ℕ)
  {A : Pointed-Type l1} {B : Pointed-Type l2} {C : Pointed-Type l3}
  (g : B →∗ C) (f : A →∗ B) →
  pointed-map-iterated-loop-space' n (g ∘∗ f) ＝
  pointed-map-iterated-loop-space' n g ∘∗ pointed-map-iterated-loop-space' n f
preserves-comp-pointed-map-iterated-loop-space' zero-ℕ g f = refl
preserves-comp-pointed-map-iterated-loop-space' (succ-ℕ n) g f =
  ( ap
    ( pointed-map-iterated-loop-space' n)
    ( eq-pointed-htpy
      ( pointed-map-Ω (g ∘∗ f))
      ( pointed-map-Ω g ∘∗ pointed-map-Ω f)
      ( preserves-comp-pointed-map-Ω g f))) ∙
  ( preserves-comp-pointed-map-iterated-loop-space' n
    ( pointed-map-Ω g)
    ( pointed-map-Ω f))

module _
  {l1 l2 l3 : Level} (n : ℕ)
  {A : Pointed-Type l1} {B : Pointed-Type l2} {C : Pointed-Type l3}
  where

  preserves-comp-map-Ω-pointed-map-iterated-loop-space' :
    (g : B →∗ C) (f : A →∗ B) →
    map-Ω (pointed-map-iterated-loop-space' n (g ∘∗ f)) ~
    map-Ω (pointed-map-iterated-loop-space' n g) ∘
    map-Ω (pointed-map-iterated-loop-space' n f)
  preserves-comp-map-Ω-pointed-map-iterated-loop-space' g f p =
    ( ap
      ( λ h → map-Ω h p)
      ( preserves-comp-pointed-map-iterated-loop-space' n g f)) ∙
    ( preserves-comp-map-Ω
      ( pointed-map-iterated-loop-space' n g)
      ( pointed-map-iterated-loop-space' n f)
      ( p))
```

### The functorial action of iterated loop spaces of loop spaces preserves equivalences

```agda
abstract
  is-equiv-map-pointed-map-iterated-loop-space' :
    {l1 l2 : Level} (n : ℕ) {A : Pointed-Type l1} {B : Pointed-Type l2}
    (f : A →∗ B) → is-equiv (map-pointed-map f) →
    is-equiv (map-pointed-map (pointed-map-iterated-loop-space' n f))
  is-equiv-map-pointed-map-iterated-loop-space' zero-ℕ f H = H
  is-equiv-map-pointed-map-iterated-loop-space' (succ-ℕ n) f H =
    is-equiv-map-pointed-map-iterated-loop-space' n
      ( pointed-map-Ω f)
      ( is-equiv-map-equiv (equiv-Ω-pointed-equiv ((pr1 f , H) , pr2 f)))

  is-equiv-map-Ω-pointed-map-iterated-loop-space' :
    {l1 l2 : Level} (n : ℕ) {A : Pointed-Type l1} {B : Pointed-Type l2}
    (f : A →∗ B) → is-equiv (map-pointed-map f) →
    is-equiv (map-Ω (pointed-map-iterated-loop-space' n f))
  is-equiv-map-Ω-pointed-map-iterated-loop-space' n f H =
    is-equiv-map-equiv
      ( equiv-Ω-pointed-equiv
        ( ( map-pointed-map (pointed-map-iterated-loop-space' n f) ,
            is-equiv-map-pointed-map-iterated-loop-space' n f H) ,
          ( preserves-point-pointed-map
            ( pointed-map-iterated-loop-space' n f))))
```

### If `A` is `(n+1)`-truncated then `Ω'ⁿ A` is a 1-type

```agda
is-1-type-iterated-loop-space' :
  {l : Level} (n : ℕ) (A : Pointed-Type l) →
  is-trunc (truncation-level-ℕ (succ-ℕ n)) (type-Pointed-Type A) →
  is-1-type (type-iterated-loop-space' n A)
is-1-type-iterated-loop-space' zero-ℕ A H = H
is-1-type-iterated-loop-space' (succ-ℕ n) A H =
  is-1-type-iterated-loop-space' n (Ω A) (H _ _)
```

### Iterated loop spaces of H-spaces

```agda
module _
  {l : Level}
  where

  iterated-loop-space-H-Space : ℕ → H-Space l → H-Space l
  iterated-loop-space-H-Space zero-ℕ X = X
  iterated-loop-space-H-Space (succ-ℕ n) X =
    Ω-H-Space (iterated-loop-space n (pointed-type-H-Space X))
```

### If A is (𝑛+𝑘)-truncated then ΩⁿA is 𝑘-truncated

```agda
is-trunc-iterated-loop-space :
  {l : Level} (n : ℕ) (k : 𝕋) (A : Pointed-Type l) →
  is-trunc (iterate-succ-𝕋 n k) (type-Pointed-Type A) →
  is-trunc k (type-iterated-loop-space n A)
is-trunc-iterated-loop-space zero-ℕ k A H = H
is-trunc-iterated-loop-space (succ-ℕ n) k A H =
  is-trunc-Ω k
    ( iterated-loop-space n A)
    ( is-trunc-iterated-loop-space n (succ-𝕋 k) A H)
```

## See also

- [Double loop spaces](synthetic-homotopy-theory.double-loop-spaces.md)
- [Triple loop spaces](synthetic-homotopy-theory.triple-loop-spaces.md)

## External links

- [Loop space](https://www.wikidata.org/wiki/Q2066070) on Wikidata
- [Function iteration](https://www.wikidata.org/wiki/Q5254619) on Wikidata
