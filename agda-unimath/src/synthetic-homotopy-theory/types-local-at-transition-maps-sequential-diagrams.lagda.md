# Types local at the transition maps of a sequential diagram

```agda
module synthetic-homotopy-theory.types-local-at-transition-maps-sequential-diagrams where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.dependent-universal-property-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.identity-types
open import foundation.precomposition-functions
open import foundation.universe-levels

open import orthogonal-factorization-systems.types-local-at-maps

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)

```text
       a₀       a₁       a₂
  A₀ -----> A₁ -----> A₂ -----> ⋯
```

with
[sequential colimit](synthetic-homotopy-theory.universal-property-sequential-colimits.md)
`A∞`, and a type `Z` that is
[local](orthogonal-factorization-systems.types-local-at-maps.md) at every
transition map `aₙ`. Then `Z` is local at the first inclusion `i₀ : A₀ → A∞`.

Indeed, a map `A∞ → Z` is a
[cocone](synthetic-homotopy-theory.cocones-under-sequential-diagrams.md) with
vertex `Z`, which consists of maps `fₙ : Aₙ → Z` equipped with
[homotopies](foundation-core.homotopies.md) `fₙ ~ fₙ₊₁ ∘ aₙ`. Since `Z` is
local at `aₙ`, such a homotopy is an
[identification](foundation-core.identity-types.md) of `fₙ₊₁` with the unique
extension of `fₙ` along `aₙ`. Hence a cocone is determined by `f₀`, by the
[dependent universal property of the natural numbers](elementary-number-theory.dependent-universal-property-natural-numbers.md).

## Properties

### Cocones under a sequential diagram with vertex local at the transition maps are determined by their first map

```agda
module _
  {l1 l2 : Level} (A : sequential-diagram l1) (Z : UU l2)
  (H : (n : ℕ) → is-local (map-sequential-diagram A n) Z)
  where

  extension-is-local-sequential-diagram :
    (n : ℕ) →
    (family-sequential-diagram A n → Z) →
    (family-sequential-diagram A (succ-ℕ n) → Z)
  extension-is-local-sequential-diagram n = map-inv-is-equiv (H n)

  cocone-extension-is-local-sequential-diagram :
    structure-preserving-section-ℕ
      ( λ n → family-sequential-diagram A n → Z)
      ( extension-is-local-sequential-diagram) →
    cocone-sequential-diagram A Z
  pr1 (cocone-extension-is-local-sequential-diagram (h , E)) = h
  pr2 (cocone-extension-is-local-sequential-diagram (h , E)) n =
    htpy-eq
      ( ( inv (is-section-map-inv-is-equiv (H n) (h n))) ∙
        ( ap (precomp (map-sequential-diagram A n) Z) (E n)))

  abstract
    is-equiv-cocone-extension-is-local-sequential-diagram :
      is-equiv cocone-extension-is-local-sequential-diagram
    is-equiv-cocone-extension-is-local-sequential-diagram =
      is-equiv-tot-is-fiberwise-equiv
        ( λ h →
          is-equiv-map-Π-is-fiberwise-equiv
            ( λ n →
              is-equiv-comp
                ( htpy-eq)
                ( ( concat
                    ( inv (is-section-map-inv-is-equiv (H n) (h n)))
                    ( h (succ-ℕ n) ∘ map-sequential-diagram A n)) ∘
                  ( ap (precomp (map-sequential-diagram A n) Z)))
                ( is-equiv-comp
                  ( concat
                    ( inv (is-section-map-inv-is-equiv (H n) (h n)))
                    ( h (succ-ℕ n) ∘ map-sequential-diagram A n))
                  ( ap (precomp (map-sequential-diagram A n) Z))
                  ( is-emb-is-equiv
                    ( H n)
                    ( extension-is-local-sequential-diagram n (h n))
                    ( h (succ-ℕ n)))
                  ( is-equiv-concat
                    ( inv (is-section-map-inv-is-equiv (H n) (h n)))
                    ( h (succ-ℕ n) ∘ map-sequential-diagram A n)))
                ( funext
                  ( h n)
                  ( h (succ-ℕ n) ∘ map-sequential-diagram A n))))

    is-equiv-first-map-cocone-is-local-sequential-diagram :
      is-equiv (first-map-cocone-sequential-diagram {A = A} {X = Z})
    is-equiv-first-map-cocone-is-local-sequential-diagram =
      is-equiv-left-factor
        ( first-map-cocone-sequential-diagram)
        ( cocone-extension-is-local-sequential-diagram)
        ( is-equiv-ev-zero-structure-preserving-section-ℕ
          ( λ n → family-sequential-diagram A n → Z)
          ( extension-is-local-sequential-diagram))
        ( is-equiv-cocone-extension-is-local-sequential-diagram)
```

### Types local at the transition maps are local at the first inclusion into the sequential colimit

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1} {X : UU l2}
  (c : cocone-sequential-diagram A X)
  (up-c : universal-property-sequential-colimit c)
  (Z : UU l3) (H : (n : ℕ) → is-local (map-sequential-diagram A n) Z)
  where

  is-local-first-map-cocone-sequential-colimit :
    is-local (first-map-cocone-sequential-diagram c) Z
  is-local-first-map-cocone-sequential-colimit =
    is-equiv-comp
      ( first-map-cocone-sequential-diagram)
      ( cocone-map-sequential-diagram c)
      ( up-c Z)
      ( is-equiv-first-map-cocone-is-local-sequential-diagram A Z H)
```
