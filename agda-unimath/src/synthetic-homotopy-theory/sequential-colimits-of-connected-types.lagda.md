# Sequential colimits of connected types

```agda
module synthetic-homotopy-theory.sequential-colimits-of-connected-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.dependent-universal-property-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.diagonal-maps-of-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

The
[sequential colimit](synthetic-homotopy-theory.universal-property-sequential-colimits.md)
of a [sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md) of
`k`-[connected types](foundation.connected-types.md) is `k`-connected
{{#cite SvDR20}}. Indeed, a map from the colimit into a `k`-truncated type `Z`
is a [cocone](synthetic-homotopy-theory.cocones-under-sequential-diagrams.md)
with vertex `Z`. Since the types in the diagram are `k`-connected, such a cocone
consists of a sequence of elements `zₙ : Z` equipped with identifications
`zₙ ＝ zₙ₊₁`, which is determined by `z₀` by the
[dependent universal property of the natural numbers](elementary-number-theory.dependent-universal-property-natural-numbers.md).

## Properties

### Cocones with truncated vertex under sequential diagrams of connected types are constant

```agda
module _
  {l1 l2 : Level} (k : 𝕋) (A : sequential-diagram l1)
  (H : (n : ℕ) → is-connected k (family-sequential-diagram A n))
  (Z : Truncated-Type l2 k)
  where

  cocone-sequence-sequential-diagram :
    structure-preserving-section-ℕ
      ( λ _ → type-Truncated-Type Z)
      ( λ _ → id) →
    cocone-sequential-diagram A (type-Truncated-Type Z)
  cocone-sequence-sequential-diagram (h , e) = ((λ n _ → h n) , (λ n _ → e n))

  is-equiv-cocone-sequence-sequential-diagram :
    is-equiv cocone-sequence-sequential-diagram
  is-equiv-cocone-sequence-sequential-diagram =
    is-equiv-map-Σ _
      ( is-equiv-map-Π-is-fiberwise-equiv
        ( λ n → is-equiv-diagonal-exponential-is-connected Z (H n)))
      ( λ h →
        is-equiv-map-Π-is-fiberwise-equiv
          ( λ n →
            is-equiv-diagonal-exponential-is-connected
              ( Id-Truncated-Type' Z (h n) (h (succ-ℕ n)))
              ( H n)))

  constant-cocone-sequential-diagram :
    type-Truncated-Type Z → cocone-sequential-diagram A (type-Truncated-Type Z)
  constant-cocone-sequential-diagram z = ((λ n _ → z) , (λ n _ → refl))

  is-equiv-constant-cocone-sequential-diagram :
    is-equiv constant-cocone-sequential-diagram
  is-equiv-constant-cocone-sequential-diagram =
    is-equiv-comp
      ( cocone-sequence-sequential-diagram)
      ( λ z → ((λ _ → z) , (λ _ → refl)))
      ( is-equiv-right-factor
        ( ev-zero-structure-preserving-section-ℕ
          ( λ _ → type-Truncated-Type Z)
          ( λ _ → id))
        ( λ z → ((λ _ → z) , (λ _ → refl)))
        ( is-equiv-ev-zero-structure-preserving-section-ℕ
          ( λ _ → type-Truncated-Type Z)
          ( λ _ → id))
        ( is-equiv-id))
      ( is-equiv-cocone-sequence-sequential-diagram)
```

### Sequential colimits of connected types are connected

```agda
module _
  {l1 l2 : Level} (k : 𝕋) {A : sequential-diagram l1} {X : UU l2}
  (c : cocone-sequential-diagram A X)
  (up-c : universal-property-sequential-colimit c)
  (H : (n : ℕ) → is-connected k (family-sequential-diagram A n))
  where

  htpy-cocone-map-diagonal-exponential-sequential-colimit :
    {l3 : Level} (Z : Truncated-Type l3 k) →
    cocone-map-sequential-diagram c ∘
    diagonal-exponential (type-Truncated-Type Z) X ~
    constant-cocone-sequential-diagram k A H Z
  htpy-cocone-map-diagonal-exponential-sequential-colimit Z z =
    eq-pair-eq-fiber
      ( eq-htpy
        ( λ n →
          eq-htpy
            ( λ x → ap-const z (coherence-cocone-sequential-diagram c n x))))

  is-connected-sequential-colimit : is-connected k X
  is-connected-sequential-colimit =
    is-connected-is-equiv-diagonal-exponential
      ( λ Z →
        is-equiv-right-factor
          ( cocone-map-sequential-diagram c)
          ( diagonal-exponential (type-Truncated-Type Z) X)
          ( up-c (type-Truncated-Type Z))
          ( is-equiv-htpy
            ( constant-cocone-sequential-diagram k A H Z)
            ( htpy-cocone-map-diagonal-exponential-sequential-colimit Z)
            ( is-equiv-constant-cocone-sequential-diagram k A H Z)))
```

## References

{{#bibliography}}
