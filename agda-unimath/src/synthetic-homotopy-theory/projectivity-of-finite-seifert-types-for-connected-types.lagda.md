# Projectivity of finite Seifert types for connected types

```agda
module synthetic-homotopy-theory.projectivity-of-finite-seifert-types-for-connected-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.cartesian-product-types
open import foundation.projectivity-for-connected-types
open import foundation.truncation-levels
open import foundation.unit-type
open import foundation.universe-levels


open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.projectivity-of-pushouts-for-connected-types
```

</details>

## Idea

The [finite Seifert types](synthetic-homotopy-theory.finite-seifert-types.md)
`M(p , q , r)` are
[projective for `2`-connected types](foundation.projectivity-for-connected-types.md):
every family of `2`-[connected types](foundation.connected-types.md) over
`M(p , q , r)` merely has a section. This follows from the
[projectivity of pushouts](synthetic-homotopy-theory.projectivity-of-pushouts-for-connected-types.md),
since `M(p , q , r)` is a pushout of the product of the pants graph with the
circle and three circles under three tori, and the pants graph is a pushout of
two circles under a point.

## Properties

### The pants graph is projective for `k+2`-connected types

```agda
abstract
  is-projective-connected-types-pants-graph :
    (l : Level) (k : 𝕋) →
    is-projective-connected-types-Level l (succ-𝕋 (succ-𝕋 k)) pants-graph
  is-projective-connected-types-pants-graph l k =
    is-projective-connected-types-pushout l
      ( succ-𝕋 k)
      ( point base-𝕊¹)
      ( point base-𝕊¹)
      ( is-projective-connected-types-𝕊¹ l k)
      ( is-projective-connected-types-𝕊¹ l k)
      ( is-projective-connected-types-is-contr l k is-contr-unit)
```

### The torus is projective for `k+3`-connected types

```agda
abstract
  is-projective-connected-types-torus :
    (l : Level) (k : 𝕋) →
    is-projective-connected-types-Level l
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
      ( 𝕊¹ × 𝕊¹)
  is-projective-connected-types-torus l k =
    is-projective-connected-types-product-𝕊¹ l
      ( succ-𝕋 (succ-𝕋 k))
      ( is-projective-connected-types-𝕊¹ l k)
```

### Finite Seifert types are projective for `k+4`-connected types

```agda
module _
  (p q r : ℤ) (l : Level) (k : 𝕋)
  where

  abstract
    is-projective-connected-types-finite-Seifert-type :
      is-projective-connected-types-Level l
        ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k))))
        ( finite-Seifert-type p q r)
    is-projective-connected-types-finite-Seifert-type =
      is-projective-connected-types-pushout l
        ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
        ( left-map-span-finite-Seifert-type p q r)
        ( right-map-span-finite-Seifert-type p q r)
        ( is-projective-connected-types-succ-𝕋 l
          ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
          ( is-projective-connected-types-product-𝕊¹ l
            ( succ-𝕋 (succ-𝕋 k))
            ( is-projective-connected-types-pants-graph l k)))
        ( is-projective-connected-types-coproduct l
          ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k))))
          ( is-projective-connected-types-coproduct l
            ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k))))
            ( is-projective-connected-types-𝕊¹ l (succ-𝕋 (succ-𝕋 k)))
            ( is-projective-connected-types-𝕊¹ l (succ-𝕋 (succ-𝕋 k))))
          ( is-projective-connected-types-𝕊¹ l (succ-𝕋 (succ-𝕋 k))))
        ( is-projective-connected-types-coproduct l
          ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
          ( is-projective-connected-types-coproduct l
            ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
            ( is-projective-connected-types-torus l k)
            ( is-projective-connected-types-torus l k))
          ( is-projective-connected-types-torus l k))
```
