# Projectivity of the pushout of the real projective plane and `M(2,3,4)` for connected types

```agda
module synthetic-homotopy-theory.projectivity-of-pushout-real-projective-plane-finite-seifert-type-2-3-4-for-connected-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.projectivity-for-connected-types
open import foundation.truncation-levels
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.circle-bundle-real-projective-plane
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.projectivity-of-finite-seifert-types-for-connected-types
open import synthetic-homotopy-theory.projectivity-of-pushouts-for-connected-types
open import synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.real-projective-plane
open import synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4
```

</details>

## Idea

The
[pushout of the real projective plane and `M(2,3,4)`](synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4.md)
under `M(2,2,4)` is
[projective for `3`-connected types](foundation.projectivity-for-connected-types.md):
every family of `3`-[connected types](foundation.connected-types.md) over it
merely has a section. This follows from the
[projectivity of pushouts](synthetic-homotopy-theory.projectivity-of-pushouts-for-connected-types.md),
since the
[finite Seifert types](synthetic-homotopy-theory.projectivity-of-finite-seifert-types-for-connected-types.md)
are projective for `2`-connected types and the
[real projective plane](synthetic-homotopy-theory.real-projective-plane.md),
which is a pushout of the circle and a point under the circle, is projective for
`1`-connected types. The same holds for the total space of the family of fibers
over the
[pushout of the truncations](synthetic-homotopy-theory.pushout-truncations-real-projective-plane-finite-seifert-type-2-3-4.md),
which is equivalent to this pushout.

## Properties

### The real projective plane is projective for `k+3`-connected types

```agda
abstract
  is-projective-connected-types-real-projective-plane :
    (l : Level) (k : 𝕋) →
    is-projective-connected-types-Level l
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
      ( real-projective-plane)
  is-projective-connected-types-real-projective-plane l k =
    is-projective-connected-types-pushout l
      ( succ-𝕋 (succ-𝕋 k))
      ( power-int-𝕊¹ (int-ℕ 2))
      ( terminal-map 𝕊¹)
      ( is-projective-connected-types-succ-𝕋 l
        ( succ-𝕋 (succ-𝕋 k))
        ( is-projective-connected-types-𝕊¹ l k))
      ( is-projective-connected-types-is-contr l
        ( succ-𝕋 (succ-𝕋 k))
        ( is-contr-unit))
      ( is-projective-connected-types-𝕊¹ l k)
```

### The pushout of the real projective plane and `M(2,3,4)` is projective for `k+5`-connected types

```agda
abstract
  is-projective-connected-types-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    (l : Level) (k : 𝕋) →
    is-projective-connected-types-Level l
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k)))))
      ( pushout-real-projective-plane-finite-Seifert-type-2-3-4)
  is-projective-connected-types-pushout-real-projective-plane-finite-Seifert-type-2-3-4
    l k =
    is-projective-connected-types-pushout l
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k))))
      ( map-circle-bundle-real-projective-plane)
      ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( is-projective-connected-types-succ-𝕋 l
        ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k))))
        ( is-projective-connected-types-succ-𝕋 l
          ( succ-𝕋 (succ-𝕋 (succ-𝕋 k)))
          ( is-projective-connected-types-real-projective-plane l k)))
      ( is-projective-connected-types-succ-𝕋 l
        ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k))))
        ( is-projective-connected-types-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( int-ℕ 4)
          ( l)
          ( k)))
      ( is-projective-connected-types-finite-Seifert-type
        ( int-ℕ 2)
        ( int-ℕ 2)
        ( int-ℕ 4)
        ( l)
        ( k))
```

### The total space of the family of fibers over the pushout of the truncations is projective for `k+5`-connected types

```agda
abstract
  is-projective-connected-types-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4 :
    (l : Level) (k : 𝕋) →
    is-projective-connected-types-Level l
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k)))))
      ( total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
  is-projective-connected-types-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4
    l k =
    is-projective-connected-types-equiv l
      ( succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 (succ-𝕋 k)))))
      ( equiv-total-space-family-fiber-pushout-trunc-real-projective-plane-finite-Seifert-type-2-3-4)
      ( is-projective-connected-types-pushout-real-projective-plane-finite-Seifert-type-2-3-4
        ( l)
        ( k))
```
