# Joins of spheres

```agda
module synthetic-homotopy-theory.joins-of-spheres where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.dependent-pair-types
open import foundation.universe-levels

open import structured-types.pointed-equivalences
open import structured-types.pointed-types

open import synthetic-homotopy-theory.functoriality-suspensions
open import synthetic-homotopy-theory.joins-and-suspensions
open import synthetic-homotopy-theory.joins-of-pointed-types
open import synthetic-homotopy-theory.spheres
open import synthetic-homotopy-theory.suspensions-of-pointed-types
```

</details>

## Idea

The [join](synthetic-homotopy-theory.joins-of-pointed-types.md) `Sⁿ * Sᵐ` of
two [spheres](synthetic-homotopy-theory.spheres.md) is the sphere `Sⁿ⁺ᵐ⁺¹`. This
follows by induction on `n`, since the join `S⁰ * A` is the
[suspension](synthetic-homotopy-theory.suspensions-of-types.md) of `A` and
[`ΣA * B ≃ Σ(A * B)`](synthetic-homotopy-theory.joins-and-suspensions.md). In
particular, the 3-sphere is the join `S¹ * S¹` and the 7-sphere is the join
`S³ * S³`.

## Properties

### Suspensions preserve pointed equivalences

```agda
module _
  {l1 l2 : Level} {A : Pointed-Type l1} {B : Pointed-Type l2}
  where

  pointed-equiv-suspension :
    A ≃∗ B → suspension-Pointed-Type A ≃∗ suspension-Pointed-Type B
  pr1 (pointed-equiv-suspension e) = equiv-suspension (equiv-pointed-equiv e)
  pr2 (pointed-equiv-suspension e) =
    compute-north-map-suspension (map-pointed-equiv e)
```

### The join `Sⁿ * Sᵐ` is the sphere `Sⁿ⁺ᵐ⁺¹`

```agda
pointed-equiv-join-sphere :
  (n m : ℕ) →
  sphere-Pointed-Type n *∗ sphere-Pointed-Type m ≃∗
  sphere-Pointed-Type (succ-ℕ (m +ℕ n))
pointed-equiv-join-sphere zero-ℕ m =
  inv-pointed-equiv (pointed-equiv-join-Fin-2-suspension (sphere m))
pointed-equiv-join-sphere (succ-ℕ n) m =
  comp-pointed-equiv
    ( pointed-equiv-suspension (pointed-equiv-join-sphere n m))
    ( pointed-equiv-suspension-join-join-suspension (sphere n) (sphere m))
```

### The 3-sphere is the join of two circles

```agda
pointed-equiv-join-sphere-1-sphere-3 :
  sphere-Pointed-Type 1 *∗ sphere-Pointed-Type 1 ≃∗ sphere-Pointed-Type 3
pointed-equiv-join-sphere-1-sphere-3 = pointed-equiv-join-sphere 1 1

pointed-equiv-sphere-3-join-sphere-1 :
  sphere-Pointed-Type 3 ≃∗ sphere-Pointed-Type 1 *∗ sphere-Pointed-Type 1
pointed-equiv-sphere-3-join-sphere-1 =
  inv-pointed-equiv pointed-equiv-join-sphere-1-sphere-3
```

### The 7-sphere is the join of two 3-spheres

```agda
pointed-equiv-join-sphere-3-sphere-7 :
  sphere-Pointed-Type 3 *∗ sphere-Pointed-Type 3 ≃∗ sphere-Pointed-Type 7
pointed-equiv-join-sphere-3-sphere-7 = pointed-equiv-join-sphere 3 3
```
