# The multiplication on the 7-sphere

```agda
module synthetic-homotopy-theory.multiplication-7-sphere where
```

<details><summary>Imports</summary>

```agda
open import foundation.dependent-pair-types
open import foundation.universe-levels

open import structured-types.noncoherent-h-spaces

open import synthetic-homotopy-theory.cayley-dickson-construction
open import synthetic-homotopy-theory.cayley-dickson-imaginaroid-2-sphere
open import synthetic-homotopy-theory.joins-of-spheres
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

The 7-[sphere](synthetic-homotopy-theory.spheres.md) is a
[noncoherent H-space](structured-types.noncoherent-h-spaces.md). Its
multiplication is obtained by applying the
[Cayley–Dickson construction](synthetic-homotopy-theory.cayley-dickson-construction.md)
to the
[associative Cayley–Dickson imaginaroid on the 2-sphere](synthetic-homotopy-theory.cayley-dickson-imaginaroid-2-sphere.md),
which gives a noncoherent H-space structure on the
[join](synthetic-homotopy-theory.joins-of-types.md) `sphere 3 * sphere 3`, and
transporting it along the
[pointed equivalence](synthetic-homotopy-theory.joins-of-spheres.md)
`sphere 3 * sphere 3 ≃∗ sphere 7`.

## Definitions

```agda
noncoherent-h-space-structure-sphere-7 :
  noncoherent-h-space-structure (sphere-Pointed-Type 7)
noncoherent-h-space-structure-sphere-7 =
  noncoherent-h-space-structure-pointed-equiv
    ( pointed-equiv-join-sphere-3-sphere-7)
    ( noncoherent-h-space-structure-cayley-dickson-construction
      ( associative-cayley-dickson-imaginaroid-sphere-2))

sphere-7-Noncoherent-H-Space : Noncoherent-H-Space lzero
sphere-7-Noncoherent-H-Space =
  ( sphere-Pointed-Type 7 , noncoherent-h-space-structure-sphere-7)
```
