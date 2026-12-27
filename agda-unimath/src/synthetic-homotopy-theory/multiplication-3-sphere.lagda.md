# The multiplication on the 3-sphere

```agda
module synthetic-homotopy-theory.multiplication-3-sphere where
```

<details><summary>Imports</summary>

```agda
open import foundation.dependent-pair-types
open import foundation.universe-levels

open import structured-types.h-spaces
open import structured-types.noncoherent-h-spaces

open import synthetic-homotopy-theory.cayley-dickson-construction
open import synthetic-homotopy-theory.cayley-dickson-imaginaroid-0-sphere
open import synthetic-homotopy-theory.joins-of-spheres
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

The 3-[sphere](synthetic-homotopy-theory.spheres.md) is an
[H-space](structured-types.h-spaces.md) {{#cite BR16}}. Its multiplication is
obtained by applying the
[Cayley–Dickson construction](synthetic-homotopy-theory.cayley-dickson-construction.md)
to the
[associative Cayley–Dickson imaginaroid on the 0-sphere](synthetic-homotopy-theory.cayley-dickson-imaginaroid-0-sphere.md),
which gives a [noncoherent H-space](structured-types.noncoherent-h-spaces.md)
structure on the [join](synthetic-homotopy-theory.joins-of-types.md)
`sphere 1 * sphere 1`, and transporting it along the
[pointed equivalence](synthetic-homotopy-theory.joins-of-spheres.md)
`sphere 1 * sphere 1 ≃∗ sphere 3`.

## Definitions

```agda
noncoherent-h-space-structure-sphere-3 :
  noncoherent-h-space-structure (sphere-Pointed-Type 3)
noncoherent-h-space-structure-sphere-3 =
  noncoherent-h-space-structure-pointed-equiv
    ( pointed-equiv-join-sphere-1-sphere-3)
    ( noncoherent-h-space-structure-cayley-dickson-construction
      ( associative-cayley-dickson-imaginaroid-sphere-0))

sphere-3-Noncoherent-H-Space : Noncoherent-H-Space lzero
sphere-3-Noncoherent-H-Space =
  ( sphere-Pointed-Type 3 , noncoherent-h-space-structure-sphere-3)

sphere-3-H-Space : H-Space lzero
sphere-3-H-Space = h-space-Noncoherent-H-Space sphere-3-Noncoherent-H-Space
```

## References

{{#bibliography}}
