# The H-space structure on the 7-sphere

```agda
module synthetic-homotopy-theory.h-space-7-sphere where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels

open import structured-types.h-spaces

open import synthetic-homotopy-theory.multiplication-7-sphere
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

The 7-[sphere](synthetic-homotopy-theory.spheres.md) is an
[H-space](structured-types.h-spaces.md): it has a binary operation for which
the north pole is a unit, such that the left and right unit laws agree at the
unit.

The construction proceeds in three stages.

1. The 3-sphere has an
   [associative multiplication](synthetic-homotopy-theory.associative-multiplication-3-sphere.md)
   with the north pole as unit. It is obtained from a
   [difference operation](synthetic-homotopy-theory.difference-operation-3-sphere.md)
   `D` on the 3-sphere satisfying the laws `D e y ＝ y`, `D x x ＝ e` and
   `D (D x y) (D x z) ＝ D y z`, by defining `x y` to be the unique element with
   `D x (x y) ＝ y`.
2. With this multiplication and the
   [negation on the 2-sphere](synthetic-homotopy-theory.negation-2-sphere.md),
   the 2-sphere is an
   [associative Cayley–Dickson imaginaroid](synthetic-homotopy-theory.cayley-dickson-imaginaroid-2-sphere.md).
3. The
   [Cayley–Dickson construction](synthetic-homotopy-theory.cayley-dickson-construction.md)
   {{#cite BR16}} then gives a
   [noncoherent H-space](structured-types.noncoherent-h-spaces.md) structure on
   the [join](synthetic-homotopy-theory.joins-of-types.md)
   `sphere 3 * sphere 3`, which we transport along the
   [pointed equivalence](synthetic-homotopy-theory.joins-of-spheres.md)
   `sphere 3 * sphere 3 ≃∗ sphere 7` to obtain the
   [multiplication on the 7-sphere](synthetic-homotopy-theory.multiplication-7-sphere.md).

Finally, the unit laws of a noncoherent H-space can always be made coherent
without changing the multiplication.

## Theorem

```agda
coherent-unital-mul-sphere-7 :
  coherent-unital-mul-Pointed-Type (sphere-Pointed-Type 7)
coherent-unital-mul-sphere-7 =
  coherent-unital-mul-H-Space
    ( h-space-Noncoherent-H-Space sphere-7-Noncoherent-H-Space)

sphere-7-H-Space : H-Space lzero
sphere-7-H-Space =
  make-H-Space (sphere-Pointed-Type 7) coherent-unital-mul-sphere-7
```

## References

{{#bibliography}}
