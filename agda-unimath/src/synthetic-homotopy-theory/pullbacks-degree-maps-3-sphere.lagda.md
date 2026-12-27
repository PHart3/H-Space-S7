# Pullbacks of degree maps of the 3-sphere

```agda
module synthetic-homotopy-theory.pullbacks-degree-maps-3-sphere where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.binary-transport
open import foundation.cartesian-pairs-of-endomaps
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.standard-pullbacks
open import foundation.truncation-levels
open import foundation.universe-levels

open import structured-types.pointed-maps

open import synthetic-homotopy-theory.cartesian-pairs-of-power-maps-of-loops
open import synthetic-homotopy-theory.degree-maps-3-sphere
open import synthetic-homotopy-theory.equivalences-standard-pullbacks-pointed-endomaps
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-unital-pointed-multiplications
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.multiplication-3-sphere
open import synthetic-homotopy-theory.power-local-sequential-colimits
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.pullbacks-sequential-colimits
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

For a natural number `m`, consider the
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)

```text
       deg m       deg m       deg m
  S³ --------> S³ --------> S³ --------> ⋯
```

of [degree maps](synthetic-homotopy-theory.degree-maps-3-sphere.md) of the
[3-sphere](synthetic-homotopy-theory.spheres.md). The maps `deg (mⁿ)` form a
[morphism](synthetic-homotopy-theory.morphisms-sequential-diagrams.md) from the
sequential diagram of `deg m'` to the sequential diagram of `deg (m · m')`. For
`m = 2`, `m' = 3` and for `m = 3`, `m' = 2` we obtain a cospan of sequential
diagrams

```text
          deg 3         deg 3
     S³ --------> S³ --------> S³ --------> ⋯
     |            |            |
  id |            | deg 2      | deg 4
     ∨    deg 6   ∨    deg 6   ∨
     S³ --------> S³ --------> S³ --------> ⋯
     ∧            ∧            ∧
  id |            | deg 3      | deg 9
     |            |            |
     S³ --------> S³ --------> S³ --------> ⋯.
          deg 2         deg 2
```

Its
[standard pullback](synthetic-homotopy-theory.pullbacks-sequential-colimits.md)
is the sequential diagram of the
[standard pullbacks](foundation.standard-pullbacks.md) `Bₙ` of `deg (2ⁿ)` and
`deg (3ⁿ)`. We show that every map `Bₙ → Bₙ₊₁` of this sequential diagram is an
[equivalence](foundation-core.equivalences.md).

Indeed, the map `Bₙ → Bₙ₊₁` lies over `deg 3` and `deg 2`, the types `Bₙ` are
[0-connected](foundation.0-connected-types.md), and the action of `deg m` on
loops is the `m`-th power map. Concatenation of loops of the 3-sphere is
commutative, so the power maps with exponents `2ⁿ` and `3ⁿ` form a
[retractive cartesian pair](synthetic-homotopy-theory.cartesian-pairs-of-power-maps-of-loops.md).
Hence the claim is an instance of a
[general criterion](synthetic-homotopy-theory.equivalences-standard-pullbacks-pointed-endomaps.md)
for maps of standard pullbacks of pointed endomaps.

## Definitions

### The sequential diagram of a degree map of the 3-sphere

```agda
sequential-diagram-degree-map-sphere-3 : ℕ → sequential-diagram lzero
sequential-diagram-degree-map-sphere-3 m =
  sequential-diagram-pointed-endomap
    ( sphere-Pointed-Type 3)
    ( degree-pointed-map-sphere-3 m)
```

### The morphism of sequential diagrams of degree maps consisting of the degree maps `deg (mⁿ)`

```agda
htpy-comp-degree-map-sphere-3 :
  (u v u' v' : ℕ) → u *ℕ v ＝ u' *ℕ v' →
  degree-map-sphere-3 u ∘ degree-map-sphere-3 v ~
  degree-map-sphere-3 u' ∘ degree-map-sphere-3 v'
htpy-comp-degree-map-sphere-3 u v u' v' p =
  htpy-eq
    ( ap
      ( map-pointed-map)
      ( ( eq-comp-degree-pointed-map-sphere-3 u v) ∙
        ( ap degree-pointed-map-sphere-3 p) ∙
        ( inv (eq-comp-degree-pointed-map-sphere-3 u' v'))))

module _
  (m m' : ℕ)
  where

  map-hom-exp-degree-map-sphere-3 : ℕ → sphere 3 → sphere 3
  map-hom-exp-degree-map-sphere-3 n = degree-map-sphere-3 (exp-ℕ m n)

  naturality-hom-exp-degree-map-sphere-3 :
    naturality-hom-sequential-diagram
      ( sequential-diagram-degree-map-sphere-3 m')
      ( sequential-diagram-degree-map-sphere-3 (m *ℕ m'))
      ( map-hom-exp-degree-map-sphere-3)
  naturality-hom-exp-degree-map-sphere-3 n =
    htpy-comp-degree-map-sphere-3
      ( m *ℕ m')
      ( exp-ℕ m n)
      ( exp-ℕ m (succ-ℕ n))
      ( m')
      ( ( commutative-mul-ℕ (m *ℕ m') (exp-ℕ m n)) ∙
        ( inv (associative-mul-ℕ (exp-ℕ m n) m m')))

  hom-exp-degree-map-sphere-3 :
    hom-sequential-diagram
      ( sequential-diagram-degree-map-sphere-3 m')
      ( sequential-diagram-degree-map-sphere-3 (m *ℕ m'))
  pr1 hom-exp-degree-map-sphere-3 = map-hom-exp-degree-map-sphere-3
  pr2 hom-exp-degree-map-sphere-3 = naturality-hom-exp-degree-map-sphere-3
```

### The sequential diagram of standard pullbacks of the degree maps `deg (2ⁿ)` and `deg (3ⁿ)`

```agda
standard-pullback-sequential-diagram-degree-map-sphere-3 :
  sequential-diagram lzero
standard-pullback-sequential-diagram-degree-map-sphere-3 =
  standard-pullback-hom-sequential-diagram
    { A = sequential-diagram-degree-map-sphere-3 3}
    { B = sequential-diagram-degree-map-sphere-3 2}
    { C = sequential-diagram-degree-map-sphere-3 6}
    ( hom-exp-degree-map-sphere-3 2 3)
    ( hom-exp-degree-map-sphere-3 3 2)
```

## Properties

### The 3-sphere is 1-connected

```agda
is-1-connected-sphere-3 : is-connected one-𝕋 (sphere 3)
is-1-connected-sphere-3 =
  is-connected-is-connected-succ-𝕋 one-𝕋 (is-connected-sphere 3)

is-0-connected-sphere-3 : is-0-connected (sphere 3)
is-0-connected-sphere-3 =
  is-connected-is-connected-succ-𝕋 zero-𝕋 is-1-connected-sphere-3

is-0-connected-Id-sphere-3 : (x y : sphere 3) → is-0-connected (x ＝ y)
is-0-connected-Id-sphere-3 x y =
  is-connected-eq-is-connected is-1-connected-sphere-3
```

### Standard pullbacks of maps between 3-spheres are 0-connected

```agda
is-0-connected-standard-pullback-sphere-3 :
  (f g : sphere 3 → sphere 3) → is-0-connected (standard-pullback f g)
is-0-connected-standard-pullback-sphere-3 f g =
  is-connected-Σ zero-𝕋
    ( is-0-connected-sphere-3)
    ( λ x →
      is-connected-Σ zero-𝕋
        ( is-0-connected-sphere-3)
        ( λ y → is-0-connected-Id-sphere-3 (f x) (g y)))
```

### The actions on loops of `deg (2ʲ)` and `deg (3ᵏ)` form a retractive cartesian pair

```agda
commutative-mul-Ω-sphere-3 :
  (p q : type-Ω (sphere-Pointed-Type 3)) → p ∙ q ＝ q ∙ p
commutative-mul-Ω-sphere-3 =
  commutative-mul-Ω-unital-pointed-mul
    ( pointed-map-mul-H-Space sphere-3-H-Space)
    ( unit-laws-pointed-map-mul-H-Space sphere-3-H-Space)

abstract
  retractive-cartesian-pair-map-Ω-degree-pointed-map-sphere-3 :
    (j k : ℕ) →
    retractive-cartesian-pair-endomaps
      ( map-Ω (degree-pointed-map-sphere-3 (exp-ℕ 2 j)))
      ( map-Ω (degree-pointed-map-sphere-3 (exp-ℕ 3 k)))
  retractive-cartesian-pair-map-Ω-degree-pointed-map-sphere-3 j k =
    binary-tr
      ( retractive-cartesian-pair-endomaps)
      ( inv
        ( eq-htpy (compute-map-Ω-degree-pointed-map-sphere-3 (exp-ℕ 2 j))))
      ( inv
        ( eq-htpy (compute-map-Ω-degree-pointed-map-sphere-3 (exp-ℕ 3 k))))
      ( retractive-cartesian-pair-power-nat-Ω-exp-2-exp-3
        ( sphere-Pointed-Type 3)
        ( commutative-mul-Ω-sphere-3)
        ( j)
        ( k))
```

### The action on loops of a composite of degree maps

```agda
htpy-comp-map-Ω-degree-pointed-map-sphere-3 :
  (u v : ℕ) →
  map-Ω (degree-pointed-map-sphere-3 u) ∘
  map-Ω (degree-pointed-map-sphere-3 v) ~
  map-Ω (degree-pointed-map-sphere-3 (v *ℕ u))
htpy-comp-map-Ω-degree-pointed-map-sphere-3 u v ω =
  ( inv
    ( preserves-comp-map-Ω
      ( degree-pointed-map-sphere-3 u)
      ( degree-pointed-map-sphere-3 v)
      ( ω))) ∙
  ( ap
    ( λ h → map-Ω h ω)
    ( ( eq-comp-degree-pointed-map-sphere-3 u v) ∙
      ( ap degree-pointed-map-sphere-3 (commutative-mul-ℕ u v))))
```

### The maps of the sequential diagram of standard pullbacks of degree maps are equivalences

```agda
abstract
  is-equiv-map-standard-pullback-sequential-diagram-degree-map-sphere-3 :
    (n : ℕ) →
    is-equiv
      ( map-sequential-diagram
        ( standard-pullback-sequential-diagram-degree-map-sphere-3)
        ( n))
  is-equiv-map-standard-pullback-sequential-diagram-degree-map-sphere-3 n =
    is-equiv-map-standard-pullback-pointed-endomap
      ( degree-pointed-map-sphere-3 (exp-ℕ 2 n))
      ( degree-pointed-map-sphere-3 (exp-ℕ 3 n))
      ( degree-pointed-map-sphere-3 (exp-ℕ 2 (succ-ℕ n)))
      ( degree-pointed-map-sphere-3 (exp-ℕ 3 (succ-ℕ n)))
      ( degree-pointed-map-sphere-3 3)
      ( degree-pointed-map-sphere-3 2)
      ( map-sequential-diagram
        ( standard-pullback-sequential-diagram-degree-map-sphere-3)
        ( n))
      ( refl-htpy)
      ( refl-htpy)
      ( pr1 (retractive-cartesian-pair-map-Ω-degree-pointed-map-sphere-3 n n))
      ( retractive-cartesian-pair-map-Ω-degree-pointed-map-sphere-3
        ( succ-ℕ n)
        ( succ-ℕ n))
      ( htpy-comp-map-Ω-degree-pointed-map-sphere-3 3 (exp-ℕ 3 n))
      ( htpy-comp-map-Ω-degree-pointed-map-sphere-3 2 (exp-ℕ 2 n))
      ( is-0-connected-standard-pullback-sphere-3
        ( degree-map-sphere-3 (exp-ℕ 2 n))
        ( degree-map-sphere-3 (exp-ℕ 3 n)))
      ( is-0-connected-standard-pullback-sphere-3
        ( degree-map-sphere-3 (exp-ℕ 2 (succ-ℕ n)))
        ( degree-map-sphere-3 (exp-ℕ 3 (succ-ℕ n))))
      ( is-0-connected-Id-sphere-3)
```
