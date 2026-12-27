# The negation of the 2-sphere

```agda
module synthetic-homotopy-theory.negation-2-sphere where
```

<details><summary>Imports</summary>

```agda
open import foundation.function-types
open import foundation.homotopies
open import foundation.involutions

open import synthetic-homotopy-theory.cayley-dickson-imaginaroid-0-sphere
open import synthetic-homotopy-theory.conjugation-and-negation-suspensions
open import synthetic-homotopy-theory.spheres
```

</details>

## Idea

The {{#concept "negation" Disambiguation="of the 2-sphere" Agda=neg-sphere-2}}
of the [2-sphere](synthetic-homotopy-theory.spheres.md) is obtained from the
negation of the 0-sphere, which exchanges its two points, by applying the
[negation of suspensions](synthetic-homotopy-theory.conjugation-and-negation-suspensions.md)
twice. It is an [involution](foundation.involutions.md).

Since the negation of the 1-sphere is homotopic to the identity map, the
negation of the 2-sphere is homotopic to the
{{#concept "reflection" Disambiguation="of the 2-sphere" Agda=reflection-sphere-2}}
of the 2-sphere, which exchanges the poles and reverses every meridian.
Consequently, the induced conjugation of the 3-sphere is homotopic to the
suspension of the reflection of the 2-sphere, and the induced negation of the
3-sphere is homotopic to the conjugation followed by the reflection of the
3-sphere.

## Definitions

### The negations of the 1-sphere and the 2-sphere

```agda
neg-sphere-1 : sphere 1 → sphere 1
neg-sphere-1 = negation-suspension neg-sphere-0

neg-sphere-2 : sphere 2 → sphere 2
neg-sphere-2 = negation-suspension neg-sphere-1
```

### The reflections of the 2-sphere and the 3-sphere

```agda
reflection-sphere-2 : sphere 2 → sphere 2
reflection-sphere-2 = negation-suspension id

reflection-sphere-3 : sphere 3 → sphere 3
reflection-sphere-3 = negation-suspension id
```

### The conjugation and the negation of the 3-sphere

```agda
conjugation-sphere-3 : sphere 3 → sphere 3
conjugation-sphere-3 = conjugation-suspension neg-sphere-2

neg-sphere-3 : sphere 3 → sphere 3
neg-sphere-3 = negation-suspension neg-sphere-2
```

## Properties

### The negation of the 2-sphere is an involution

```agda
is-involution-neg-sphere-1 : is-involution neg-sphere-1
is-involution-neg-sphere-1 =
  is-involution-negation-suspension neg-sphere-0 is-involution-neg-sphere-0

is-involution-neg-sphere-2 : is-involution neg-sphere-2
is-involution-neg-sphere-2 =
  is-involution-negation-suspension neg-sphere-1 is-involution-neg-sphere-1
```

### The negation of the 2-sphere is homotopic to the reflection of the 2-sphere

```agda
htpy-neg-reflection-sphere-2 : neg-sphere-2 ~ reflection-sphere-2
htpy-neg-reflection-sphere-2 =
  htpy-negation-suspension htpy-negation-sphere-1-id
```

### The conjugation of the 3-sphere is homotopic to the suspension of the reflection of the 2-sphere

```agda
htpy-conjugation-sphere-3 :
  conjugation-sphere-3 ~ conjugation-suspension reflection-sphere-2
htpy-conjugation-sphere-3 =
  htpy-conjugation-suspension htpy-neg-reflection-sphere-2
```

### The negation of the 3-sphere is the conjugation followed by the reflection

```agda
htpy-neg-reflection-conjugation-sphere-3 :
  neg-sphere-3 ~ reflection-sphere-3 ∘ conjugation-sphere-3
htpy-neg-reflection-conjugation-sphere-3 =
  htpy-negation-reflection-conjugation neg-sphere-2
```
