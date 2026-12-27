# Joins of pointed types

```agda
module synthetic-homotopy-theory.joins-of-pointed-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.dependent-pair-types
open import foundation.universe-levels

open import structured-types.pointed-types

open import synthetic-homotopy-theory.joins-of-types
```

</details>

## Idea

The
{{#concept "join" Disambiguation="of pointed types" Agda=join-Pointed-Type Agda=_*∗_}}
of two [pointed types](structured-types.pointed-types.md) `A` and `B` is the
[join](synthetic-homotopy-theory.joins-of-types.md) `A * B` of their underlying
types, pointed at `inl a`, where `a` is the base point of `A`.

## Definitions

### The join of pointed types

```agda
module _
  {l1 l2 : Level} (A : Pointed-Type l1) (B : Pointed-Type l2)
  where

  join-Pointed-Type : Pointed-Type (l1 ⊔ l2)
  pr1 join-Pointed-Type = type-Pointed-Type A * type-Pointed-Type B
  pr2 join-Pointed-Type = inl-join (point-Pointed-Type A)

  infixr 15 _*∗_
  _*∗_ = join-Pointed-Type
```
