# Functoriality of joins of types

```agda
module synthetic-homotopy-theory.functoriality-joins-of-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.functoriality-cartesian-product-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.joins-of-types
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

The [join](synthetic-homotopy-theory.joins-of-types.md) of types preserves
[equivalences](foundation-core.equivalences.md): given equivalences `A ≃ A'` and
`B ≃ B'`, we obtain an equivalence `A * B ≃ A' * B'`.

## Properties

### Joins preserve equivalences

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {A' : UU l3} {B' : UU l4}
  (e : A ≃ A') (f : B ≃ B')
  where

  cocone-equiv-join : cocone (pr1 {A = A} {B = λ _ → B}) pr2 (A' * B')
  cocone-equiv-join =
    comp-cocone-hom-span pr1 pr2 pr1 pr2
      ( map-equiv e)
      ( map-equiv f)
      ( map-product (map-equiv e) (map-equiv f))
      ( cocone-join)
      ( refl-htpy)
      ( refl-htpy)

  up-cocone-equiv-join :
    universal-property-pushout pr1 pr2 cocone-equiv-join
  up-cocone-equiv-join =
    universal-property-pushout-extended-by-equivalences pr1 pr2 pr1 pr2
      ( map-equiv e)
      ( map-equiv f)
      ( map-product (map-equiv e) (map-equiv f))
      ( cocone-join)
      ( up-join)
      ( refl-htpy)
      ( refl-htpy)
      ( is-equiv-map-equiv e)
      ( is-equiv-map-equiv f)
      ( is-equiv-map-product
        ( map-equiv e)
        ( map-equiv f)
        ( is-equiv-map-equiv e)
        ( is-equiv-map-equiv f))

  map-equiv-join : A * B → A' * B'
  map-equiv-join = cogap-join (A' * B') cocone-equiv-join

  is-equiv-map-equiv-join : is-equiv map-equiv-join
  is-equiv-map-equiv-join =
    is-equiv-up-pushout-up-pushout pr1 pr2
      ( cocone-join)
      ( cocone-equiv-join)
      ( map-equiv-join)
      ( htpy-compute-cogap pr1 pr2 cocone-equiv-join)
      ( up-join)
      ( up-cocone-equiv-join)

  equiv-join : A * B ≃ A' * B'
  equiv-join = (map-equiv-join , is-equiv-map-equiv-join)

  compute-inl-map-equiv-join :
    (a : A) → map-equiv-join (inl-join a) ＝ inl-join (map-equiv e a)
  compute-inl-map-equiv-join = compute-inl-cogap-join cocone-equiv-join
```
