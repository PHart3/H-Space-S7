# Projectivity of pushouts for connected types

```agda
module synthetic-homotopy-theory.projectivity-of-pushouts-for-connected-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.cartesian-product-types
open import foundation.connected-types
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.identity-types
open import foundation.inhabited-types
open import foundation.projectivity-for-connected-types
open import foundation.propositional-truncations
open import foundation.transport-along-identifications
open import foundation.truncation-levels
open import foundation.type-arithmetic-unit-type
open import foundation.unit-type
open import foundation.universe-levels

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.pushouts
```

</details>

## Idea

Consider a [pushout](synthetic-homotopy-theory.pushouts.md) of a span
`A <- S -> B`. If `A` and `B` are
[projective for `k+1`-connected types](foundation.projectivity-for-connected-types.md)
and `S` is projective for `k`-connected types, then the pushout is projective
for `k+1`-connected types. Indeed, a family `P` of `k+1`-connected types over
the pushout merely has sections `s` over `A` and `t` over `B`, and the
identifications of `s (f x)` with `t (g x)` over the glue of `x` form a family
of `k`-connected types over `S`.

By the same argument for the [circle](synthetic-homotopy-theory.circle.md), the
product `X × 𝕊¹` is projective for `k+1`-connected types if `X` is projective
for `k`-connected types.

## Properties

### Pushouts are projective for `k+1`-connected types

```agda
module _
  {l1 l2 l3 : Level} (l4 : Level) (k : 𝕋)
  {S : UU l1} {A : UU l2} {B : UU l3} (f : S → A) (g : S → B)
  (HA : is-projective-connected-types-Level l4 (succ-𝕋 k) A)
  (HB : is-projective-connected-types-Level l4 (succ-𝕋 k) B)
  (HS : is-projective-connected-types-Level l4 k S)
  where

  abstract
    is-projective-connected-types-pushout :
      is-projective-connected-types-Level l4 (succ-𝕋 k) (pushout f g)
    is-projective-connected-types-pushout P K =
      apply-twice-universal-property-trunc-Prop
        ( HA (P ∘ inl-pushout f g) (K ∘ inl-pushout f g))
        ( HB (P ∘ inr-pushout f g) (K ∘ inr-pushout f g))
        ( is-inhabited-Prop ((x : pushout f g) → P x))
        ( λ s t →
          map-is-inhabited
            ( λ h → dependent-cogap f g {P = P} (s , t , h))
            ( HS
              ( λ x → tr P (glue-pushout f g x) (s (f x)) ＝ t (g x))
              ( λ x →
                is-connected-eq-is-connected (K (inr-pushout f g (g x))))))
```

### Products with the circle are projective for `k+1`-connected types

```agda
module _
  {l1 : Level} (l2 : Level) (k : 𝕋) {X : UU l1}
  (H : is-projective-connected-types-Level l2 k X)
  where

  abstract
    is-projective-connected-types-product-𝕊¹ :
      is-projective-connected-types-Level l2 (succ-𝕋 k) (X × 𝕊¹)
    is-projective-connected-types-product-𝕊¹ P K =
      apply-universal-property-trunc-Prop
        ( is-projective-connected-types-succ-𝕋 l2 k H
          ( λ x → P (x , base-𝕊¹))
          ( λ x → K (x , base-𝕊¹)))
        ( is-inhabited-Prop ((z : X × 𝕊¹) → P z))
        ( λ s →
          map-is-inhabited
            ( λ h (x , t) →
              function-apply-dependent-universal-property-𝕊¹
                ( λ u → P (x , u))
                ( s x)
                ( h x)
                ( t))
            ( H ( λ x → tr (λ u → P (x , u)) loop-𝕊¹ (s x) ＝ s x)
                ( λ x → is-connected-eq-is-connected (K (x , base-𝕊¹)))))
```

### The circle is projective for `k+2`-connected types

```agda
abstract
  is-projective-connected-types-𝕊¹ :
    (l : Level) (k : 𝕋) →
    is-projective-connected-types-Level l (succ-𝕋 (succ-𝕋 k)) 𝕊¹
  is-projective-connected-types-𝕊¹ l k =
    is-projective-connected-types-equiv l
      ( succ-𝕋 (succ-𝕋 k))
      ( left-unit-law-product)
      ( is-projective-connected-types-product-𝕊¹ l
        ( succ-𝕋 k)
        ( is-projective-connected-types-is-contr l k is-contr-unit))
```
