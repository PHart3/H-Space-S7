# Sections of families of sets over 0-connected types

```agda
module foundation.sections-families-of-sets-0-connected-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.mere-equality
open import foundation.propositional-truncations
open import foundation.sets
open import foundation.subtypes
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import foundation-core.identity-types
open import foundation-core.propositions
```

</details>

## Idea

Let `S` be a family of [sets](foundation-core.sets.md) over a
[0-connected type](foundation.0-connected-types.md) `A` with a point `a`. An
element `s₀ : S a` extends to a section of `S` as soon as it is fixed by
[transport](foundation-core.transport-along-identifications.md) along every
loop at `a`. Indeed, for every `x : A` the type of elements `v : S x` such that
`tr S p s₀ ＝ v` for all `p : a ＝ x` is a
[proposition](foundation-core.propositions.md), and it is inhabited because `x`
is [merely equal](foundation.mere-equality.md) to `a`.

## Definitions

```agda
module _
  {l1 l2 : Level} {A : UU l1} (H : is-0-connected A) (a : A)
  (S : A → UU l2) (K : (x : A) → is-set (S x))
  (s₀ : S a) (I : (p : a ＝ a) → tr S p s₀ ＝ s₀)
  where

  type-transport-element-family-of-sets-0-connected-type : A → UU (l1 ⊔ l2)
  type-transport-element-family-of-sets-0-connected-type x =
    Σ (S x) (λ v → (p : a ＝ x) → tr S p s₀ ＝ v)

  abstract
    is-prop-type-transport-element-family-of-sets-0-connected-type :
      (x : A) →
      is-prop (type-transport-element-family-of-sets-0-connected-type x)
    is-prop-type-transport-element-family-of-sets-0-connected-type x =
      is-prop-all-elements-equal
        ( λ (v , h) (v' , h') →
          eq-type-subtype
            ( λ w → Π-Prop (a ＝ x) (λ p → Id-Prop (S x , K x) (tr S p s₀) w))
            ( apply-universal-property-trunc-Prop
              ( mere-eq-is-0-connected H a x)
              ( Id-Prop (S x , K x) v v')
              ( λ p → inv (h p) ∙ h' p)))

  transport-element-family-of-sets-0-connected-type :
    (x : A) → type-transport-element-family-of-sets-0-connected-type x
  transport-element-family-of-sets-0-connected-type x =
    apply-universal-property-trunc-Prop
      ( mere-eq-is-0-connected H a x)
      ( ( type-transport-element-family-of-sets-0-connected-type x) ,
        ( is-prop-type-transport-element-family-of-sets-0-connected-type x))
      ( λ where refl → (s₀ , I))

  section-family-of-sets-0-connected-type : (x : A) → S x
  section-family-of-sets-0-connected-type x =
    pr1 (transport-element-family-of-sets-0-connected-type x)

  compute-point-section-family-of-sets-0-connected-type :
    section-family-of-sets-0-connected-type a ＝ s₀
  compute-point-section-family-of-sets-0-connected-type =
    inv (pr2 (transport-element-family-of-sets-0-connected-type a) refl)
```
