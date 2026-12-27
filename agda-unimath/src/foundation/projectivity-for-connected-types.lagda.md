# Projectivity for connected types

```agda
module foundation.projectivity-for-connected-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.connected-types
open import foundation.contractible-types
open import foundation.coproduct-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-propositional-truncation
open import foundation.inhabited-types
open import foundation.transport-along-identifications
open import foundation.truncation-levels
open import foundation.universe-levels
```

</details>

## Idea

Given a [truncation level](foundation-core.truncation-levels.md) `k`, a type `X`
is
{{#concept "projective for `k`-connected types" Agda=is-projective-connected-types-Level}}
if every family of `k`-[connected types](foundation.connected-types.md) over `X`
merely has a section, i.e., if there is a function

```text
  ((x : X) → is-connected k (P x)) → ║ (x : X) → P x ║₋₁
```

for every type family `P` over `X`. Since the `-1`-connected types are the
[inhabited types](foundation.inhabited-types.md), the types that are projective
for `-1`-connected types are the
[projective types](foundation.projective-types.md).

## Definitions

### Types that are projective for `k`-connected types

```agda
is-projective-connected-types-Level :
  {l1 : Level} (l2 : Level) (k : 𝕋) → UU l1 → UU (l1 ⊔ lsuc l2)
is-projective-connected-types-Level l2 k X =
  (P : X → UU l2) →
  ((x : X) → is-connected k (P x)) →
  is-inhabited ((x : X) → P x)
```

## Properties

### Types that are projective for `k`-connected types are projective for `k+1`-connected types

```agda
is-projective-connected-types-succ-𝕋 :
  {l1 : Level} (l2 : Level) (k : 𝕋) {X : UU l1} →
  is-projective-connected-types-Level l2 k X →
  is-projective-connected-types-Level l2 (succ-𝕋 k) X
is-projective-connected-types-succ-𝕋 l2 k H P K =
  H P (λ x → is-connected-is-connected-succ-𝕋 k (K x))
```

### Projectivity for `k`-connected types is closed under equivalences

```agda
is-projective-connected-types-equiv :
  {l1 l2 : Level} (l3 : Level) (k : 𝕋) {X : UU l1} {Y : UU l2} →
  X ≃ Y →
  is-projective-connected-types-Level l3 k X →
  is-projective-connected-types-Level l3 k Y
is-projective-connected-types-equiv l3 k e H P K =
  map-is-inhabited
    ( λ s y → tr P (is-section-map-inv-equiv e y) (s (map-inv-equiv e y)))
    ( H (P ∘ map-equiv e) (K ∘ map-equiv e))
```

### Contractible types are projective for `k+1`-connected types

```agda
is-projective-connected-types-is-contr :
  {l1 : Level} (l2 : Level) (k : 𝕋) {X : UU l1} →
  is-contr X →
  is-projective-connected-types-Level l2 (succ-𝕋 k) X
is-projective-connected-types-is-contr l2 k H P K =
  map-is-inhabited
    ( λ p x → tr P (contraction H x) p)
    ( is-inhabited-is-connected (K (center H)))
```

### Coproducts of types that are projective for `k`-connected types

```agda
is-projective-connected-types-coproduct :
  {l1 l2 : Level} (l3 : Level) (k : 𝕋) {X : UU l1} {Y : UU l2} →
  is-projective-connected-types-Level l3 k X →
  is-projective-connected-types-Level l3 k Y →
  is-projective-connected-types-Level l3 k (X + Y)
is-projective-connected-types-coproduct l3 k H H' P K =
  map-binary-trunc-Prop
    ( ind-coproduct P)
    ( H (P ∘ inl) (K ∘ inl))
    ( H' (P ∘ inr) (K ∘ inr))
```
