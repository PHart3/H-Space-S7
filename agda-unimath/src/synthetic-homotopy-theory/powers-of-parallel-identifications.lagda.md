# Powers of parallel identifications

```agda
module synthetic-homotopy-theory.powers-of-parallel-identifications where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.powers-of-loops
```

</details>

## Idea

Consider two parallel [identifications](foundation-core.identity-types.md)
`ρ σ : x ＝ z`. The
{{#concept "`m`-th power" Disambiguation="of an identification relative to a parallel identification" Agda=power-nat-parallel-Id}}
of `σ` relative to `ρ` is the identification

```text
  (σ ∙ ρ⁻¹)ᵐ ∙ ρ : x ＝ z.
```

For `ρ ≐ refl` this is the `m`-th
[power](synthetic-homotopy-theory.powers-of-loops.md) of the loop `σ`. Unlike
powers of loops, relative powers are defined for identifications with a free
end point. Hence their properties can be proven by identification elimination.

Relative powers are defined by iterating the operation

```text
  ρ , σ , ω ↦ σ ∙ ρ⁻¹ ∙ ω
```

defined for identifications `ρ : x ＝ z`, `σ : x' ＝ z` and `ω : x ＝ w`.

## Definitions

### Concatenating with the inverse of an identification

```agda
module _
  {l : Level} {A : UU l}
  where

  concat-inv-concat :
    {x x' z w : A} (ρ : x ＝ z) (σ : x' ＝ z) (ω : x ＝ w) → x' ＝ w
  concat-inv-concat refl σ ω = σ ∙ ω
```

### Powers of parallel identifications

```agda
  power-nat-parallel-Id : ℕ → {x z : A} (ρ σ : x ＝ z) → x ＝ z
  power-nat-parallel-Id zero-ℕ ρ σ = ρ
  power-nat-parallel-Id (succ-ℕ m) ρ σ =
    concat-inv-concat ρ σ (power-nat-parallel-Id m ρ σ)
```

## Properties

### Powers relative to the reflexivity identification are powers of loops

```agda
  compute-power-nat-parallel-Id-refl :
    (m : ℕ) {x : A} (σ : x ＝ x) →
    power-nat-parallel-Id m refl σ ＝ power-nat-Ω m (A , x) σ
  compute-power-nat-parallel-Id-refl zero-ℕ σ = refl
  compute-power-nat-parallel-Id-refl (succ-ℕ m) {x} σ =
    ( ap (σ ∙_) (compute-power-nat-parallel-Id-refl m σ)) ∙
    ( inv (power-nat-succ-Ω' m (A , x) σ))
```

### Maps of the form `ω ↦ β ∙ ap f ω` preserve powers of parallel identifications

```agda
module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (f : A → B)
  where

  preserves-concat-inv-concat-concat-ap :
    {x x' z w : A} (ρ : x ＝ z) (σ : x' ＝ z) (ω : x ＝ w)
    {s s' : B} (β : s ＝ f x) (β' : s' ＝ f x') →
    β' ∙ ap f (concat-inv-concat ρ σ ω) ＝
    concat-inv-concat (β ∙ ap f ρ) (β' ∙ ap f σ) (β ∙ ap f ω)
  preserves-concat-inv-concat-concat-ap refl refl refl refl refl = refl

  preserves-power-nat-parallel-Id-concat-ap :
    (m : ℕ) {x z : A} (ρ σ : x ＝ z) {s : B} (β : s ＝ f x) →
    β ∙ ap f (power-nat-parallel-Id m ρ σ) ＝
    power-nat-parallel-Id m (β ∙ ap f ρ) (β ∙ ap f σ)
  preserves-power-nat-parallel-Id-concat-ap zero-ℕ ρ σ β = refl
  preserves-power-nat-parallel-Id-concat-ap (succ-ℕ m) ρ σ β =
    ( preserves-concat-inv-concat-concat-ap ρ σ
      ( power-nat-parallel-Id m ρ σ)
      ( β)
      ( β)) ∙
    ( ap
      ( concat-inv-concat (β ∙ ap f ρ) (β ∙ ap f σ))
      ( preserves-power-nat-parallel-Id-concat-ap m ρ σ β))
```

### Transport along the end point preserves powers of parallel identifications

```agda
module _
  {l : Level} {A : UU l}
  where

  tr-concat-inv-concat :
    {x x' z w : A} {ρ : x ＝ z} {σ : x' ＝ z} {ω : x ＝ w}
    {z' w' : A} (κ : z ＝ z') (κ' : w ＝ w')
    {ρ' : x ＝ z'} (c : tr (x ＝_) κ ρ ＝ ρ')
    {σ' : x' ＝ z'} (c' : tr (x' ＝_) κ σ ＝ σ')
    {ω' : x ＝ w'} (c'' : tr (x ＝_) κ' ω ＝ ω') →
    tr (x' ＝_) κ' (concat-inv-concat ρ σ ω) ＝ concat-inv-concat ρ' σ' ω'
  tr-concat-inv-concat refl refl refl refl refl = refl

  tr-power-nat-parallel-Id :
    (m : ℕ) {x z z' : A} {ρ σ : x ＝ z} (κ : z ＝ z')
    {ρ' : x ＝ z'} (c : tr (x ＝_) κ ρ ＝ ρ')
    {σ' : x ＝ z'} (c' : tr (x ＝_) κ σ ＝ σ') →
    tr (x ＝_) κ (power-nat-parallel-Id m ρ σ) ＝ power-nat-parallel-Id m ρ' σ'
  tr-power-nat-parallel-Id m refl refl refl = refl

  compute-succ-tr-power-nat-parallel-Id :
    (m : ℕ) {x z z' : A} {ρ σ : x ＝ z} (κ : z ＝ z')
    {ρ' : x ＝ z'} (c : tr (x ＝_) κ ρ ＝ ρ')
    {σ' : x ＝ z'} (c' : tr (x ＝_) κ σ ＝ σ') →
    tr-power-nat-parallel-Id (succ-ℕ m) κ c c' ＝
    tr-concat-inv-concat κ κ c c' (tr-power-nat-parallel-Id m κ c c')
  compute-succ-tr-power-nat-parallel-Id m refl refl refl = refl

  compute-zero-tr-power-nat-parallel-Id :
    {x z z' : A} {ρ σ : x ＝ z} (κ : z ＝ z')
    {ρ' : x ＝ z'} (c : tr (x ＝_) κ ρ ＝ ρ')
    {σ' : x ＝ z'} (c' : tr (x ＝_) κ σ ＝ σ') →
    tr-power-nat-parallel-Id zero-ℕ κ c c' ＝ c
  compute-zero-tr-power-nat-parallel-Id refl refl refl = refl
```
