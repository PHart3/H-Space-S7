# Powers of parallel identifications in sequential colimits

```agda
{-# OPTIONS --lossy-unification #-}

module synthetic-homotopy-theory.powers-of-parallel-identifications-sequential-colimits where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences-contractible-types
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.torsorial-type-families
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import synthetic-homotopy-theory.base-change-fiberwise-colimits-total-sequential-diagrams
open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams
open import synthetic-homotopy-theory.functoriality-sequential-colimits
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.points-sequential-diagrams
open import synthetic-homotopy-theory.powers-of-parallel-identifications
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.total-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a
[sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md) `(A , a)`
with a [point](synthetic-homotopy-theory.points-sequential-diagrams.md) `p`,
and a
[sequential colimit](synthetic-homotopy-theory.universal-property-sequential-colimits.md)
`X` of `A` with inclusions `iₙ`. Write `x₀ := i₀ (p 0)`. The type of pairs of
parallel [identifications](foundation-core.identity-types.md) with the base
point

```text
  Σ (x : X), (x₀ ＝ x) × (x₀ ＝ x)
```

is the sequential colimit of the types `Σ (y : Aₙ), (pₙ ＝ y) × (pₙ ＝ y)`.
Moreover, the map

```text
  (x , ρ , σ) ↦ (x , ρ , (σ ∙ ρ⁻¹)ᵐ ∙ ρ)
```

that takes the `m`-th
[power](synthetic-homotopy-theory.powers-of-parallel-identifications.md) of `σ`
relative to `ρ` is the map of sequential colimits induced by the
[morphism of sequential diagrams](synthetic-homotopy-theory.morphisms-sequential-diagrams.md)
given by the same formula at every stage.

The fiber of this map over `(x₀ , refl)` is the `m`-th
[power map](synthetic-homotopy-theory.powers-of-loops.md) on the
[loop space](synthetic-homotopy-theory.loop-spaces.md) of `X`. The description
above thus presents the power map on the loop space of a sequential colimit as
a map induced by a morphism of sequential diagrams, including the coherences
of the [cocones](synthetic-homotopy-theory.cocones-under-sequential-diagrams.md).
Since the identifications have a free end point, these coherences are proven
by identification elimination.

The sequential colimit is constructed in two steps. The type family
`x ↦ (x₀ ＝ x)` is a
[fiberwise colimit](synthetic-homotopy-theory.fiberwise-cocones-under-dependent-sequential-diagrams.md)
of the families `y ↦ (pₙ ＝ y)`, because the total spaces are
[contractible](foundation-core.contractible-types.md). Then we apply
[base change](synthetic-homotopy-theory.base-change-fiberwise-colimits-total-sequential-diagrams.md)
of this fiberwise colimit along itself.

## Properties

### Powers of parallel identifications under a homotopy of maps

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {A' : UU l2} {X : UU l3}
  (i : A → X) (i' : A' → X) (a : A → A') (H : i ~ i' ∘ a)
  where

  compute-tr-Id-refl-concat-right-unit :
    {u v : X} (κ : u ＝ v) → tr (u ＝_) κ refl ＝ (κ ∙ refl) ∙ refl
  compute-tr-Id-refl-concat-right-unit refl = refl

  tr-concat-ap-htpy :
    {t : X} {x : A} (γ : t ＝ i x) {x' : A'} (α : a x ＝ x')
    {y : A} (g : x ＝ y) →
    tr (t ＝_) (H y) (γ ∙ ap i g) ＝
    (γ ∙ (H x ∙ ap i' α)) ∙ ap i' (inv α ∙ ap a g)
  tr-concat-ap-htpy {x = x} refl refl refl =
    compute-tr-Id-refl-concat-right-unit (H x)

  coherence-tr-concat-inv-concat-refl :
    {u : X} {x : A'} (κ : u ＝ i' x) →
    tr-concat-inv-concat κ κ
      ( compute-tr-Id-refl-concat-right-unit κ)
      ( compute-tr-Id-refl-concat-right-unit κ)
      ( (compute-tr-Id-refl-concat-right-unit κ ∙ refl) ∙ refl) ＝
    ( compute-tr-Id-refl-concat-right-unit κ ∙ refl) ∙
    ( ( preserves-concat-inv-concat-concat-ap i' refl refl refl
        ( κ ∙ refl)
        ( κ ∙ refl)) ∙
      ( refl))
  coherence-tr-concat-inv-concat-refl refl = refl

  coherence-tr-concat-ap-htpy-concat-inv-concat :
    {t t₂ : X} {x x₂ : A} (γ : t ＝ i x) (γ₂ : t₂ ＝ i x₂)
    {x' x₂' : A'} (α : a x ＝ x') (α₂ : a x₂ ＝ x₂')
    {z w : A} (g : x ＝ z) (q : x₂ ＝ z) (ω : x ＝ w) →
    ( ap
      ( tr (t₂ ＝_) (H w))
      ( preserves-concat-inv-concat-concat-ap i g q ω γ γ₂ ∙ refl)) ∙
    ( tr-concat-inv-concat (H z) (H w)
      ( tr-concat-ap-htpy γ α g)
      ( tr-concat-ap-htpy γ₂ α₂ q)
      ( (tr-concat-ap-htpy γ α ω ∙ refl) ∙ refl)) ＝
    ( ( tr-concat-ap-htpy γ₂ α₂ (concat-inv-concat g q ω)) ∙
      ( ap
        ( λ r → (γ₂ ∙ (H x₂ ∙ ap i' α₂)) ∙ ap i' r)
        ( ( preserves-concat-inv-concat-concat-ap a g q ω (inv α) (inv α₂)) ∙
          ( refl)))) ∙
    ( ( preserves-concat-inv-concat-concat-ap i'
        ( inv α ∙ ap a g)
        ( inv α₂ ∙ ap a q)
        ( inv α ∙ ap a ω)
        ( γ ∙ (H x ∙ ap i' α))
        ( γ₂ ∙ (H x₂ ∙ ap i' α₂))) ∙
      ( refl))
  coherence-tr-concat-ap-htpy-concat-inv-concat
    {x = x} refl refl refl refl refl refl refl =
    coherence-tr-concat-inv-concat-refl (H x)
```

```agda
  coherence-tr-concat-ap-htpy-succ-power-nat-parallel-Id :
    {t : X} {x : A} (γ : t ＝ i x) {x' : A'} (α : a x ＝ x')
    {y : A} (g q ω : x ＝ y)
    {ω₁ : t ＝ i y} (n₁ : γ ∙ ap i ω ＝ ω₁)
    {ω₂ : x' ＝ a y} (n₂ : inv α ∙ ap a ω ＝ ω₂)
    {ω₃ : t ＝ i' (a y)} (n₃ : (γ ∙ (H x ∙ ap i' α)) ∙ ap i' ω₂ ＝ ω₃)
    (n₄ : tr (t ＝_) (H y) ω₁ ＝ ω₃) →
    ( ap (tr (t ＝_) (H y)) n₁ ∙ n₄ ＝
      ( ( tr-concat-ap-htpy γ α ω) ∙
        ( ap (λ r → (γ ∙ (H x ∙ ap i' α)) ∙ ap i' r) n₂)) ∙
      ( n₃)) →
    ( ap
      ( tr (t ＝_) (H y))
      ( ( preserves-concat-inv-concat-concat-ap i g q ω γ γ) ∙
        ( ap (concat-inv-concat (γ ∙ ap i g) (γ ∙ ap i q)) n₁))) ∙
    ( tr-concat-inv-concat (H y) (H y)
      ( tr-concat-ap-htpy γ α g)
      ( tr-concat-ap-htpy γ α q)
      ( n₄)) ＝
    ( ( tr-concat-ap-htpy γ α (concat-inv-concat g q ω)) ∙
      ( ap
        ( λ r → (γ ∙ (H x ∙ ap i' α)) ∙ ap i' r)
        ( ( preserves-concat-inv-concat-concat-ap a g q ω (inv α) (inv α)) ∙
          ( ap
            ( concat-inv-concat (inv α ∙ ap a g) (inv α ∙ ap a q))
            ( n₂))))) ∙
    ( ( preserves-concat-inv-concat-concat-ap i'
        ( inv α ∙ ap a g)
        ( inv α ∙ ap a q)
        ( ω₂)
        ( γ ∙ (H x ∙ ap i' α))
        ( γ ∙ (H x ∙ ap i' α))) ∙
      ( ap
        ( concat-inv-concat
          ( (γ ∙ (H x ∙ ap i' α)) ∙ ap i' (inv α ∙ ap a g))
          ( (γ ∙ (H x ∙ ap i' α)) ∙ ap i' (inv α ∙ ap a q)))
        ( n₃)))
  coherence-tr-concat-ap-htpy-succ-power-nat-parallel-Id
    γ α g q ω refl refl refl ._ refl =
    coherence-tr-concat-ap-htpy-concat-inv-concat γ γ α α g q ω

  coherence-tr-concat-ap-htpy-power-nat-parallel-Id :
    (m : ℕ) {t : X} {x : A} (γ : t ＝ i x) {x' : A'} (α : a x ＝ x')
    {y : A} (g q : x ＝ y) →
    ( ap
      ( tr (t ＝_) (H y))
      ( preserves-power-nat-parallel-Id-concat-ap i m g q γ)) ∙
    ( tr-power-nat-parallel-Id m (H y)
      ( tr-concat-ap-htpy γ α g)
      ( tr-concat-ap-htpy γ α q)) ＝
    ( ( tr-concat-ap-htpy γ α (power-nat-parallel-Id m g q)) ∙
      ( ap
        ( λ r → (γ ∙ (H x ∙ ap i' α)) ∙ ap i' r)
        ( preserves-power-nat-parallel-Id-concat-ap a m g q (inv α)))) ∙
    ( preserves-power-nat-parallel-Id-concat-ap i' m
      ( inv α ∙ ap a g)
      ( inv α ∙ ap a q)
      ( γ ∙ (H x ∙ ap i' α)))
  coherence-tr-concat-ap-htpy-power-nat-parallel-Id zero-ℕ γ α {y} g q =
    ( compute-zero-tr-power-nat-parallel-Id (H y)
      ( tr-concat-ap-htpy γ α g)
      ( tr-concat-ap-htpy γ α q)) ∙
    ( inv right-unit) ∙
    ( inv right-unit)
  coherence-tr-concat-ap-htpy-power-nat-parallel-Id
    ( succ-ℕ m) {x = x} γ α {y} g q =
    ( ap
      ( ( ap
          ( tr (_ ＝_) (H y))
          ( preserves-power-nat-parallel-Id-concat-ap i (succ-ℕ m) g q γ)) ∙_)
      ( compute-succ-tr-power-nat-parallel-Id m (H y)
        ( tr-concat-ap-htpy γ α g)
        ( tr-concat-ap-htpy γ α q))) ∙
    ( coherence-tr-concat-ap-htpy-succ-power-nat-parallel-Id γ α g q
      ( power-nat-parallel-Id m g q)
      ( preserves-power-nat-parallel-Id-concat-ap i m g q γ)
      ( preserves-power-nat-parallel-Id-concat-ap a m g q (inv α))
      ( preserves-power-nat-parallel-Id-concat-ap i' m
        ( inv α ∙ ap a g)
        ( inv α ∙ ap a q)
        ( γ ∙ (H x ∙ ap i' α)))
      ( tr-power-nat-parallel-Id m (H y)
        ( tr-concat-ap-htpy γ α g)
        ( tr-concat-ap-htpy γ α q))
      ( coherence-tr-concat-ap-htpy-power-nat-parallel-Id m γ α g q))
```

### Homotopies of cocones on total spaces over total spaces

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : A → UU l2} {C : UU l3}
  (D : C → UU l4) (f : A → C) (g : (x : A) → B x → D (f x))
  where

  compute-ap-map-Σ-eq-pair-eq-fiber :
    {x : A} {y y' : B x} (e : y ＝ y') →
    ap (map-Σ D f g) (eq-pair-eq-fiber e) ＝ eq-pair-eq-fiber (ap (g x) e)
  compute-ap-map-Σ-eq-pair-eq-fiber refl = refl

module _
  {l1 l2 l3 : Level} {X : UU l1} {P : X → UU l2} {Q : X → UU l3}
  (F : (s : Σ X P) → Q (pr1 s) → Q (pr1 s))
  where

  tr-family-of-maps-total-space :
    {x x' : X} (κ : x ＝ x') {ρ : P x} {ρ' : P x'} (c : tr P κ ρ ＝ ρ')
    {σ : Q x} {σ' : Q x'} (c' : tr Q κ σ ＝ σ') →
    tr Q κ (F (x , ρ) σ) ＝ F (x' , ρ') σ'
  tr-family-of-maps-total-space refl refl refl = refl

  coherence-ap-tot-eq-pair-Σ-eq-pair-Σ :
    {x x' : X} (κ : x ＝ x') {ρ : P x} {ρ' : P x'} (c : tr P κ ρ ＝ ρ')
    {σ : Q x} {σ' : Q x'} (c' : tr Q κ σ ＝ σ')
    {σ₁ : Q x} (L : F (x , ρ) σ ＝ σ₁)
    {σ₁' : Q x'} (c₁ : tr Q κ σ₁ ＝ σ₁')
    {σ'' : Q x'} (L' : F (x' , ρ') σ' ＝ σ'') (ν : σ₁' ＝ σ'') →
    ( tr-family-of-maps-total-space κ c c' ∙ L' ＝
      ap (tr Q κ) L ∙ (c₁ ∙ ν)) →
    ( ap
      ( tot F)
      ( eq-pair-Σ
        ( eq-pair-Σ κ c)
        ( compute-tr-pr1-eq-pair-Σ Q κ c σ ∙ c'))) ∙
    ( eq-pair-eq-fiber L') ＝
    ( eq-pair-eq-fiber L) ∙
    ( ( eq-pair-Σ
        ( eq-pair-Σ κ c)
        ( compute-tr-pr1-eq-pair-Σ Q κ c σ₁ ∙ c₁)) ∙
      ( eq-pair-eq-fiber ν))
  coherence-ap-tot-eq-pair-Σ-eq-pair-Σ refl refl refl refl refl L' .L' refl =
    refl

module _
  {l : Level} {A : UU l} (m : ℕ)
  where

  compute-tr-family-of-maps-total-space-power-nat-parallel-Id :
    {t z z' : A} (κ : z ＝ z') {ρ : t ＝ z} {ρ' : t ＝ z'}
    (c : tr (t ＝_) κ ρ ＝ ρ')
    {σ : t ＝ z} {σ' : t ＝ z'} (c' : tr (t ＝_) κ σ ＝ σ') →
    tr-family-of-maps-total-space
      ( λ (s : Σ A (t ＝_)) → power-nat-parallel-Id m (pr2 s))
      ( κ)
      ( c)
      ( c') ＝
    tr-power-nat-parallel-Id m κ c c'
  compute-tr-family-of-maps-total-space-power-nat-parallel-Id refl refl refl =
    refl

module _
  {l1 l2 : Level} {A : UU l1} {B : UU l2} (f : A → B)
  where

  transpose-coherence-ap-concat :
    {x y : A} (n : x ＝ y) {u : B} (g : f y ＝ u) {v : B} (r : f x ＝ v)
    (w : v ＝ u) →
    ap f n ∙ g ＝ r ∙ w → g ∙ inv w ＝ ap f (inv n) ∙ r
  transpose-coherence-ap-concat refl g r refl s = right-unit ∙ s ∙ right-unit
```

### The fiberwise cocone of identifications with the base point

```agda
module _
  {l1 l2 : Level} {A : sequential-diagram l1}
  {X : UU l2} (c : cocone-sequential-diagram A X)
  (p∗ : point-sequential-diagram A)
  (let p = element-point-sequential-diagram A p∗)
  (let α = coherence-point-sequential-diagram A p∗)
  (let a = map-sequential-diagram A)
  (let i = map-cocone-sequential-diagram c)
  (let H = coherence-cocone-sequential-diagram c)
  (let B = dependent-sequential-diagram-Id-point-sequential-diagram A p∗)
  where

  identification-base-point-cocone-point-sequential-diagram :
    (n : ℕ) → i 0 (p 0) ＝ i n (p n)
  identification-base-point-cocone-point-sequential-diagram zero-ℕ = refl
  identification-base-point-cocone-point-sequential-diagram (succ-ℕ n) =
    ( identification-base-point-cocone-point-sequential-diagram n) ∙
    ( H n (p n) ∙ ap (i (succ-ℕ n)) (α n))

  fiberwise-cocone-Id-point-sequential-diagram :
    fiberwise-cocone-dependent-sequential-diagram B c (i 0 (p 0) ＝_)
  pr1 fiberwise-cocone-Id-point-sequential-diagram n y g =
    identification-base-point-cocone-point-sequential-diagram n ∙ ap (i n) g
  pr2 fiberwise-cocone-Id-point-sequential-diagram n y g =
    tr-concat-ap-htpy (i n) (i (succ-ℕ n)) (a n) (H n)
      ( identification-base-point-cocone-point-sequential-diagram n)
      ( α n)
      ( g)

  abstract
    up-total-cocone-fiberwise-cocone-Id-point-sequential-diagram :
      universal-property-sequential-colimit
        ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
          ( fiberwise-cocone-Id-point-sequential-diagram))
    up-total-cocone-fiberwise-cocone-Id-point-sequential-diagram =
      universal-property-is-sequential-colimit _
        ( is-equiv-is-contr _
          ( is-contr-sequential-colimit-is-contr-sequential-diagram
            ( up-standard-sequential-colimit)
            ( λ n → is-torsorial-Id (p n)))
          ( is-torsorial-Id (i 0 (p 0))))
```

### The sequential colimit of pairs of parallel identifications with the base point

```agda
  dependent-sequential-diagram-parallel-Id-point-sequential-diagram :
    dependent-sequential-diagram (total-sequential-diagram B) l1
  dependent-sequential-diagram-parallel-Id-point-sequential-diagram =
    base-change-total-dependent-sequential-diagram B B

  sequential-diagram-parallel-Id-point-sequential-diagram :
    sequential-diagram l1
  sequential-diagram-parallel-Id-point-sequential-diagram =
    total-sequential-diagram
      ( dependent-sequential-diagram-parallel-Id-point-sequential-diagram)

  cocone-parallel-Id-point-sequential-diagram :
    cocone-sequential-diagram
      ( sequential-diagram-parallel-Id-point-sequential-diagram)
      ( Σ (Σ X (i 0 (p 0) ＝_)) (λ s → i 0 (p 0) ＝ pr1 s))
  cocone-parallel-Id-point-sequential-diagram =
    total-cocone-fiberwise-cocone-dependent-sequential-diagram
      ( dependent-sequential-diagram-parallel-Id-point-sequential-diagram)
      ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
        ( fiberwise-cocone-Id-point-sequential-diagram))
      ( base-change-total-fiberwise-cocone-dependent-sequential-diagram B B c
        ( fiberwise-cocone-Id-point-sequential-diagram)
        ( fiberwise-cocone-Id-point-sequential-diagram))

  abstract
    up-cocone-parallel-Id-point-sequential-diagram :
      universal-property-sequential-colimit c →
      universal-property-sequential-colimit
        ( cocone-parallel-Id-point-sequential-diagram)
    up-cocone-parallel-Id-point-sequential-diagram up-c =
      up-total-cocone-base-change-total-fiberwise-cocone-dependent-sequential-diagram
        ( B)
        ( B)
        ( up-c)
        ( fiberwise-cocone-Id-point-sequential-diagram)
        ( up-total-cocone-fiberwise-cocone-Id-point-sequential-diagram)
        ( fiberwise-cocone-Id-point-sequential-diagram)
        ( up-total-cocone-fiberwise-cocone-Id-point-sequential-diagram)
```

### The power maps on parallel identifications

```agda
  module _
    (m : ℕ)
    where

    hom-power-nat-parallel-Id-point-sequential-diagram :
      hom-sequential-diagram
        ( sequential-diagram-parallel-Id-point-sequential-diagram)
        ( sequential-diagram-parallel-Id-point-sequential-diagram)
    pr1 hom-power-nat-parallel-Id-point-sequential-diagram n (s , q) =
      ( s , power-nat-parallel-Id m (pr2 s) q)
    pr2 hom-power-nat-parallel-Id-point-sequential-diagram n ((y , g) , q) =
      eq-pair-eq-fiber
        ( preserves-power-nat-parallel-Id-concat-ap (a n) m g q (inv (α n)))

    map-power-nat-parallel-Id-point-sequential-colimit :
      Σ (Σ X (i 0 (p 0) ＝_)) (λ s → i 0 (p 0) ＝ pr1 s) →
      Σ (Σ X (i 0 (p 0) ＝_)) (λ s → i 0 (p 0) ＝ pr1 s)
    map-power-nat-parallel-Id-point-sequential-colimit =
      tot (λ s → power-nat-parallel-Id m (pr2 s))

    htpy-cocone-map-power-nat-parallel-Id-point-sequential-colimit :
      htpy-cocone-sequential-diagram
        ( cocone-map-sequential-diagram
          ( cocone-parallel-Id-point-sequential-diagram)
          ( map-power-nat-parallel-Id-point-sequential-colimit))
        ( map-cocone-hom-sequential-diagram
          ( hom-power-nat-parallel-Id-point-sequential-diagram)
          ( cocone-parallel-Id-point-sequential-diagram))
    pr1 htpy-cocone-map-power-nat-parallel-Id-point-sequential-colimit
      n ((y , g) , q) =
      eq-pair-eq-fiber
        ( inv
          ( preserves-power-nat-parallel-Id-concat-ap (i n) m g q
            ( identification-base-point-cocone-point-sequential-diagram n)))
    pr2 htpy-cocone-map-power-nat-parallel-Id-point-sequential-colimit
      n ((y , g) , q) =
      ( coherence-ap-tot-eq-pair-Σ-eq-pair-Σ
        ( λ s → power-nat-parallel-Id m (pr2 s))
        ( H n y)
        ( pr2 fiberwise-cocone-Id-point-sequential-diagram n y g)
        ( pr2 fiberwise-cocone-Id-point-sequential-diagram n y q)
        ( inv
          ( preserves-power-nat-parallel-Id-concat-ap (i n) m g q
            ( identification-base-point-cocone-point-sequential-diagram n)))
        ( pr2 fiberwise-cocone-Id-point-sequential-diagram n y
          ( power-nat-parallel-Id m g q))
        ( inv
          ( preserves-power-nat-parallel-Id-concat-ap (i (succ-ℕ n)) m
            ( inv (α n) ∙ ap (a n) g)
            ( inv (α n) ∙ ap (a n) q)
            ( identification-base-point-cocone-point-sequential-diagram
              ( succ-ℕ n))))
        ( ap
          ( pr1 fiberwise-cocone-Id-point-sequential-diagram
            ( succ-ℕ n)
            ( a n y))
          ( preserves-power-nat-parallel-Id-concat-ap (a n) m g q
            ( inv (α n))))
        ( ( ap
            ( _∙
              ( inv
                ( preserves-power-nat-parallel-Id-concat-ap (i (succ-ℕ n)) m
                  ( inv (α n) ∙ ap (a n) g)
                  ( inv (α n) ∙ ap (a n) q)
                  ( identification-base-point-cocone-point-sequential-diagram
                    ( succ-ℕ n)))))
            ( compute-tr-family-of-maps-total-space-power-nat-parallel-Id m
              ( H n y)
              ( pr2 fiberwise-cocone-Id-point-sequential-diagram n y g)
              ( pr2 fiberwise-cocone-Id-point-sequential-diagram n y q))) ∙
          ( transpose-coherence-ap-concat
            ( tr (i 0 (p 0) ＝_) (H n y))
            ( preserves-power-nat-parallel-Id-concat-ap (i n) m g q
              ( identification-base-point-cocone-point-sequential-diagram n))
            ( _)
            ( _)
            ( _)
            ( coherence-tr-concat-ap-htpy-power-nat-parallel-Id
              ( i n)
              ( i (succ-ℕ n))
              ( a n)
              ( H n)
              ( m)
              ( identification-base-point-cocone-point-sequential-diagram n)
              ( α n)
              ( g)
              ( q))))) ∙
      ( ap
        ( λ u →
          ( eq-pair-eq-fiber
            ( inv
              ( preserves-power-nat-parallel-Id-concat-ap (i n) m g q
                ( identification-base-point-cocone-point-sequential-diagram
                  ( n))))) ∙
          ( ( coherence-cocone-sequential-diagram
              ( cocone-parallel-Id-point-sequential-diagram)
              ( n)
              ( (y , g) , power-nat-parallel-Id m g q)) ∙
            ( u)))
        ( inv
          ( compute-ap-map-Σ-eq-pair-eq-fiber
            ( λ s → i 0 (p 0) ＝ pr1 s)
            ( map-cocone-sequential-diagram
              ( total-cocone-fiberwise-cocone-dependent-sequential-diagram B c
                ( fiberwise-cocone-Id-point-sequential-diagram))
              ( succ-ℕ n))
            ( λ s →
              pr1 fiberwise-cocone-Id-point-sequential-diagram
                ( succ-ℕ n)
                ( pr1 s))
            ( preserves-power-nat-parallel-Id-concat-ap (a n) m g q
              ( inv (α n))))))
```
