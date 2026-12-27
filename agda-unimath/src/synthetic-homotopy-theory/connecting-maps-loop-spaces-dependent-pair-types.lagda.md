# Connecting maps of loop spaces of dependent pair types

```agda
module synthetic-homotopy-theory.connecting-maps-loop-spaces-dependent-pair-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.universe-levels
```

</details>

## Idea

Consider a type family `P` over `B`, a point `b₀ : B` and a point `a₀ : P b₀`.
The
{{#concept "connecting map" Disambiguation="of a type family" Agda=connecting-map-Ω-Σ}}
is the map

```text
  ∂ : (b₀ ＝ b₀) → P b₀,    ∂ p := tr P p a₀.
```

Its [fiber](foundation-core.fibers-of-maps.md) at `a₀` is the
[loop space](synthetic-homotopy-theory.loop-spaces.md) of `Σ B P` at
`(b₀ , a₀)`. Consequently, the double loop space of `Σ B P` is the fiber at
`refl` of the action of `∂` on identifications

```text
  ap ∂ : (refl ＝ refl) → (a₀ ＝ a₀).
```

Furthermore, the map `p ↦ (∂ p , eq-pair-Σ p refl)` is an
[equivalence](foundation-core.equivalences.md) from `b₀ ＝ b₀` to the fiber at
`(b₀ , a₀)` of the inclusion `y ↦ (b₀ , y)` of `P b₀` into `Σ B P`. It follows
that every loop `l : a₀ ＝ a₀` of `P b₀` that becomes trivial in `Σ B P` is of
the form `ap ∂ α` for a double loop `α` of `B`.

## Definitions

### The connecting map

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (b₀ : B) (a₀ : P b₀)
  where

  connecting-map-Ω-Σ : (b₀ ＝ b₀) → P b₀
  connecting-map-Ω-Σ p = tr P p a₀

  ap-connecting-map-Ω-Σ : (refl {x = b₀} ＝ refl) → (a₀ ＝ a₀)
  ap-connecting-map-Ω-Σ = ap connecting-map-Ω-Σ
```

## Properties

### The loop space of a fiber

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (f : X → Y)
  where

  equiv-tr-Id-left-ap :
    {x x' : X} (r : x ＝ x') {y : Y} (q : f x ＝ y) (q' : f x' ＝ y) →
    (tr (λ z → f z ＝ y) r q ＝ q') ≃ (q ＝ ap f r ∙ q')
  equiv-tr-Id-left-ap refl q q' = id-equiv

  equiv-Ω-fiber :
    (x : X) →
    Id {A = fiber f (f x)} (x , refl) (x , refl) ≃
    fiber (ap f {x} {x}) refl
  equiv-Ω-fiber x =
    ( equiv-tot
      ( λ r →
        ( equiv-concat (inv right-unit) refl) ∘e
        ( equiv-inv refl (ap f r ∙ refl)) ∘e
        ( equiv-tr-Id-left-ap r refl refl))) ∘e
    ( equiv-pair-eq-Σ (x , refl) (x , refl))
```

### The double loop space of a dependent pair type is a fiber of the action on identifications of the connecting map

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (b₀ : B) (a₀ : P b₀)
  where

  equiv-fiber-ap-connecting-map-Ω²-Σ :
    Id {A = Id {A = Σ B P} (b₀ , a₀) (b₀ , a₀)} refl refl ≃
    fiber (ap-connecting-map-Ω-Σ P b₀ a₀) refl
  equiv-fiber-ap-connecting-map-Ω²-Σ =
    ( equiv-Ω-fiber (connecting-map-Ω-Σ P b₀ a₀) refl) ∘e
    ( equiv-ap (equiv-pair-eq-Σ (b₀ , a₀) (b₀ , a₀)) refl refl)
```

### The loop space of the base is a fiber of the inclusion of the fiber

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (b₀ : B) (a₀ : P b₀)
  where

  map-fiber-inclusion-connecting-map-Ω-Σ :
    (b₀ ＝ b₀) → Σ (P b₀) (λ y → Id {A = Σ B P} (b₀ , a₀) (b₀ , y))
  map-fiber-inclusion-connecting-map-Ω-Σ p =
    ( connecting-map-Ω-Σ P b₀ a₀ p , eq-pair-Σ p refl)

  map-total-Id-connecting-map-Ω-Σ :
    (b₀ ＝ b₀) →
    Σ (b₀ ＝ b₀) (λ p → Σ (P b₀) (λ y → connecting-map-Ω-Σ P b₀ a₀ p ＝ y))
  map-total-Id-connecting-map-Ω-Σ p =
    ( p , connecting-map-Ω-Σ P b₀ a₀ p , refl)

  is-equiv-map-total-Id-connecting-map-Ω-Σ :
    is-equiv map-total-Id-connecting-map-Ω-Σ
  is-equiv-map-total-Id-connecting-map-Ω-Σ =
    is-equiv-is-invertible
      ( pr1)
      ( λ where (p , ._ , refl) → refl)
      ( refl-htpy)

  abstract
    is-equiv-map-fiber-inclusion-connecting-map-Ω-Σ :
      is-equiv map-fiber-inclusion-connecting-map-Ω-Σ
    is-equiv-map-fiber-inclusion-connecting-map-Ω-Σ =
      is-equiv-comp
        ( tot (λ y → eq-pair-Σ' {s = (b₀ , a₀)} {t = (b₀ , y)}))
        ( map-left-swap-Σ ∘ map-total-Id-connecting-map-Ω-Σ)
        ( is-equiv-comp
          ( map-left-swap-Σ)
          ( map-total-Id-connecting-map-Ω-Σ)
          ( is-equiv-map-total-Id-connecting-map-Ω-Σ)
          ( is-equiv-map-left-swap-Σ))
        ( is-equiv-tot-is-fiberwise-equiv
          ( λ y → is-equiv-eq-pair-Σ (b₀ , a₀) (b₀ , y)))
```

### Loops of the fiber that are trivial in the total space are in the image of the connecting map

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (b₀ : B)
  where

  compute-tr-Id-inclusion-fiber :
    {s : Σ B P} {y y' : P b₀} (l : y ＝ y') (q : s ＝ (b₀ , y)) →
    tr (λ z → s ＝ (b₀ , z)) l q ＝ q ∙ ap (pair b₀) l
  compute-tr-Id-inclusion-fiber refl q = inv right-unit

module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (b₀ : B) (a₀ : P b₀)
  (l : a₀ ＝ a₀) (H : ap (pair {B = P} b₀) l ＝ refl)
  where

  eq-map-fiber-inclusion-is-trivial-ap-inclusion-fiber :
    map-fiber-inclusion-connecting-map-Ω-Σ P b₀ a₀ refl ＝
    map-fiber-inclusion-connecting-map-Ω-Σ P b₀ a₀ refl
  eq-map-fiber-inclusion-is-trivial-ap-inclusion-fiber =
    eq-pair-Σ l (compute-tr-Id-inclusion-fiber P b₀ l refl ∙ H)

  double-loop-is-trivial-ap-inclusion-fiber : refl {x = b₀} ＝ refl
  double-loop-is-trivial-ap-inclusion-fiber =
    map-inv-is-equiv
      ( is-emb-is-equiv
        ( is-equiv-map-fiber-inclusion-connecting-map-Ω-Σ P b₀ a₀)
        ( refl)
        ( refl))
      ( eq-map-fiber-inclusion-is-trivial-ap-inclusion-fiber)

  compute-ap-connecting-map-double-loop-is-trivial-ap-inclusion-fiber :
    ap-connecting-map-Ω-Σ P b₀ a₀
      ( double-loop-is-trivial-ap-inclusion-fiber) ＝
    l
  compute-ap-connecting-map-double-loop-is-trivial-ap-inclusion-fiber =
    ( ap-comp
      ( pr1)
      ( map-fiber-inclusion-connecting-map-Ω-Σ P b₀ a₀)
      ( double-loop-is-trivial-ap-inclusion-fiber)) ∙
    ( ap
      ( ap pr1)
      ( is-section-map-inv-is-equiv
        ( is-emb-is-equiv
          ( is-equiv-map-fiber-inclusion-connecting-map-Ω-Σ P b₀ a₀)
          ( refl)
          ( refl))
        ( eq-map-fiber-inclusion-is-trivial-ap-inclusion-fiber))) ∙
    ( ap-pr1-eq-pair-Σ l (compute-tr-Id-inclusion-fiber P b₀ l refl ∙ H))
```

### The double loop space of a dependent pair type is 0-connected if and only if the action on identifications of the connecting map has merely trivial fiber at `refl`

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (b₀ : B) (a₀ : P b₀)
  where

  is-mere-eq-refl-is-refl-ap-connecting-map-is-0-connected-Ω²-Σ :
    is-0-connected (Id {A = Id {A = Σ B P} (b₀ , a₀) (b₀ , a₀)} refl refl) →
    (α : refl {x = b₀} ＝ refl) → ap-connecting-map-Ω-Σ P b₀ a₀ α ＝ refl →
    type-trunc-Prop (α ＝ refl)
  is-mere-eq-refl-is-refl-ap-connecting-map-is-0-connected-Ω²-Σ H α r =
    map-trunc-Prop
      ( ap pr1)
      ( mere-eq-is-0-connected
        ( is-0-connected-equiv'
          ( equiv-fiber-ap-connecting-map-Ω²-Σ P b₀ a₀)
          ( H))
        ( α , r)
        ( refl , refl))

  is-0-connected-Ω²-Σ-is-mere-eq-refl-is-refl-ap-connecting-map :
    is-set (a₀ ＝ a₀) →
    ( (α : refl {x = b₀} ＝ refl) → ap-connecting-map-Ω-Σ P b₀ a₀ α ＝ refl →
      type-trunc-Prop (α ＝ refl)) →
    is-0-connected (Id {A = Id {A = Σ B P} (b₀ , a₀) (b₀ , a₀)} refl refl)
  is-0-connected-Ω²-Σ-is-mere-eq-refl-is-refl-ap-connecting-map H K =
    is-0-connected-equiv
      ( equiv-fiber-ap-connecting-map-Ω²-Σ P b₀ a₀)
      ( is-0-connected-mere-eq
        ( refl , refl)
        ( λ (α , r) →
          map-trunc-Prop
            ( λ q →
              eq-pair-Σ
                ( inv q)
                ( eq-is-prop (H (ap-connecting-map-Ω-Σ P b₀ a₀ α) refl)))
            ( K α r)))
```

### The sequence of loop spaces of a dependent pair type

Consider the sequence

```text
           ap ∂                   ap (pair b₀)               ap pr1          ∂
  Ω² B ----------> Ω (P b₀ , a₀) --------------> Ω (Σ B P) ----------> Ω B ------> P b₀.
```

We show that every loop in `Σ B P` that is sent to `refl` by `ap pr1` is in the
image of `ap (pair b₀)`, and that `∂` sends every loop in the image of `ap pr1`
to the base point `a₀`.

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (b₀ : B) (a₀ : P b₀)
  where

  compute-eq-pair-Σ-refl-ap-inclusion-fiber :
    {a : P b₀} (r : a₀ ＝ a) → eq-pair-Σ refl r ＝ ap (pair {B = P} b₀) r
  compute-eq-pair-Σ-refl-ap-inclusion-fiber refl = refl

  loop-fiber-is-refl-eq-pair-Σ :
    (β : b₀ ＝ b₀) → β ＝ refl → tr P β a₀ ＝ a₀ → a₀ ＝ a₀
  loop-fiber-is-refl-eq-pair-Σ .refl refl r = r

  compute-ap-inclusion-fiber-loop-fiber-is-refl-eq-pair-Σ :
    (β : b₀ ＝ b₀) (t : β ＝ refl) (r : tr P β a₀ ＝ a₀) →
    ap (pair {B = P} b₀) (loop-fiber-is-refl-eq-pair-Σ β t r) ＝
    eq-pair-Σ β r
  compute-ap-inclusion-fiber-loop-fiber-is-refl-eq-pair-Σ .refl refl r =
    inv (compute-eq-pair-Σ-refl-ap-inclusion-fiber r)

  module _
    (e : Id {A = Σ B P} (b₀ , a₀) (b₀ , a₀)) (H : ap pr1 e ＝ refl)
    where

    loop-fiber-is-refl-ap-pr1 : a₀ ＝ a₀
    loop-fiber-is-refl-ap-pr1 =
      loop-fiber-is-refl-eq-pair-Σ
        ( pr1 (pair-eq-Σ e))
        ( ( inv
            ( ap-pr1-eq-pair-Σ (pr1 (pair-eq-Σ e)) (pr2 (pair-eq-Σ e)))) ∙
          ( ap (ap pr1) (is-section-pair-eq-Σ (b₀ , a₀) (b₀ , a₀) e)) ∙
          ( H))
        ( pr2 (pair-eq-Σ e))

    compute-ap-inclusion-fiber-loop-fiber-is-refl-ap-pr1 :
      ap (pair {B = P} b₀) loop-fiber-is-refl-ap-pr1 ＝ e
    compute-ap-inclusion-fiber-loop-fiber-is-refl-ap-pr1 =
      ( compute-ap-inclusion-fiber-loop-fiber-is-refl-eq-pair-Σ
        ( pr1 (pair-eq-Σ e))
        ( ( inv
            ( ap-pr1-eq-pair-Σ (pr1 (pair-eq-Σ e)) (pr2 (pair-eq-Σ e)))) ∙
          ( ap (ap pr1) (is-section-pair-eq-Σ (b₀ , a₀) (b₀ , a₀) e)) ∙
          ( H))
        ( pr2 (pair-eq-Σ e))) ∙
      ( is-section-pair-eq-Σ (b₀ , a₀) (b₀ , a₀) e)

  is-point-connecting-map-ap-pr1 :
    (e : Id {A = Σ B P} (b₀ , a₀) (b₀ , a₀)) →
    connecting-map-Ω-Σ P b₀ a₀ (ap pr1 e) ＝ a₀
  is-point-connecting-map-ap-pr1 e =
    ( ap
      ( connecting-map-Ω-Σ P b₀ a₀)
      ( ( ap (ap pr1) (inv (is-section-pair-eq-Σ (b₀ , a₀) (b₀ , a₀) e))) ∙
        ( ap-pr1-eq-pair-Σ (pr1 (pair-eq-Σ e)) (pr2 (pair-eq-Σ e))))) ∙
    ( pr2 (pair-eq-Σ e))
```
