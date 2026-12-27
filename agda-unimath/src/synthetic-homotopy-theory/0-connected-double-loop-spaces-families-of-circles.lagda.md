# Families of circles with 0-connected double loop spaces

```agda
module synthetic-homotopy-theory.0-connected-double-loop-spaces-families-of-circles where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.nonzero-integers

open import foundation.0-connected-types
open import foundation.0-maps
open import foundation.action-on-identifications-functions
open import foundation.contractible-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-propositional-truncation
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.negated-equality
open import foundation.propositional-truncations
open import foundation.truncated-maps
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.additive-maps-loop-spaces-integers
open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.connecting-maps-loop-spaces-dependent-pair-types
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.group-laws-multiplication-circle
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.winding-numbers-loops-circle
```

</details>

## Idea

Consider a type family `P` over `B` and a point `b₀ : B` such that the fiber
`P b₀` is a [circle](synthetic-homotopy-theory.circle.md), with a point `a₀`.
We give a criterion for the double loop space of `Σ B P` at `(b₀ , a₀)` to be
[0-connected](foundation.0-connected-types.md), i.e., for the second homotopy
group of `Σ B P` to be trivial. Suppose that

1. there is a [0-truncated map](foundation.0-maps.md) `c : S → B` with
   `c s₀ ＝ b₀`,
2. there is a [pointed map](structured-types.pointed-maps.md)
   `g : Ω (S , s₀) →∗ 𝕊¹` such that every double loop `α` of `S` with
   `Ω g α ＝ refl` is [merely equal](foundation.mere-equality.md) to `refl`, and
3. there is a loop `l ≠ refl` of `P b₀` at `a₀` that becomes trivial in `Σ B P`.

Then the double loop space of `Σ B P` is 0-connected.

Indeed, by the third assumption `l` is the value of the action on double loops
of the
[connecting map](synthetic-homotopy-theory.connecting-maps-loop-spaces-dependent-pair-types.md)
`∂ : (b₀ ＝ b₀) → P b₀`. Since `c` is 0-truncated, it induces an
[equivalence](foundation-core.equivalences.md) on double loop spaces. Thus
the [winding numbers](synthetic-homotopy-theory.winding-numbers-loops-circle.md)
of `Ω g` and of `Ω (∂ ∘ Ω c)` are two
[additive maps](synthetic-homotopy-theory.additive-maps-loop-spaces-integers.md)
from the double loop space of `S` to the integers, of which the first has
merely trivial kernel and the second is nonzero. Hence the second has merely
trivial kernel as well, and this kernel is the double loop space of `Σ B P`.

## Properties

### The winding number of the action on loops of a pointed map into the circle

```agda
module _
  {l : Level} {X : Pointed-Type l} (g : X →∗ 𝕊¹-Pointed-Type)
  where

  winding-number-map-Ω : type-Ω X → ℤ
  winding-number-map-Ω = winding-number-Ω-𝕊¹ ∘ map-Ω g

  is-additive-winding-number-map-Ω :
    is-additive-map-Ω-ℤ X winding-number-map-Ω
  is-additive-winding-number-map-Ω α β =
    ( ap winding-number-Ω-𝕊¹ (preserves-mul-map-Ω g)) ∙
    ( is-additive-winding-number-Ω-𝕊¹ (map-Ω g α) (map-Ω g β))

  is-refl-map-Ω-is-zero-winding-number-map-Ω :
    (α : type-Ω X) → is-zero-ℤ (winding-number-map-Ω α) → map-Ω g α ＝ refl
  is-refl-map-Ω-is-zero-winding-number-map-Ω α H =
    is-injective-winding-number-Ω-𝕊¹
      ( ( H) ∙
        ( inv
          ( preserves-refl-is-additive-map-Ω-ℤ
            ( 𝕊¹-Pointed-Type)
            ( winding-number-Ω-𝕊¹)
            ( is-additive-winding-number-Ω-𝕊¹))))

  is-zero-winding-number-map-Ω-is-refl-map-Ω :
    (α : type-Ω X) → map-Ω g α ＝ refl → is-zero-ℤ (winding-number-map-Ω α)
  is-zero-winding-number-map-Ω-is-refl-map-Ω α r =
    ( ap winding-number-Ω-𝕊¹ r) ∙
    ( preserves-refl-is-additive-map-Ω-ℤ
      ( 𝕊¹-Pointed-Type)
      ( winding-number-Ω-𝕊¹)
      ( is-additive-winding-number-Ω-𝕊¹))
```

### Transporting loops along an equivalence reflects triviality

```agda
module _
  {l1 l2 : Level} {F : UU l1} {F' : UU l2} (e : F ≃ F')
  {a : F} {a' : F'} (q : map-equiv e a ＝ a')
  where

  is-refl-is-refl-tr-ap-equiv :
    (ω : a ＝ a) → tr-type-Ω q (ap (map-equiv e) ω) ＝ refl → ω ＝ refl
  is-refl-is-refl-tr-ap-equiv ω r =
    is-injective-is-equiv
      ( is-emb-is-equiv (is-equiv-map-equiv e) a a)
      ( is-injective-is-equiv
        ( is-equiv-tr-type-Ω q)
        ( r ∙ inv (preserves-refl-tr-Ω q)))

  is-refl-tr-ap-equiv-is-refl :
    (ω : a ＝ a) → ω ＝ refl → tr-type-Ω q (ap (map-equiv e) ω) ＝ refl
  is-refl-tr-ap-equiv-is-refl ω r =
    ( ap (λ ω' → tr-type-Ω q (ap (map-equiv e) ω')) r) ∙
    ( preserves-refl-tr-Ω q)
```

### The criterion

```agda
module _
  {l1 l2 l3 : Level} {S : UU l1} {B : UU l2} (P : B → UU l3)
  (c : S → B) (H : is-0-map c) (s₀ : S)
  (g : Ω (S , s₀) →∗ 𝕊¹-Pointed-Type)
  (K :
    (α : refl {x = s₀} ＝ refl) → map-Ω g α ＝ refl →
    type-trunc-Prop (α ＝ refl))
  (e : P (c s₀) ≃ 𝕊¹)
  (let a₀ = map-inv-equiv e base-𝕊¹)
  (l : a₀ ＝ a₀) (N : l ≠ refl) (T : ap (pair {B = P} (c s₀)) l ＝ refl)
  where

  is-equiv-ap-ap-is-0-map : is-equiv (ap (ap c) {refl {x = s₀}} {refl})
  is-equiv-ap-ap-is-0-map =
    is-equiv-is-contr-map
      ( is-trunc-map-ap-is-trunc-map-succ neg-two-𝕋
        ( ap c)
        ( is-trunc-map-ap-is-trunc-map-succ neg-one-𝕋 c H s₀ s₀)
        ( refl)
        ( refl))

  pointed-map-connecting-map-Ω-Σ-family-of-circles :
    Ω (S , s₀) →∗ 𝕊¹-Pointed-Type
  pr1 pointed-map-connecting-map-Ω-Σ-family-of-circles =
    map-equiv e ∘ connecting-map-Ω-Σ P (c s₀) a₀ ∘ ap c
  pr2 pointed-map-connecting-map-Ω-Σ-family-of-circles =
    is-section-map-inv-equiv e base-𝕊¹

  compute-ap-pointed-map-connecting-map-Ω-Σ-family-of-circles :
    (α : refl {x = s₀} ＝ refl) →
    ap (map-equiv e ∘ connecting-map-Ω-Σ P (c s₀) a₀ ∘ ap c) α ＝
    ap (map-equiv e) (ap-connecting-map-Ω-Σ P (c s₀) a₀ (ap (ap c) α))
  compute-ap-pointed-map-connecting-map-Ω-Σ-family-of-circles α =
    ( ap-comp (map-equiv e) (connecting-map-Ω-Σ P (c s₀) a₀ ∘ ap c) α) ∙
    ( ap
      ( ap (map-equiv e))
      ( ap-comp (connecting-map-Ω-Σ P (c s₀) a₀) (ap c) α))

  is-refl-ap-connecting-map-is-refl-map-Ω-family-of-circles :
    (α : refl {x = s₀} ＝ refl) →
    map-Ω pointed-map-connecting-map-Ω-Σ-family-of-circles α ＝ refl →
    ap-connecting-map-Ω-Σ P (c s₀) a₀ (ap (ap c) α) ＝ refl
  is-refl-ap-connecting-map-is-refl-map-Ω-family-of-circles α r =
    is-refl-is-refl-tr-ap-equiv e
      ( is-section-map-inv-equiv e base-𝕊¹)
      ( ap-connecting-map-Ω-Σ P (c s₀) a₀ (ap (ap c) α))
      ( ( ap
          ( tr-type-Ω (is-section-map-inv-equiv e base-𝕊¹))
          ( inv
            ( compute-ap-pointed-map-connecting-map-Ω-Σ-family-of-circles
              ( α)))) ∙
        ( r))

  is-refl-map-Ω-is-refl-ap-connecting-map-family-of-circles :
    (α : refl {x = s₀} ＝ refl) →
    ap-connecting-map-Ω-Σ P (c s₀) a₀ (ap (ap c) α) ＝ refl →
    map-Ω pointed-map-connecting-map-Ω-Σ-family-of-circles α ＝ refl
  is-refl-map-Ω-is-refl-ap-connecting-map-family-of-circles α r =
    ( ap
      ( tr-type-Ω (is-section-map-inv-equiv e base-𝕊¹))
      ( compute-ap-pointed-map-connecting-map-Ω-Σ-family-of-circles α)) ∙
    ( is-refl-tr-ap-equiv-is-refl e
      ( is-section-map-inv-equiv e base-𝕊¹)
      ( ap-connecting-map-Ω-Σ P (c s₀) a₀ (ap (ap c) α))
      ( r))

  double-loop-nontrivial-loop-family-of-circles : refl {x = s₀} ＝ refl
  double-loop-nontrivial-loop-family-of-circles =
    map-inv-is-equiv
      ( is-equiv-ap-ap-is-0-map)
      ( double-loop-is-trivial-ap-inclusion-fiber P (c s₀) a₀ l T)

  is-nonzero-winding-number-double-loop-nontrivial-loop-family-of-circles :
    is-nonzero-ℤ
      ( winding-number-map-Ω
        ( pointed-map-connecting-map-Ω-Σ-family-of-circles)
        ( double-loop-nontrivial-loop-family-of-circles))
  is-nonzero-winding-number-double-loop-nontrivial-loop-family-of-circles z =
    N ( ( inv
          ( compute-ap-connecting-map-double-loop-is-trivial-ap-inclusion-fiber
            ( P)
            ( c s₀)
            ( a₀)
            ( l)
            ( T))) ∙
        ( ap
          ( ap-connecting-map-Ω-Σ P (c s₀) a₀)
          ( inv
            ( is-section-map-inv-is-equiv
              ( is-equiv-ap-ap-is-0-map)
              ( double-loop-is-trivial-ap-inclusion-fiber P (c s₀) a₀ l T)))) ∙
        ( is-refl-ap-connecting-map-is-refl-map-Ω-family-of-circles
          ( double-loop-nontrivial-loop-family-of-circles)
          ( is-refl-map-Ω-is-zero-winding-number-map-Ω
            ( pointed-map-connecting-map-Ω-Σ-family-of-circles)
            ( double-loop-nontrivial-loop-family-of-circles)
            ( z))))

  is-mere-eq-refl-is-refl-ap-connecting-map-family-of-circles :
    (β : refl {x = c s₀} ＝ refl) →
    ap-connecting-map-Ω-Σ P (c s₀) a₀ β ＝ refl → type-trunc-Prop (β ＝ refl)
  is-mere-eq-refl-is-refl-ap-connecting-map-family-of-circles β r =
    map-trunc-Prop
      ( λ q →
        ( inv (is-section-map-inv-is-equiv is-equiv-ap-ap-is-0-map β)) ∙
        ( ap (ap (ap c)) q))
      ( is-mere-eq-refl-is-zero-is-additive-map-Ω-ℤ
        ( Ω (S , s₀))
        ( winding-number-map-Ω g)
        ( winding-number-map-Ω
          ( pointed-map-connecting-map-Ω-Σ-family-of-circles))
        ( is-additive-winding-number-map-Ω g)
        ( is-additive-winding-number-map-Ω
          ( pointed-map-connecting-map-Ω-Σ-family-of-circles))
        ( λ α z →
          K α (is-refl-map-Ω-is-zero-winding-number-map-Ω g α z))
        ( double-loop-nontrivial-loop-family-of-circles)
        ( is-nonzero-winding-number-double-loop-nontrivial-loop-family-of-circles)
        ( map-inv-is-equiv is-equiv-ap-ap-is-0-map β)
        ( is-zero-winding-number-map-Ω-is-refl-map-Ω
          ( pointed-map-connecting-map-Ω-Σ-family-of-circles)
          ( map-inv-is-equiv is-equiv-ap-ap-is-0-map β)
          ( is-refl-map-Ω-is-refl-ap-connecting-map-family-of-circles
            ( map-inv-is-equiv is-equiv-ap-ap-is-0-map β)
            ( ( ap
                ( ap-connecting-map-Ω-Σ P (c s₀) a₀)
                ( is-section-map-inv-is-equiv is-equiv-ap-ap-is-0-map β)) ∙
              ( r)))))

  is-0-connected-Ω²-Σ-family-of-circles :
    is-0-connected
      ( Id {A = Id {A = Σ B P} (c s₀ , a₀) (c s₀ , a₀)} refl refl)
  is-0-connected-Ω²-Σ-family-of-circles =
    is-0-connected-Ω²-Σ-is-mere-eq-refl-is-refl-ap-connecting-map P
      ( c s₀)
      ( a₀)
      ( is-trunc-equiv one-𝕋 𝕊¹ e is-1-type-𝕊¹ a₀ a₀)
      ( is-mere-eq-refl-is-refl-ap-connecting-map-family-of-circles)
```
