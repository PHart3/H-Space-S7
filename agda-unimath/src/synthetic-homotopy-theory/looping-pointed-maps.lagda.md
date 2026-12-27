# Looping pointed maps

```agda
module synthetic-homotopy-theory.looping-pointed-maps where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.connected-types
open import foundation.contractible-maps
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.dependent-products-contractible-types
open import foundation.dependent-products-propositions
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.fibers-of-maps
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.propositions
open import foundation.retracts-of-types
open import foundation.sets
open import foundation.subtypes
open import foundation.subuniverse-of-contractible-types
open import foundation.truncated-types
open import foundation.truncation-levels
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.type-theoretic-principle-of-choice
open import foundation.universal-property-identity-types
open import foundation.universe-levels

open import structured-types.pointed-homotopies
open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.iterated-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.pointed-maps-connected-types
```

</details>

## Idea

Consider [pointed types](structured-types.pointed-types.md) `X` and `Y` with
base points `x₀` and `y₀`. The
[action on loop spaces](synthetic-homotopy-theory.functoriality-loop-spaces.md)
is a map

```text
  Ω : (X →∗ Y) → (Ω X →∗ Ω Y).
```

Following {{#cite Warn23}}, we describe its
[fibers](foundation-core.fibers-of-maps.md). For a map of based identity types
`h : (x₀ ＝ a) → (y₀ ＝ b)` and `p : x₀ ＝ a`, there is a pointed map
`Ω X →∗ Ω Y` given by `q ↦ h (q ∙ p) ∙ (h p)⁻¹`. For a pointed map
`α : Ω X →∗ Ω Y` and `a : X`, write `P α a` for the type of triples consisting
of a point `b : Y`, a map `h : (x₀ ＝ a) → (y₀ ＝ b)`, and for every `p : x₀ ＝ a`
an identification of `α` with the pointed map of `h` at `p`. Then the fiber of
`Ω` at `α` is the type of sections of `P α`.

Suppose that `X` is [0-connected](foundation.0-connected-types.md) and that the
type of pointed maps `Ω X →∗ Ω Y` is a [set](foundation-core.sets.md). Call `α`
**equivariant** if it is identified with the pointed map of its underlying map
at every loop `p`, i.e., if `α q ＝ α (q ∙ p) ∙ (α p)⁻¹`. If `α` is equivariant,
then `P α x₀` is [contractible](foundation-core.contractible-types.md), hence
so is the fiber of `Ω` at `α`. This has two consequences.

- If `Ω X` is also 0-connected, then every `α` is equivariant, so `Ω` is an
  [equivalence](foundation-core.equivalences.md).
- If `Y` is a [1-type](foundation-core.1-types.md), then `Ω` is an equivalence
  from `X →∗ Y` to the type of maps `Ω X → Ω Y` that preserve concatenation.

By induction we obtain the
{{#concept "pointed mapping theorem" Agda=is-equiv-mul-hom-iterated-Ω-pointed-map}}:
if `X` is `n`-connected and `Y` is `n+1`-truncated, then looping `n + 1` times
is an equivalence from `X →∗ Y` to the type of maps `Ωⁿ⁺¹ X → Ωⁿ⁺¹ Y` that
preserve concatenation. Here the
[iterated loop spaces](synthetic-homotopy-theory.iterated-loop-spaces.md) are
defined by recursion on the inside, `Ωⁿ⁺¹ X := Ωⁿ (Ω X)`.

## Definitions

### The pointed map of loop spaces of a map of based identity types

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  {a : type-Pointed-Type X} {b : type-Pointed-Type Y}
  (h : point-Pointed-Type X ＝ a → point-Pointed-Type Y ＝ b)
  (p : point-Pointed-Type X ＝ a)
  where

  map-Ω-map-based-Id : type-Ω X → type-Ω Y
  map-Ω-map-based-Id q = h (q ∙ p) ∙ inv (h p)

  pointed-map-Ω-map-based-Id : Ω X →∗ Ω Y
  pointed-map-Ω-map-based-Id = (map-Ω-map-based-Id , right-inv (h p))
```

### Equivariant maps of based identity types

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (α : Ω X →∗ Ω Y)
  where

  equivariant-map-based-Id : type-Pointed-Type X → UU (l1 ⊔ l2)
  equivariant-map-based-Id a =
    Σ ( type-Pointed-Type Y)
      ( λ b →
        Σ ( point-Pointed-Type X ＝ a → point-Pointed-Type Y ＝ b)
          ( λ h →
            (p : point-Pointed-Type X ＝ a) →
            α ＝ pointed-map-Ω-map-based-Id X Y h p))

  is-equivariant-pointed-map-Ω : UU (l1 ⊔ l2)
  is-equivariant-pointed-map-Ω =
    (p : type-Ω X) →
    α ＝ pointed-map-Ω-map-based-Id X Y (map-pointed-map α) p
```

### Maps of loop spaces that preserve concatenation

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  where

  preserves-mul-map-Ω-Prop :
    is-1-type (type-Pointed-Type Y) → (type-Ω X → type-Ω Y) → Prop (l1 ⊔ l2)
  preserves-mul-map-Ω-Prop K φ =
    Π-Prop
      ( type-Ω X)
      ( λ p →
        Π-Prop
          ( type-Ω X)
          ( λ q → Id-Prop (type-Ω Y , K _ _) (φ (p ∙ q)) (φ p ∙ φ q)))

  mul-hom-Ω : UU (l1 ⊔ l2)
  mul-hom-Ω =
    Σ ( type-Ω X → type-Ω Y)
      ( λ φ → (p q : type-Ω X) → φ (p ∙ q) ＝ φ p ∙ φ q)

  mul-hom-Ω-pointed-map : (X →∗ Y) → mul-hom-Ω
  mul-hom-Ω-pointed-map f = (map-Ω f , λ p q → preserves-mul-map-Ω f)

mul-hom-iterated-Ω :
  {l1 l2 : Level} → ℕ → Pointed-Type l1 → Pointed-Type l2 → UU (l1 ⊔ l2)
mul-hom-iterated-Ω n X Y =
  mul-hom-Ω (iterated-loop-space' n X) (iterated-loop-space' n Y)

mul-hom-iterated-Ω-pointed-map :
  {l1 l2 : Level} (n : ℕ) (X : Pointed-Type l1) (Y : Pointed-Type l2) →
  (X →∗ Y) → mul-hom-iterated-Ω n X Y
mul-hom-iterated-Ω-pointed-map n X Y f =
  mul-hom-Ω-pointed-map
    ( iterated-loop-space' n X)
    ( iterated-loop-space' n Y)
    ( pointed-map-iterated-loop-space' n f)
```

## Properties

### The pointed map of loop spaces of the map of based identity types of a pointed map

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) {Y : UU l2}
  (F : type-Pointed-Type X → Y)
  where

  map-based-Id-eq-point :
    {y : Y} → y ＝ F (point-Pointed-Type X) →
    (a : type-Pointed-Type X) → point-Pointed-Type X ＝ a → y ＝ F a
  map-based-Id-eq-point e a p = e ∙ ap F p

  is-equiv-map-based-Id-eq-point :
    {y : Y} → is-equiv (map-based-Id-eq-point {y})
  is-equiv-map-based-Id-eq-point =
    is-equiv-right-factor
      ( ev-refl (point-Pointed-Type X))
      ( map-based-Id-eq-point)
      ( is-equiv-ev-refl (point-Pointed-Type X))
      ( is-equiv-htpy id (λ e → right-unit) is-equiv-id)

  compute-pointed-map-Ω-map-based-Id-eq-point :
    {y : Y} (e : y ＝ F (point-Pointed-Type X)) →
    pointed-map-Ω-map-based-Id X (Y , y)
      ( map-based-Id-eq-point e (point-Pointed-Type X))
      ( refl) ＝
    pointed-map-Ω {A = X} {B = (Y , y)} (F , inv e)
  compute-pointed-map-Ω-map-based-Id-eq-point refl =
    eq-pointed-htpy _ _ ((λ q → right-unit ∙ ap (ap F) right-unit) , refl)
```

### The fiber of the action on loop spaces is the type of sections of the family of equivariant maps of based identity types

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (α : Ω X →∗ Ω Y)
  where

  equiv-fiber-pointed-map-Ω :
    fiber (pointed-map-Ω {A = X} {B = Y}) α ≃
    ((a : type-Pointed-Type X) → equivariant-map-based-Id X Y α a)
  equiv-fiber-pointed-map-Ω =
    ( inv-equiv
      ( ( equiv-tot (λ F → distributive-Π-Σ)) ∘e
        ( distributive-Π-Σ))) ∘e
    ( equiv-tot
      ( λ F →
        equiv-tot
          ( λ h →
            inv-equiv
              ( equiv-ev-refl
                ( point-Pointed-Type X)
                { B =
                  λ a p → α ＝ pointed-map-Ω-map-based-Id X Y (h a) p})))) ∘e
    ( equiv-tot
      ( λ F →
        equiv-Σ-equiv-base
          ( λ h →
            α ＝
            pointed-map-Ω-map-based-Id X Y
              ( h (point-Pointed-Type X))
              ( refl))
          ( map-based-Id-eq-point X F ,
            is-equiv-map-based-Id-eq-point X F))) ∘e
    ( equiv-tot
      ( λ F →
        equiv-tot
          ( λ e →
            ( equiv-concat'
              ( α)
              ( inv (compute-pointed-map-Ω-map-based-Id-eq-point X F e))) ∘e
            ( equiv-inv (pointed-map-Ω (F , inv e)) α)))) ∘e
    ( equiv-tot
      ( λ F →
        inv-equiv
          ( equiv-Σ-equiv-base
            ( λ e → pointed-map-Ω {A = X} {B = Y} (F , e) ＝ α)
            ( equiv-inv
              ( point-Pointed-Type Y)
              ( F (point-Pointed-Type X)))))) ∘e
    ( associative-Σ)
```

### If pointed maps of loop spaces form a set, then the type of equivariant maps of based identity types at the base point is contractible for every equivariant pointed map

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  where

  eq-map-Ω-map-based-Id-refl :
    {b : type-Pointed-Type Y} (c : point-Pointed-Type Y ＝ b)
    (h : type-Ω X → point-Pointed-Type Y ＝ b) →
    Id
      { A =
        Σ ( type-Pointed-Type Y)
          ( λ b' → type-Ω X → point-Pointed-Type Y ＝ b')}
      ( point-Pointed-Type Y , λ q → h (q ∙ refl) ∙ inv c)
      ( b , h)
  eq-map-Ω-map-based-Id-refl refl h =
    ap
      ( pair (point-Pointed-Type Y))
      ( eq-htpy (λ q → right-unit ∙ ap h right-unit))

  module _
    (S : is-set (Ω X →∗ Ω Y)) (α : Ω X →∗ Ω Y)
    (m : is-equivariant-pointed-map-Ω X Y α)
    where

    abstract
      is-contr-equivariant-map-based-Id-point :
        is-contr (equivariant-map-based-Id X Y α (point-Pointed-Type X))
      is-contr-equivariant-map-based-Id-point =
        is-contr-equiv'
          ( Σ ( Σ ( type-Pointed-Type Y)
                  ( λ b → type-Ω X → point-Pointed-Type Y ＝ b))
              ( λ t →
                (p : type-Ω X) →
                α ＝ pointed-map-Ω-map-based-Id X Y (pr2 t) p))
          ( associative-Σ)
          ( ( ( point-Pointed-Type Y , map-pointed-map α) , m) ,
            ( λ (t , E) →
              eq-type-subtype
                ( λ t' →
                  Π-Prop
                    ( type-Ω X)
                    ( λ p →
                      Id-Prop
                        ( Ω X →∗ Ω Y , S)
                        ( α)
                        ( pointed-map-Ω-map-based-Id X Y (pr2 t') p)))
                ( ( ap
                    ( λ f → (point-Pointed-Type Y , map-pointed-map f))
                    ( E refl)) ∙
                  ( eq-map-Ω-map-based-Id-refl (pr2 t refl) (pr2 t)))))
```

### If `X` is 0-connected and pointed maps of loop spaces form a set, then the fibers of the action on loop spaces at equivariant pointed maps are contractible

```agda
    abstract
      is-contr-fiber-pointed-map-Ω-is-equivariant :
        is-0-connected (type-Pointed-Type X) →
        is-contr (fiber (pointed-map-Ω {A = X} {B = Y}) α)
      is-contr-fiber-pointed-map-Ω-is-equivariant H =
        is-contr-equiv
          ( (a : type-Pointed-Type X) → equivariant-map-based-Id X Y α a)
          ( equiv-fiber-pointed-map-Ω X Y α)
          ( is-contr-Π
            ( apply-dependent-universal-property-is-0-connected
              ( point-Pointed-Type X)
              ( H)
              ( λ a → is-contr-Prop (equivariant-map-based-Id X Y α a))
              ( is-contr-equivariant-map-based-Id-point)))
```

### Every pointed map of loop spaces is identified with the pointed map of its underlying map at the constant loop

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  where

  coherence-point-htpy-pointed-map-Ω-map-based-Id-refl :
    (c : type-Ω Y) (c₀ : c ＝ refl) →
    c₀ ＝ (inv right-unit ∙ ap (c ∙_) (inv (ap inv c₀))) ∙ right-inv c
  coherence-point-htpy-pointed-map-Ω-map-based-Id-refl .refl refl = refl

  htpy-pointed-map-Ω-map-based-Id-refl :
    (α : Ω X →∗ Ω Y) →
    map-pointed-map α ~ map-Ω-map-based-Id X Y (map-pointed-map α) refl
  htpy-pointed-map-Ω-map-based-Id-refl α q =
    ( ap (map-pointed-map α) (inv right-unit)) ∙
    ( ( inv right-unit) ∙
      ( ap
        ( map-pointed-map α (q ∙ refl) ∙_)
        ( inv (ap inv (preserves-point-pointed-map α)))))

  eq-pointed-map-Ω-map-based-Id-refl :
    (α : Ω X →∗ Ω Y) →
    α ＝ pointed-map-Ω-map-based-Id X Y (map-pointed-map α) refl
  eq-pointed-map-Ω-map-based-Id-refl α =
    eq-pointed-htpy
      ( α)
      ( pointed-map-Ω-map-based-Id X Y (map-pointed-map α) refl)
      ( htpy-pointed-map-Ω-map-based-Id-refl α ,
        coherence-point-htpy-pointed-map-Ω-map-based-Id-refl
          ( map-pointed-map α refl)
          ( preserves-point-pointed-map α))
```

### If `X` and `Ω X` are 0-connected and pointed maps of loop spaces form a set, then the action on loop spaces is an equivalence

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (H : is-0-connected (type-Pointed-Type X))
  (K : is-0-connected (type-Ω X))
  (S : is-set (Ω X →∗ Ω Y))
  where

  is-equivariant-pointed-map-Ω-is-0-connected :
    (α : Ω X →∗ Ω Y) → is-equivariant-pointed-map-Ω X Y α
  is-equivariant-pointed-map-Ω-is-0-connected α =
    apply-dependent-universal-property-is-0-connected
      ( refl)
      ( K)
      ( λ p →
        Id-Prop
          ( Ω X →∗ Ω Y , S)
          ( α)
          ( pointed-map-Ω-map-based-Id X Y (map-pointed-map α) p))
      ( eq-pointed-map-Ω-map-based-Id-refl X Y α)

  abstract
    is-equiv-pointed-map-Ω-is-0-connected :
      is-equiv (pointed-map-Ω {A = X} {B = Y})
    is-equiv-pointed-map-Ω-is-0-connected =
      is-equiv-is-contr-map
        ( λ α →
          is-contr-fiber-pointed-map-Ω-is-equivariant X Y S α
            ( is-equivariant-pointed-map-Ω-is-0-connected α)
            ( H))
```

### If `X` is 0-connected and `Y` is a 1-type, then pointed maps `X →∗ Y` are maps of loop spaces that preserve concatenation

```agda
module _
  {l : Level} {A : UU l}
  where

  eq-refl-eq-concat-self : {x : A} (c : x ＝ x) → c ＝ c ∙ c → c ＝ refl
  eq-refl-eq-concat-self c s = inv (is-injective-concat c (right-unit ∙ s))

  right-transpose-eq-concat-inv :
    {x y z : A} (u : x ＝ y) (v : y ＝ z) (w : x ＝ z) →
    w ＝ u ∙ v → u ＝ w ∙ inv v
  right-transpose-eq-concat-inv u refl .(u ∙ refl) refl =
    inv (right-unit ∙ right-unit)

module _
  {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (H : is-0-connected (type-Pointed-Type X))
  (K : is-1-type (type-Pointed-Type Y))
  where

  is-set-pointed-map-Ω-is-1-type : is-set (Ω X →∗ Ω Y)
  is-set-pointed-map-Ω-is-1-type =
    is-set-Σ
      ( is-set-function-type (K _ _))
      ( λ f → is-set-is-prop (K _ _ _ _))

  is-set-mul-hom-Ω-is-1-type : is-set (mul-hom-Ω X Y)
  is-set-mul-hom-Ω-is-1-type =
    is-set-type-subtype
      ( preserves-mul-map-Ω-Prop X Y K)
      ( is-set-function-type (K _ _))

  module _
    (φ : mul-hom-Ω X Y)
    where

    pointed-map-mul-hom-Ω : Ω X →∗ Ω Y
    pointed-map-mul-hom-Ω =
      ( pr1 φ , eq-refl-eq-concat-self (pr1 φ refl) (pr2 φ refl refl))

    is-equivariant-pointed-map-mul-hom-Ω :
      is-equivariant-pointed-map-Ω X Y pointed-map-mul-hom-Ω
    is-equivariant-pointed-map-mul-hom-Ω p =
      eq-type-subtype
        ( λ f → Id-Prop (type-Ω Y , K _ _) (f refl) refl)
        ( eq-htpy
          ( λ q →
            right-transpose-eq-concat-inv
              ( pr1 φ q)
              ( pr1 φ p)
              ( pr1 φ (q ∙ p))
              ( pr2 φ q p)))

    retract-fiber-mul-hom-Ω-pointed-map :
      ( fiber (mul-hom-Ω-pointed-map X Y) φ) retract-of
      ( fiber (pointed-map-Ω {A = X} {B = Y}) pointed-map-mul-hom-Ω)
    pr1 retract-fiber-mul-hom-Ω-pointed-map (f , s) =
      ( f ,
        eq-type-subtype
          ( λ g → Id-Prop (type-Ω Y , K _ _) (g refl) refl)
          ( ap pr1 s))
    pr1 (pr2 retract-fiber-mul-hom-Ω-pointed-map) (f , s) =
      ( f , eq-type-subtype (preserves-mul-map-Ω-Prop X Y K) (ap pr1 s))
    pr2 (pr2 retract-fiber-mul-hom-Ω-pointed-map) (f , s) =
      eq-pair-eq-fiber (eq-is-prop (is-set-mul-hom-Ω-is-1-type _ _))

  abstract
    is-equiv-mul-hom-Ω-pointed-map : is-equiv (mul-hom-Ω-pointed-map X Y)
    is-equiv-mul-hom-Ω-pointed-map =
      is-equiv-is-contr-map
        ( λ φ →
          is-contr-retract-of
            ( fiber
              ( pointed-map-Ω {A = X} {B = Y})
              ( pointed-map-mul-hom-Ω φ))
            ( retract-fiber-mul-hom-Ω-pointed-map φ)
            ( is-contr-fiber-pointed-map-Ω-is-equivariant X Y
              ( is-set-pointed-map-Ω-is-1-type)
              ( pointed-map-mul-hom-Ω φ)
              ( is-equivariant-pointed-map-mul-hom-Ω φ)
              ( H)))
```

### The pointed mapping theorem

```agda
is-0-connected-is-connected-truncation-level-ℕ :
  {l : Level} (n : ℕ) {A : UU l} →
  is-connected (truncation-level-ℕ n) A → is-0-connected A
is-0-connected-is-connected-truncation-level-ℕ zero-ℕ H = H
is-0-connected-is-connected-truncation-level-ℕ (succ-ℕ n) H =
  is-0-connected-is-connected-truncation-level-ℕ n
    ( is-connected-is-connected-succ-𝕋 (truncation-level-ℕ n) H)

is-1-connected-is-connected-truncation-level-succ-ℕ :
  {l : Level} (n : ℕ) {A : UU l} →
  is-connected (truncation-level-ℕ (succ-ℕ n)) A → is-connected one-𝕋 A
is-1-connected-is-connected-truncation-level-succ-ℕ zero-ℕ H = H
is-1-connected-is-connected-truncation-level-succ-ℕ (succ-ℕ n) H =
  is-1-connected-is-connected-truncation-level-succ-ℕ n
    ( is-connected-is-connected-succ-𝕋 (truncation-level-ℕ (succ-ℕ n)) H)

abstract
  is-equiv-mul-hom-iterated-Ω-pointed-map :
    {l1 l2 : Level} (n : ℕ) (X : Pointed-Type l1) (Y : Pointed-Type l2) →
    is-connected (truncation-level-ℕ n) (type-Pointed-Type X) →
    is-trunc (truncation-level-ℕ (succ-ℕ n)) (type-Pointed-Type Y) →
    is-equiv (mul-hom-iterated-Ω-pointed-map n X Y)
  is-equiv-mul-hom-iterated-Ω-pointed-map zero-ℕ X Y H K =
    is-equiv-mul-hom-Ω-pointed-map X Y H K
  is-equiv-mul-hom-iterated-Ω-pointed-map (succ-ℕ n) X Y H K =
    is-equiv-comp
      ( mul-hom-iterated-Ω-pointed-map n (Ω X) (Ω Y))
      ( pointed-map-Ω)
      ( is-equiv-pointed-map-Ω-is-0-connected X Y
        ( is-0-connected-is-connected-truncation-level-ℕ (succ-ℕ n) H)
        ( is-0-connected-is-connected-truncation-level-ℕ n
          ( is-connected-eq-is-connected H))
        ( is-set-pointed-map-is-connected-is-trunc
          ( truncation-level-minus-one-ℕ n)
          ( Ω X)
          ( Ω Y)
          ( is-connected-eq-is-connected H)
          ( K _ _)))
      ( is-equiv-mul-hom-iterated-Ω-pointed-map n (Ω X) (Ω Y)
        ( is-connected-eq-is-connected H)
        ( K _ _))

equiv-mul-hom-iterated-Ω-pointed-map :
  {l1 l2 : Level} (n : ℕ) (X : Pointed-Type l1) (Y : Pointed-Type l2) →
  is-connected (truncation-level-ℕ n) (type-Pointed-Type X) →
  is-trunc (truncation-level-ℕ (succ-ℕ n)) (type-Pointed-Type Y) →
  (X →∗ Y) ≃ mul-hom-iterated-Ω n X Y
equiv-mul-hom-iterated-Ω-pointed-map n X Y H K =
  ( mul-hom-iterated-Ω-pointed-map n X Y ,
    is-equiv-mul-hom-iterated-Ω-pointed-map n X Y H K)
```

### Pointed maps from an `n`-connected type into an `(n+1)`-truncated type are determined by their action on `(n+1)`-fold loops

```agda
module _
  {l1 l2 : Level} (n : ℕ) (X : Pointed-Type l1) (Y : Pointed-Type l2)
  (H : is-connected (truncation-level-ℕ n) (type-Pointed-Type X))
  (K : is-trunc (truncation-level-ℕ (succ-ℕ n)) (type-Pointed-Type Y))
  where

  abstract
    eq-pointed-map-htpy-map-Ω-pointed-map-iterated-loop-space' :
      (f g : X →∗ Y) →
      map-Ω (pointed-map-iterated-loop-space' n f) ~
      map-Ω (pointed-map-iterated-loop-space' n g) →
      f ＝ g
    eq-pointed-map-htpy-map-Ω-pointed-map-iterated-loop-space' f g h =
      is-injective-equiv
        ( equiv-mul-hom-iterated-Ω-pointed-map n X Y H K)
        ( eq-type-subtype
          ( preserves-mul-map-Ω-Prop
            ( iterated-loop-space' n X)
            ( iterated-loop-space' n Y)
            ( is-1-type-iterated-loop-space' n Y K))
          ( eq-htpy h))
```

### A pointed map between `n`-connected types is an equivalence if its action on `(n+1)`-fold loops is an equivalence

```agda
abstract
  is-equiv-is-equiv-map-Ω-is-0-connected :
    {l1 l2 : Level} (X : Pointed-Type l1) (Y : Pointed-Type l2)
    (f : X →∗ Y) →
    is-0-connected (type-Pointed-Type X) →
    is-0-connected (type-Pointed-Type Y) →
    is-equiv (map-Ω f) → is-equiv (map-pointed-map f)
  is-equiv-is-equiv-map-Ω-is-0-connected (X , x) (Y , .(f x)) (f , refl) H K L =
    is-equiv-is-equiv-ap-is-0-connected f H K x L

  is-equiv-is-equiv-map-Ω-pointed-map-iterated-loop-space' :
    {l1 l2 : Level} (n : ℕ) (X : Pointed-Type l1) (Y : Pointed-Type l2)
    (f : X →∗ Y) →
    is-connected (truncation-level-ℕ n) (type-Pointed-Type X) →
    is-connected (truncation-level-ℕ n) (type-Pointed-Type Y) →
    is-equiv (map-Ω (pointed-map-iterated-loop-space' n f)) →
    is-equiv (map-pointed-map f)
  is-equiv-is-equiv-map-Ω-pointed-map-iterated-loop-space' zero-ℕ =
    is-equiv-is-equiv-map-Ω-is-0-connected
  is-equiv-is-equiv-map-Ω-pointed-map-iterated-loop-space'
    ( succ-ℕ n) X Y f H K L =
    is-equiv-is-equiv-map-Ω-is-0-connected X Y f
      ( is-0-connected-is-connected-truncation-level-ℕ (succ-ℕ n) H)
      ( is-0-connected-is-connected-truncation-level-ℕ (succ-ℕ n) K)
      ( is-equiv-is-equiv-map-Ω-pointed-map-iterated-loop-space' n
        ( Ω X)
        ( Ω Y)
        ( pointed-map-Ω f)
        ( is-connected-eq-is-connected H)
        ( is-connected-eq-is-connected K)
        ( L))
```

## References

{{#bibliography}}
