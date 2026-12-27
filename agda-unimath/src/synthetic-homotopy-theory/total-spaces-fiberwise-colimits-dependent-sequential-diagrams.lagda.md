# Total spaces of fiberwise colimits of dependent sequential diagrams

```agda
module synthetic-homotopy-theory.total-spaces-fiberwise-colimits-dependent-sequential-diagrams where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.dependent-universal-property-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.contractible-maps
open import foundation.dependent-pair-types
open import foundation.equality-dependent-function-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.homotopy-induction
open import foundation.identity-types
open import foundation.torsorial-type-families
open import foundation.transport-along-identifications
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.dependent-sequential-diagrams
open import synthetic-homotopy-theory.descent-data-sequential-colimits
open import synthetic-homotopy-theory.descent-sequential-colimits
open import synthetic-homotopy-theory.families-descent-data-sequential-colimits
open import synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.sequential-colimits
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.shifts-sequential-diagrams
open import synthetic-homotopy-theory.total-sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a
[dependent sequential diagram](synthetic-homotopy-theory.dependent-sequential-diagrams.md)
`B` over a [sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)
`A` with [sequential colimit](synthetic-homotopy-theory.sequential-colimits.md)
`A∞`, and let `B∞ : A∞ → 𝒰` be the type family determined by the
[fiberwise colimit](synthetic-homotopy-theory.fiberwise-colimits-dependent-sequential-diagrams.md)
of `B`. Thus `B∞ (iₙ y)` is the sequential colimit of the fiber sequential
diagram

```text
  Bₙ y ----> Bₙ₊₁ (aₙ y) ----> Bₙ₊₂ (aₙ₊₁ (aₙ y)) ----> ⋯
```

of `B` at `y`. In this file we prove the main step of the theorem that
sequential colimits commute with dependent pair types {{#cite SvDR20}}: the type
`Σ A∞ B∞` is the sequential colimit of the
[total sequential diagram](synthetic-homotopy-theory.total-sequential-diagrams.md)

```text
  Σ A₀ B₀ ----> Σ A₁ B₁ ----> Σ A₂ B₂ ----> ⋯ .
```

By the
[flattening lemma](synthetic-homotopy-theory.flattening-lemma-sequential-colimits.md),
the type `Σ A∞ B∞` is the sequential colimit of the total sequential diagram
of the fiberwise colimit, whose `n`-th type is `Σ (y : Aₙ), B∞ (iₙ y)`. It
therefore suffices to show that restricting cocones along the inclusions

```text
  Σ (y : Aₙ), Bₙ y → Σ (y : Aₙ), B∞ (iₙ y)
```

is an equivalence. By the universal property of the fiber colimits, a cocone
under the total sequential diagram of the fiberwise colimit is a family of
cocones under the fiber sequential diagrams, equipped with homotopies of
cocones from the shift of the cocone at `y` to the cocone at `aₙ y`. By the
[dependent universal property of the natural numbers](elementary-number-theory.dependent-universal-property-natural-numbers.md),
such data is determined by its `0`-th legs and coherences, which form a cocone
under the total sequential diagram of `B`. The theorem itself is stated for
[coherent families of cocones](synthetic-homotopy-theory.coherent-families-of-cocones-under-fiber-sequential-diagrams.md).

## Lemmas

### Homotopies of maps out of sequential colimits over a map of cocones

Consider a sequential diagram `A` with cocones `c` on `V` and `c'` on `V'`, a
map `e : V → V'` and a homotopy of cocones `K` from `e ∘ c` to `c'`. Then for
any two maps `g₁ : V → X` and `g₂ : V' → X`, every homotopy `g₁ ~ g₂ ∘ e`
induces a homotopy of cocones from `g₁ ∘ c` to `g₂ ∘ c'`. If `c` is a
sequential colimit, then this operation is an equivalence.

```agda
module _
  {l1 l2 l3 : Level} {V : UU l1} {V' : UU l2} {X : UU l3}
  (e : V → V') (g₁ : V → X) (g₂ : V' → X) (G : g₁ ~ g₂ ∘ e)
  where

  coherence-htpy-cocone-htpy-comp-map-cocone-sequential-diagram :
    {u u₁ : V} (κ : u ＝ u₁) {w w₁ : V'}
    (θ : e u ＝ w) (θ₁ : e u₁ ＝ w₁) (κ' : w ＝ w₁) →
    ap e κ ∙ θ₁ ＝ θ ∙ κ' →
    ap g₁ κ ∙ (G u₁ ∙ ap g₂ θ₁) ＝ (G u ∙ ap g₂ θ) ∙ ap g₂ κ'
  coherence-htpy-cocone-htpy-comp-map-cocone-sequential-diagram
    {u} refl refl θ₁ refl α =
    ap (λ t → G u ∙ ap g₂ t) α ∙ inv right-unit

module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  {V : UU l2} {V' : UU l3} {X : UU l4}
  (c : cocone-sequential-diagram A V) (c' : cocone-sequential-diagram A V')
  (e : V → V')
  (K : htpy-cocone-sequential-diagram (cocone-map-sequential-diagram c e) c')
  (g₁ : V → X) (g₂ : V' → X)
  where

  htpy-cocone-htpy-comp-map-cocone-sequential-diagram :
    g₁ ~ g₂ ∘ e →
    htpy-cocone-sequential-diagram
      ( cocone-map-sequential-diagram c g₁)
      ( cocone-map-sequential-diagram c' g₂)
  pr1 (htpy-cocone-htpy-comp-map-cocone-sequential-diagram G) k z =
    ( G (map-cocone-sequential-diagram c k z)) ∙
    ( ap g₂ (htpy-htpy-cocone-sequential-diagram K k z))
  pr2 (htpy-cocone-htpy-comp-map-cocone-sequential-diagram G) k z =
    coherence-htpy-cocone-htpy-comp-map-cocone-sequential-diagram e g₁ g₂ G
      ( coherence-cocone-sequential-diagram c k z)
      ( htpy-htpy-cocone-sequential-diagram K k z)
      ( htpy-htpy-cocone-sequential-diagram K
        ( succ-ℕ k)
        ( map-sequential-diagram A k z))
      ( coherence-cocone-sequential-diagram c' k z)
      ( coherence-htpy-htpy-cocone-sequential-diagram K k z)

module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  {V : UU l2} {V' : UU l3} {X : UU l4}
  (c : cocone-sequential-diagram A V) (c' : cocone-sequential-diagram A V')
  (up-c : universal-property-sequential-colimit c)
  (e : V → V')
  (K : htpy-cocone-sequential-diagram (cocone-map-sequential-diagram c e) c')
  (g₂ : V' → X)
  where

  abstract
    is-torsorial-htpy-cocone-map-cocone-sequential-diagram :
      is-torsorial
        ( λ (g₁ : V → X) →
          htpy-cocone-sequential-diagram
            ( cocone-map-sequential-diagram c g₁)
            ( cocone-map-sequential-diagram c' g₂))
    is-torsorial-htpy-cocone-map-cocone-sequential-diagram =
      is-contr-equiv'
        ( fiber
          ( cocone-map-sequential-diagram c)
          ( cocone-map-sequential-diagram c' g₂))
        ( equiv-tot
          ( λ g₁ →
            extensionality-cocone-sequential-diagram A
              ( cocone-map-sequential-diagram c g₁)
              ( cocone-map-sequential-diagram c' g₂)))
        ( is-contr-map-is-equiv
          ( up-c X)
          ( cocone-map-sequential-diagram c' g₂))

    is-equiv-htpy-cocone-htpy-comp-map-cocone-sequential-diagram :
      (g₁ : V → X) →
      is-equiv
        ( htpy-cocone-htpy-comp-map-cocone-sequential-diagram c c' e K g₁ g₂)
    is-equiv-htpy-cocone-htpy-comp-map-cocone-sequential-diagram =
      is-fiberwise-equiv-is-equiv-tot
        ( is-equiv-is-contr
          ( tot
            ( λ g₁ →
              htpy-cocone-htpy-comp-map-cocone-sequential-diagram
                c c' e K g₁ g₂))
          ( is-torsorial-htpy' (g₂ ∘ e))
          ( is-torsorial-htpy-cocone-map-cocone-sequential-diagram))
```

### Identifications that become equal to a given identification after concatenating with `refl`

```agda
abstract
  is-torsorial-right-unit-Id :
    {l : Level} {A : UU l} {x y : A} (p : x ＝ y) →
    is-torsorial (λ (p' : x ＝ y) → p' ∙ refl ＝ p)
  is-torsorial-right-unit-Id {x = x} {y} p =
    is-contr-equiv'
      ( Σ (x ＝ y) (λ p' → p' ＝ p))
      ( equiv-tot (λ p' → equiv-concat right-unit p))
      ( is-torsorial-Id' p)
```

## Definitions

### Coherent cocones under the fiber sequential diagrams of a dependent sequential diagram

Consider a dependent sequential diagram `B` over `A`, with fiber sequential
diagrams `C - n y`, and a type `X`. A **coherent cocone** under the fiber
sequential diagrams of `B` with vertex `X` consists of

- maps `t k n y : C k n y → X`,
- homotopies `E k n y : t (k + 1) n y ~ t k (n + 1) (aₙ y)`,
- homotopies `H k n y : t k n y ~ t (k + 1) n y ∘ c k n y`, and
- identifications

  ```text
    H (k + 1) n y z ∙ E (k + 1) n y (c z) ＝ E k n y z ∙ H k (n + 1) (aₙ y) z.
  ```

In other words, it is a family of cocones `(t - n y , H - n y)` under the fiber
sequential diagrams, equipped with homotopies of cocones from the shift of the
cocone at `y` to the cocone at `aₙ y`.

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2) (X : UU l3)
  (let a = map-sequential-diagram A)
  (let C = family-fiber-sequential-diagram-dependent-sequential-diagram B)
  (let c = map-fiber-sequential-diagram-dependent-sequential-diagram B)
  where

  legs-coherent-cocone-fiber-sequential-diagram : ℕ → UU (l1 ⊔ l2 ⊔ l3)
  legs-coherent-cocone-fiber-sequential-diagram k =
    (n : ℕ) (y : family-sequential-diagram A n) → C k n y → X

  shift-legs-coherent-cocone-fiber-sequential-diagram :
    (k : ℕ) →
    legs-coherent-cocone-fiber-sequential-diagram k →
    legs-coherent-cocone-fiber-sequential-diagram (succ-ℕ k)
  shift-legs-coherent-cocone-fiber-sequential-diagram k t n y =
    t (succ-ℕ n) (a n y)

  htpy-legs-coherent-cocone-fiber-sequential-diagram :
    (k : ℕ) (t' t : legs-coherent-cocone-fiber-sequential-diagram (succ-ℕ k)) →
    UU (l1 ⊔ l2 ⊔ l3)
  htpy-legs-coherent-cocone-fiber-sequential-diagram k t' t =
    (n : ℕ) (y : family-sequential-diagram A n) → t' n y ~ t n y

  shifted-legs-coherent-cocone-fiber-sequential-diagram : UU (l1 ⊔ l2 ⊔ l3)
  shifted-legs-coherent-cocone-fiber-sequential-diagram =
    relational-structure-preserving-section-ℕ
      ( legs-coherent-cocone-fiber-sequential-diagram)
      ( shift-legs-coherent-cocone-fiber-sequential-diagram)
      ( htpy-legs-coherent-cocone-fiber-sequential-diagram)

  module _
    (tE : shifted-legs-coherent-cocone-fiber-sequential-diagram)
    (let t = pr1 tE)
    (let E = pr2 tE)
    where

    coherence-coherent-cocone-fiber-sequential-diagram :
      ℕ → UU (l1 ⊔ l2 ⊔ l3)
    coherence-coherent-cocone-fiber-sequential-diagram k =
      (n : ℕ) (y : family-sequential-diagram A n) (z : C k n y) →
      t k n y z ＝ t (succ-ℕ k) n y (c k n y z)

    coherence-shift-coherent-cocone-fiber-sequential-diagram :
      ((k : ℕ) → coherence-coherent-cocone-fiber-sequential-diagram k) →
      ℕ → UU (l1 ⊔ l2 ⊔ l3)
    coherence-shift-coherent-cocone-fiber-sequential-diagram H k =
      (n : ℕ) (y : family-sequential-diagram A n) (z : C (succ-ℕ k) n y) →
      H (succ-ℕ k) n y z ∙ E (succ-ℕ k) n y (c (succ-ℕ k) n y z) ＝
      E k n y z ∙ H k (succ-ℕ n) (a n y) z

    structure-coherent-cocone-fiber-sequential-diagram : UU (l1 ⊔ l2 ⊔ l3)
    structure-coherent-cocone-fiber-sequential-diagram =
      Σ ( (k : ℕ) → coherence-coherent-cocone-fiber-sequential-diagram k)
        ( λ H →
          (k : ℕ) →
          coherence-shift-coherent-cocone-fiber-sequential-diagram H k)

  coherent-cocone-fiber-sequential-diagram : UU (l1 ⊔ l2 ⊔ l3)
  coherent-cocone-fiber-sequential-diagram =
    Σ ( shifted-legs-coherent-cocone-fiber-sequential-diagram)
      ( structure-coherent-cocone-fiber-sequential-diagram)
```

### The cocone under the total sequential diagram of a coherent cocone

```agda
  cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram :
    coherent-cocone-fiber-sequential-diagram →
    cocone-sequential-diagram (total-sequential-diagram B) X
  pr1
    ( cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram
      ( (t , E) , H , Γ))
    n (y , z) =
    t 0 n y z
  pr2
    ( cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram
      ( (t , E) , H , Γ))
    n (y , z) =
    H 0 n y z ∙ E 0 n y (map-dependent-sequential-diagram B n y z)
```

### The coherent cocone of a cocone under the total sequential diagram

```agda
  shifted-legs-legs-coherent-cocone-fiber-sequential-diagram :
    legs-coherent-cocone-fiber-sequential-diagram 0 →
    shifted-legs-coherent-cocone-fiber-sequential-diagram
  shifted-legs-legs-coherent-cocone-fiber-sequential-diagram =
    relational-structure-preserving-section-point-ℕ
      ( legs-coherent-cocone-fiber-sequential-diagram)
      ( shift-legs-coherent-cocone-fiber-sequential-diagram)
      ( htpy-legs-coherent-cocone-fiber-sequential-diagram)
      ( λ k t n y → refl-htpy)

  module _
    (t₀ : legs-coherent-cocone-fiber-sequential-diagram 0)
    (let tE = shifted-legs-legs-coherent-cocone-fiber-sequential-diagram t₀)
    where

    shift-coherence-coherent-cocone-fiber-sequential-diagram :
      (k : ℕ) →
      coherence-coherent-cocone-fiber-sequential-diagram tE k →
      coherence-coherent-cocone-fiber-sequential-diagram tE (succ-ℕ k)
    shift-coherence-coherent-cocone-fiber-sequential-diagram k H n y =
      H (succ-ℕ n) (a n y)

    htpy-coherence-coherent-cocone-fiber-sequential-diagram :
      (k : ℕ)
      (H' H :
        coherence-coherent-cocone-fiber-sequential-diagram tE (succ-ℕ k)) →
      UU (l1 ⊔ l2 ⊔ l3)
    htpy-coherence-coherent-cocone-fiber-sequential-diagram k H' H =
      (n : ℕ) (y : family-sequential-diagram A n) (z : C (succ-ℕ k) n y) →
      H' n y z ∙ refl ＝ H n y z

    structure-coherence-coherent-cocone-fiber-sequential-diagram :
      coherence-coherent-cocone-fiber-sequential-diagram tE 0 →
      structure-coherent-cocone-fiber-sequential-diagram tE
    structure-coherence-coherent-cocone-fiber-sequential-diagram =
      relational-structure-preserving-section-point-ℕ
        ( coherence-coherent-cocone-fiber-sequential-diagram tE)
        ( shift-coherence-coherent-cocone-fiber-sequential-diagram)
        ( htpy-coherence-coherent-cocone-fiber-sequential-diagram)
        ( λ k H n y z → right-unit)

    abstract
      is-equiv-structure-coherence-coherent-cocone-fiber-sequential-diagram :
        is-equiv structure-coherence-coherent-cocone-fiber-sequential-diagram
      is-equiv-structure-coherence-coherent-cocone-fiber-sequential-diagram =
        is-equiv-relational-structure-preserving-section-point-ℕ
          ( coherence-coherent-cocone-fiber-sequential-diagram tE)
          ( shift-coherence-coherent-cocone-fiber-sequential-diagram)
          ( htpy-coherence-coherent-cocone-fiber-sequential-diagram)
          ( λ k H n y z → right-unit)
          ( λ k H →
            is-torsorial-Eq-Π
              ( λ n →
                is-torsorial-Eq-Π
                  ( λ y →
                    is-torsorial-Eq-Π
                      ( λ z → is-torsorial-right-unit-Id (H n y z)))))

  abstract
    is-equiv-shifted-legs-legs-coherent-cocone-fiber-sequential-diagram :
      is-equiv shifted-legs-legs-coherent-cocone-fiber-sequential-diagram
    is-equiv-shifted-legs-legs-coherent-cocone-fiber-sequential-diagram =
      is-equiv-relational-structure-preserving-section-point-ℕ
        ( legs-coherent-cocone-fiber-sequential-diagram)
        ( shift-legs-coherent-cocone-fiber-sequential-diagram)
        ( htpy-legs-coherent-cocone-fiber-sequential-diagram)
        ( λ k t n y → refl-htpy)
        ( λ k t →
          is-torsorial-Eq-Π
            ( λ n → is-torsorial-Eq-Π (λ y → is-torsorial-htpy' (t n y))))

  curry-cocone-total-sequential-diagram :
    cocone-sequential-diagram (total-sequential-diagram B) X →
    Σ ( legs-coherent-cocone-fiber-sequential-diagram 0)
      ( λ t₀ →
        coherence-coherent-cocone-fiber-sequential-diagram
          ( shifted-legs-legs-coherent-cocone-fiber-sequential-diagram t₀)
          ( 0))
  curry-cocone-total-sequential-diagram (j , J) =
    ( (λ n y z → j n (y , z)) , (λ n y z → J n (y , z)))

  is-equiv-curry-cocone-total-sequential-diagram :
    is-equiv curry-cocone-total-sequential-diagram
  is-equiv-curry-cocone-total-sequential-diagram =
    is-equiv-is-invertible
      ( λ (t , H) → ((λ n → ind-Σ (t n)) , (λ n → ind-Σ (H n))))
      ( refl-htpy)
      ( refl-htpy)

  coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram :
    cocone-sequential-diagram (total-sequential-diagram B) X →
    coherent-cocone-fiber-sequential-diagram
  coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram =
    ( map-Σ
      ( structure-coherent-cocone-fiber-sequential-diagram)
      ( shifted-legs-legs-coherent-cocone-fiber-sequential-diagram)
      ( structure-coherence-coherent-cocone-fiber-sequential-diagram)) ∘
    ( curry-cocone-total-sequential-diagram)

  abstract
    is-equiv-coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram :
      is-equiv
        coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram
    is-equiv-coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram =
      is-equiv-comp _ _
        ( is-equiv-curry-cocone-total-sequential-diagram)
        ( is-equiv-map-Σ
          ( structure-coherent-cocone-fiber-sequential-diagram)
          ( is-equiv-shifted-legs-legs-coherent-cocone-fiber-sequential-diagram)
          ( is-equiv-structure-coherence-coherent-cocone-fiber-sequential-diagram))

  is-section-coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram :
    cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram ∘
    coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram ~
    id
  is-section-coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram
    j =
    eq-htpy-cocone-sequential-diagram
      ( total-sequential-diagram B)
      ( cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram
        ( coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram
          ( j)))
      ( j)
      ( (λ n → refl-htpy) , (λ n x → right-unit ∙ right-unit))

  abstract
    is-equiv-cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram :
      is-equiv
        cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram
    is-equiv-cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram =
      is-equiv-is-retraction
        ( is-equiv-coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram)
        ( is-section-coherent-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram)
```

### The inclusion of the total sequential diagram into the total sequential diagram of the fiberwise colimit

```agda
module _
  {l1 l2 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  where

  dependent-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram :
    dependent-sequential-diagram A l2
  dependent-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram =
    dependent-sequential-diagram-descent-data
      ( descent-data-fiberwise-colimit-dependent-sequential-diagram B)

  total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram :
    sequential-diagram (l1 ⊔ l2)
  total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram =
    total-sequential-diagram
      ( dependent-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram)

  map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) →
    family-sequential-diagram (total-sequential-diagram B) n →
    family-sequential-diagram
      ( total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram)
      ( n)
  map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
    n (y , z) =
    ( y ,
      map-cocone-sequential-diagram
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( 0)
        ( z))

  naturality-fiber-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram :
    (n : ℕ) (y : family-sequential-diagram A n)
    (z : family-dependent-sequential-diagram B n y) →
    map-fiberwise-colimit-dependent-sequential-diagram B n y
      ( map-cocone-sequential-diagram
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( 0)
        ( z)) ＝
    map-cocone-sequential-diagram
      ( cocone-fiberwise-colimit-dependent-sequential-diagram B
        ( succ-ℕ n)
        ( map-sequential-diagram A n y))
      ( 0)
      ( map-dependent-sequential-diagram B n y z)
  naturality-fiber-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
    n y z =
    ( ap
      ( map-fiberwise-colimit-dependent-sequential-diagram B n y)
      ( coherence-cocone-sequential-diagram
        ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
        ( 0)
        ( z))) ∙
    ( htpy-htpy-cocone-sequential-diagram
      ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram B n y)
      ( 0)
      ( map-dependent-sequential-diagram B n y z))

  naturality-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram :
    naturality-hom-sequential-diagram
      ( total-sequential-diagram B)
      ( total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram)
      ( map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram)
  naturality-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
    n (y , z) =
    ap
      ( pair (map-sequential-diagram A n y))
      ( naturality-fiber-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( n)
        ( y)
        ( z))
```

### Restricting cocones under the total sequential diagram of the fiberwise colimit

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2) {X : UU l3}
  where

  cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit :
    cocone-sequential-diagram
      ( total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( B))
      ( X) →
    cocone-sequential-diagram (total-sequential-diagram B) X
  pr1
    ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
      ( g , G))
    n =
    ( g n) ∘
    ( map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
      ( B)
      ( n))
  pr2
    ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
      ( g , G))
    n x =
    ( G n
      ( map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( B)
        ( n)
        ( x))) ∙
    ( ap
      ( g (succ-ℕ n))
      ( naturality-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( B)
        ( n)
        ( x)))
```

## Properties

### Cocones under the total sequential diagram of the fiberwise colimit are coherent cocones

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2) (X : UU l3)
  (let a = map-sequential-diagram A)
  where

  family-cocone-fiber-sequential-diagram : UU (l1 ⊔ l2 ⊔ l3)
  family-cocone-fiber-sequential-diagram =
    Σ ( (n : ℕ) (y : family-sequential-diagram A n) →
        cocone-sequential-diagram
          ( fiber-sequential-diagram-dependent-sequential-diagram B n y)
          ( X))
      ( λ d →
        (n : ℕ) (y : family-sequential-diagram A n) →
        htpy-cocone-sequential-diagram
          ( shift-once-cocone-sequential-diagram (d n y))
          ( d (succ-ℕ n) (a n y)))

  coherent-cocone-family-cocone-fiber-sequential-diagram :
    family-cocone-fiber-sequential-diagram →
    coherent-cocone-fiber-sequential-diagram B X
  coherent-cocone-family-cocone-fiber-sequential-diagram (d , K) =
    ( ( (λ k n y → pr1 (d n y) k) , (λ k n y → pr1 (K n y) k)) ,
      ( (λ k n y → pr2 (d n y) k) , (λ k n y → pr2 (K n y) k)))

  is-equiv-coherent-cocone-family-cocone-fiber-sequential-diagram :
    is-equiv coherent-cocone-family-cocone-fiber-sequential-diagram
  is-equiv-coherent-cocone-family-cocone-fiber-sequential-diagram =
    is-equiv-is-invertible
      ( λ ((t , E) , (H , Γ)) →
        ( ( λ n y → ((λ k → t k n y) , (λ k → H k n y))) ,
          ( λ n y → ((λ k → E k n y) , (λ k → Γ k n y)))))
      ( refl-htpy)
      ( refl-htpy)

  family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit :
    cocone-sequential-diagram
      ( total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( B))
      ( X) →
    family-cocone-fiber-sequential-diagram
  family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit =
    map-Σ _
      ( λ g n y →
        cocone-map-sequential-diagram
          ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( ev-pair (g n) y))
      ( λ g G n y →
        htpy-cocone-htpy-comp-map-cocone-sequential-diagram
          ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( cocone-fiberwise-colimit-dependent-sequential-diagram B
            ( succ-ℕ n)
            ( a n y))
          ( map-fiberwise-colimit-dependent-sequential-diagram B n y)
          ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram B n
            ( y))
          ( ev-pair (g n) y)
          ( ev-pair (g (succ-ℕ n)) (a n y))
          ( ev-pair (G n) y))

  abstract
    is-equiv-family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit :
      is-equiv
        family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
    is-equiv-family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit =
      is-equiv-map-Σ _
        ( is-equiv-map-Π-is-fiberwise-equiv
          ( λ n →
            is-equiv-comp _ _
              ( is-equiv-ev-pair)
              ( is-equiv-map-Π-is-fiberwise-equiv
                ( λ y → up-standard-sequential-colimit X))))
        ( λ g →
          is-equiv-map-Π-is-fiberwise-equiv
            ( λ n →
              is-equiv-comp _ _
                ( is-equiv-ev-pair)
                ( is-equiv-map-Π-is-fiberwise-equiv
                  ( λ y →
                    is-equiv-htpy-cocone-htpy-comp-map-cocone-sequential-diagram
                      ( shift-cocone-fiberwise-colimit-dependent-sequential-diagram
                        ( B)
                        ( n)
                        ( y))
                      ( cocone-fiberwise-colimit-dependent-sequential-diagram B
                        ( succ-ℕ n)
                        ( a n y))
                      ( up-shift-cocone-fiberwise-colimit-dependent-sequential-diagram
                        ( B)
                        ( n)
                        ( y))
                      ( map-fiberwise-colimit-dependent-sequential-diagram B n
                        ( y))
                      ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram
                        ( B)
                        ( n)
                        ( y))
                      ( ev-pair (g (succ-ℕ n)) (a n y))
                      ( ev-pair (g n) y)))))
```

### Restricting cocones under the total sequential diagram of the fiberwise colimit is an equivalence

```agda
module _
  {l1 l2 l3 : Level} {V : UU l1} {V' : UU l2} {X : UU l3}
  (e : V → V') (g₁ : V → X) (g₂ : V' → X) (G : g₁ ~ g₂ ∘ e)
  where

  coherence-triangle-cocone-total-sequential-diagram-fiberwise-colimit :
    {u u₁ : V} (κ : u ＝ u₁) {w : V'} (θ : e u₁ ＝ w) →
    G u ∙ ap g₂ (ap e κ ∙ θ) ＝ ap g₁ κ ∙ (G u₁ ∙ ap g₂ θ)
  coherence-triangle-cocone-total-sequential-diagram-fiberwise-colimit
    refl θ =
    refl

module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2) (X : UU l3)
  (let a = map-sequential-diagram A)
  where

  htpy-triangle-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit :
    cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
      ( B) ~
    cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram
      ( B)
      ( X) ∘
    coherent-cocone-family-cocone-fiber-sequential-diagram B X ∘
    family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
      ( B)
      ( X)
  htpy-triangle-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
    ( g , G) =
    eq-htpy-cocone-sequential-diagram
      ( total-sequential-diagram B)
      ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
        ( B)
        ( g , G))
      ( cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram
        ( B)
        ( X)
        ( coherent-cocone-family-cocone-fiber-sequential-diagram B X
          ( family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
            ( B)
            ( X)
            ( g , G))))
      ( ( λ n → refl-htpy) ,
        ( λ n (y , z) →
          ( right-unit) ∙
          ( ap
            ( G n
              ( map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
                ( B)
                ( n)
                ( y , z)) ∙_)
            ( inv
              ( ap-comp
                ( g (succ-ℕ n))
                ( pair (a n y))
                ( naturality-fiber-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
                  ( B)
                  ( n)
                  ( y)
                  ( z))))) ∙
          ( coherence-triangle-cocone-total-sequential-diagram-fiberwise-colimit
            ( map-fiberwise-colimit-dependent-sequential-diagram B n y)
            ( ev-pair (g n) y)
            ( ev-pair (g (succ-ℕ n)) (a n y))
            ( ev-pair (G n) y)
            ( coherence-cocone-sequential-diagram
              ( cocone-fiberwise-colimit-dependent-sequential-diagram B n y)
              ( 0)
              ( z))
            ( htpy-htpy-cocone-sequential-diagram
              ( htpy-cocone-map-fiberwise-colimit-dependent-sequential-diagram
                ( B)
                ( n)
                ( y))
              ( 0)
              ( map-dependent-sequential-diagram B n y z)))))

  abstract
    is-equiv-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit :
      is-equiv
        ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
          ( B)
          { X})
    is-equiv-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit =
      is-equiv-htpy _
        ( htpy-triangle-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit)
        ( is-equiv-comp _ _
          ( is-equiv-family-cocone-fiber-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
            ( B)
            ( X))
          ( is-equiv-comp _ _
            ( is-equiv-coherent-cocone-family-cocone-fiber-sequential-diagram
              ( B)
              ( X))
            ( is-equiv-cocone-total-sequential-diagram-coherent-cocone-fiber-sequential-diagram
              ( B)
              ( X))))
```

### Restricting a colimiting cocone under the total sequential diagram of the fiberwise colimit gives a colimiting cocone under the total sequential diagram

```agda
module _
  {l1 l2 l3 l4 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2) {Z : UU l3}
  (c :
    cocone-sequential-diagram
      ( total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( B))
      ( Z))
  where

  htpy-cocone-map-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit :
    {W : UU l4} →
    cocone-map-sequential-diagram
      ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
        ( B)
        ( c)) ~
    cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
      ( B) ∘
    cocone-map-sequential-diagram c {Y = W}
  htpy-cocone-map-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
    f =
    eq-htpy-cocone-sequential-diagram
      ( total-sequential-diagram B)
      ( cocone-map-sequential-diagram
        ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
          ( B)
          ( c))
        ( f))
      ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
        ( B)
        ( cocone-map-sequential-diagram c f))
      ( ( λ n → refl-htpy) ,
        ( λ n x →
          ( right-unit) ∙
          ( ap-concat f
            ( coherence-cocone-sequential-diagram c n
              ( map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
                ( B)
                ( n)
                ( x)))
            ( ap
              ( map-cocone-sequential-diagram c (succ-ℕ n))
              ( naturality-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
                ( B)
                ( n)
                ( x)))) ∙
          ( ap
            ( ap f
              ( coherence-cocone-sequential-diagram c n
                ( map-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
                  ( B)
                  ( n)
                  ( x))) ∙_)
            ( inv
              ( ap-comp f
                ( map-cocone-sequential-diagram c (succ-ℕ n))
                ( naturality-hom-total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
                  ( B)
                  ( n)
                  ( x)))))))

module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2) {Z : UU l3}
  (c :
    cocone-sequential-diagram
      ( total-sequential-diagram-fiberwise-colimit-dependent-sequential-diagram
        ( B))
      ( Z))
  where

  abstract
    up-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit :
      universal-property-sequential-colimit c →
      universal-property-sequential-colimit
        ( cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
          ( B)
          ( c))
    up-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
      up-c W =
      is-equiv-htpy _
        ( htpy-cocone-map-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
          ( B)
          ( c))
        ( is-equiv-comp _ _
          ( up-c W)
          ( is-equiv-cocone-total-sequential-diagram-cocone-total-sequential-diagram-fiberwise-colimit
            ( B)
            ( W)))
```

### The type family over a sequential colimit determined by the fiberwise colimit

```agda
module _
  {l1 l2 l3 : Level} {A : sequential-diagram l1}
  (B : dependent-sequential-diagram A l2)
  {X : UU l3} {c : cocone-sequential-diagram A X}
  (up-c : universal-property-sequential-colimit c)
  where

  family-with-descent-data-fiberwise-colimit-dependent-sequential-diagram :
    family-with-descent-data-sequential-colimit c l2
  pr1 family-with-descent-data-fiberwise-colimit-dependent-sequential-diagram =
    family-cocone-descent-data-sequential-colimit up-c
      ( descent-data-fiberwise-colimit-dependent-sequential-diagram B)
  pr1
    ( pr2
      family-with-descent-data-fiberwise-colimit-dependent-sequential-diagram) =
    descent-data-fiberwise-colimit-dependent-sequential-diagram B
  pr2
    ( pr2
      family-with-descent-data-fiberwise-colimit-dependent-sequential-diagram) =
    tr
      ( equiv-descent-data-sequential-colimit
        ( descent-data-fiberwise-colimit-dependent-sequential-diagram B))
      ( inv
        ( is-section-map-inv-equiv
          ( equiv-descent-data-family-cocone-sequential-diagram up-c)
          ( descent-data-fiberwise-colimit-dependent-sequential-diagram B)))
      ( id-equiv-descent-data-sequential-colimit
        ( descent-data-fiberwise-colimit-dependent-sequential-diagram B))

  family-cocone-fiberwise-colimit-dependent-sequential-diagram : X → UU l2
  family-cocone-fiberwise-colimit-dependent-sequential-diagram =
    family-cocone-family-with-descent-data-sequential-colimit
      ( family-with-descent-data-fiberwise-colimit-dependent-sequential-diagram)
```

## References

{{#bibliography}}
