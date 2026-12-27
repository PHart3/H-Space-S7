# Loop spaces of dependent pair types with sections

```agda
module synthetic-homotopy-theory.loop-spaces-dependent-pair-types-with-sections where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.functoriality-dependent-pair-types
open import foundation.identity-types
open import foundation.sections
open import foundation.structure-identity-principle
open import foundation.torsorial-type-families
open import foundation.universe-levels
```

</details>

## Idea

Consider a type family `P` over `B` with a section `σ : (b : B) → P b`, and a
point `b₀ : B`. Every
[identification](foundation-core.identity-types.md) from `(b₀ , σ b₀)` to
`(b , y)` in `Σ B P` is uniquely the concatenation of the image under
`b ↦ (b , σ b)` of an identification `b₀ ＝ b` and an identification
`σ b ＝ y` in the fiber. In particular, the
[loop space](synthetic-homotopy-theory.loop-spaces.md) of `Σ B P` at
`(b₀ , σ b₀)` is the product of the loop space of `B` at `b₀` and the loop
space of `P b₀` at `σ b₀`.

## Definitions

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (σ : (b : B) → P b) (b₀ : B)
  where

  concat-section-fiber-Id :
    (t : Σ B P) →
    Σ (b₀ ＝ pr1 t) (λ _ → σ (pr1 t) ＝ pr2 t) → (b₀ , σ b₀) ＝ t
  concat-section-fiber-Id t (β , φ) =
    ap (map-section-family σ) β ∙ ap (pair (pr1 t)) φ

  concat-section-fiber-Ω :
    (b₀ ＝ b₀) × (σ b₀ ＝ σ b₀) → Id {A = Σ B P} (b₀ , σ b₀) (b₀ , σ b₀)
  concat-section-fiber-Ω = concat-section-fiber-Id (b₀ , σ b₀)
```

## Properties

### Identifications in a dependent pair type with a section decompose uniquely

```agda
module _
  {l1 l2 : Level} {B : UU l1} (P : B → UU l2) (σ : (b : B) → P b) (b₀ : B)
  where

  abstract
    is-torsorial-section-fiber-Id :
      is-torsorial
        ( λ (t : Σ B P) → Σ (b₀ ＝ pr1 t) (λ _ → σ (pr1 t) ＝ pr2 t))
    is-torsorial-section-fiber-Id =
      is-torsorial-Eq-structure
        ( is-torsorial-Id b₀)
        ( b₀ , refl)
        ( is-torsorial-Id (σ b₀))

    is-equiv-concat-section-fiber-Id :
      (t : Σ B P) → is-equiv (concat-section-fiber-Id P σ b₀ t)
    is-equiv-concat-section-fiber-Id =
      is-fiberwise-equiv-is-equiv-tot
        ( is-equiv-is-contr
          ( tot (concat-section-fiber-Id P σ b₀))
          ( is-torsorial-section-fiber-Id)
          ( is-torsorial-Id (b₀ , σ b₀)))

  is-equiv-concat-section-fiber-Ω :
    is-equiv (concat-section-fiber-Ω P σ b₀)
  is-equiv-concat-section-fiber-Ω =
    is-equiv-concat-section-fiber-Id (b₀ , σ b₀)
```
