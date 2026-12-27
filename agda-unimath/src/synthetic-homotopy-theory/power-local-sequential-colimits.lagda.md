# Power-local sequential colimits

```agda
{-# OPTIONS --lossy-unification #-}

module synthetic-homotopy-theory.power-local-sequential-colimits where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.embeddings
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.torsorial-type-families
open import foundation.truncation-levels
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.universe-levels

open import structured-types.pointed-maps
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cocones-under-sequential-diagrams
open import synthetic-homotopy-theory.eckmann-hilton-argument
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.morphisms-sequential-diagrams
open import synthetic-homotopy-theory.points-sequential-diagrams
open import synthetic-homotopy-theory.power-local-types
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.powers-of-parallel-identifications
open import synthetic-homotopy-theory.powers-of-parallel-identifications-sequential-colimits
open import synthetic-homotopy-theory.sequential-colimits-morphisms-homotopic-to-transition-maps
open import synthetic-homotopy-theory.sequential-colimits-of-connected-types
open import synthetic-homotopy-theory.sequential-diagrams
open import synthetic-homotopy-theory.universal-property-sequential-colimits
```

</details>

## Idea

Consider a [pointed type](structured-types.pointed-types.md) `X` and a
[pointed map](structured-types.pointed-maps.md) `d : X →∗ X` such that the
induced map on [loop spaces](synthetic-homotopy-theory.loop-spaces.md) is
[homotopic](foundation-core.homotopies.md) to the `m`-th
[power map](synthetic-homotopy-theory.powers-of-loops.md),

```text
  Ω d ~ (ω ↦ ωᵐ).
```

Let `X∞` be the
[sequential colimit](synthetic-homotopy-theory.universal-property-sequential-colimits.md)
of the [sequential diagram](synthetic-homotopy-theory.sequential-diagrams.md)

```text
       d        d        d
  X ------> X ------> X ------> ⋯ .
```

Then the `m`-th power map is an [equivalence](foundation-core.equivalences.md)
on the loop space of `X∞` at the base point. Consequently, if `X` is
[0-connected](foundation.0-connected-types.md), then `X∞` is
[`m`-local](synthetic-homotopy-theory.power-local-types.md). This is a version
of Theorem 4.20 of {{#cite CORS20}}.

The power map on the loop space of `X∞` is induced by a
[morphism of sequential diagrams](synthetic-homotopy-theory.morphisms-sequential-diagrams.md)
whose components are power maps. These components are homotopic to the
transition maps `Ω d`, but the naturality squares of the two morphisms need
not agree, so the induced map is not known to be the shift equivalence.
Instead, we use that
[every morphism homotopic to the transition maps induces an equivalence](synthetic-homotopy-theory.sequential-colimits-morphisms-homotopic-to-transition-maps.md)
when concatenation of loops is commutative, which holds in loop spaces by the
[Eckmann–Hilton argument](synthetic-homotopy-theory.eckmann-hilton-argument.md).
To control the coherences, we replace loops by
[pairs of parallel identifications](synthetic-homotopy-theory.powers-of-parallel-identifications-sequential-colimits.md)
with the base point.

## Definitions

### The sequential diagram of a pointed endomap

```agda
module _
  {l : Level} (X : Pointed-Type l) (d : X →∗ X)
  where

  sequential-diagram-pointed-endomap : sequential-diagram l
  pr1 sequential-diagram-pointed-endomap _ = type-Pointed-Type X
  pr2 sequential-diagram-pointed-endomap _ = map-pointed-map d

  point-sequential-diagram-pointed-endomap :
    point-sequential-diagram sequential-diagram-pointed-endomap
  pr1 point-sequential-diagram-pointed-endomap _ = point-Pointed-Type X
  pr2 point-sequential-diagram-pointed-endomap _ =
    preserves-point-pointed-map d
```

## Properties

### Concatenation of loops in identity types is commutative

```agda
module _
  {l : Level} {Y : UU l}
  where

  commutative-concat-loop-Id :
    {u v : Y} (p : u ＝ v) (γ δ : p ＝ p) → γ ∙ δ ＝ δ ∙ γ
  commutative-concat-loop-Id {u} refl = eckmann-hilton-Ω² {A = (Y , u)}

module _
  {l1 l2 : Level} {S : UU l1} {S' : UU l2} (e : S → S') (H : is-emb e)
  (K : (s : S') (γ δ : s ＝ s) → γ ∙ δ ＝ δ ∙ γ)
  where

  commutative-concat-loop-is-emb :
    (s : S) (γ δ : s ＝ s) → γ ∙ δ ＝ δ ∙ γ
  commutative-concat-loop-is-emb s γ δ =
    is-injective-is-equiv
      ( H s s)
      ( ( ap-concat e γ δ) ∙
        ( K (e s) (ap e γ) (ap e δ)) ∙
        ( inv (ap-concat e δ γ)))
```

### The power map is homotopic to the transition map on parallel identifications

```agda
module _
  {l : Level} {Y : UU l}
  where

  eq-parallel-Id-tr-type-Ω :
    {u v : Y} (α : v ＝ u) (ξ : v ＝ v) (ω : u ＝ u) →
    ω ＝ tr-type-Ω α ξ →
    Id
      { A = Σ (Σ Y (u ＝_)) (λ s → u ＝ pr1 s)}
      ( (u , refl) , ω)
      ( (v , inv α ∙ refl) , inv α ∙ ξ)
  eq-parallel-Id-tr-type-Ω refl ξ ω = eq-pair-eq-fiber
```

### Sequential colimits of maps that induce power maps on loop spaces

```agda
module _
  {l1 l2 : Level} (X : Pointed-Type l1) (d : X →∗ X) (m : ℕ)
  (h : map-Ω d ~ power-nat-Ω m X)
  {T : UU l2}
  {c : cocone-sequential-diagram (sequential-diagram-pointed-endomap X d) T}
  (up-c : universal-property-sequential-colimit c)
  (let A = sequential-diagram-pointed-endomap X d)
  (let p∗ = point-sequential-diagram-pointed-endomap X d)
  (let x₀ = point-Pointed-Type X)
  (let t₀ = map-cocone-sequential-diagram c 0 x₀)
  where

  htpy-map-hom-power-nat-parallel-Id-point-sequential-diagram-pointed-endomap :
    (n : ℕ) →
    map-hom-sequential-diagram
      ( sequential-diagram-parallel-Id-point-sequential-diagram c p∗)
      ( hom-power-nat-parallel-Id-point-sequential-diagram c p∗ m)
      ( n) ~
    map-sequential-diagram
      ( sequential-diagram-parallel-Id-point-sequential-diagram c p∗)
      ( n)
  htpy-map-hom-power-nat-parallel-Id-point-sequential-diagram-pointed-endomap
    n ((y , refl) , q) =
    eq-parallel-Id-tr-type-Ω
      ( preserves-point-pointed-map d)
      ( ap (map-pointed-map d) q)
      ( power-nat-parallel-Id m refl q)
      ( compute-power-nat-parallel-Id-refl m q ∙ inv (h q))

  commutative-concat-loop-sequential-diagram-parallel-Id-point-sequential-diagram-pointed-endomap :
    (n : ℕ)
    (s :
      family-sequential-diagram
        ( sequential-diagram-parallel-Id-point-sequential-diagram c p∗)
        ( n))
    (γ δ : s ＝ s) → γ ∙ δ ＝ δ ∙ γ
  commutative-concat-loop-sequential-diagram-parallel-Id-point-sequential-diagram-pointed-endomap
    n =
    commutative-concat-loop-is-emb
      ( map-left-unit-law-Σ-is-contr (is-torsorial-Id x₀) (x₀ , refl))
      ( is-emb-is-equiv
        ( is-equiv-map-left-unit-law-Σ-is-contr
          ( is-torsorial-Id x₀)
          ( x₀ , refl)))
      ( commutative-concat-loop-Id)

  abstract
    is-equiv-map-power-nat-parallel-Id-point-sequential-colimit-pointed-endomap :
      is-equiv (map-power-nat-parallel-Id-point-sequential-colimit c p∗ m)
    is-equiv-map-power-nat-parallel-Id-point-sequential-colimit-pointed-endomap =
      is-equiv-map-cocone-hom-shift-once-sequential-diagram-htpy-transition-map
        ( commutative-concat-loop-sequential-diagram-parallel-Id-point-sequential-diagram-pointed-endomap)
        ( hom-power-nat-parallel-Id-point-sequential-diagram c p∗ m)
        ( htpy-map-hom-power-nat-parallel-Id-point-sequential-diagram-pointed-endomap)
        ( up-cocone-parallel-Id-point-sequential-diagram c p∗ up-c)
        ( up-cocone-parallel-Id-point-sequential-diagram c p∗ up-c)
        ( map-power-nat-parallel-Id-point-sequential-colimit c p∗ m)
        ( htpy-cocone-map-power-nat-parallel-Id-point-sequential-colimit
          c p∗ m)

    is-equiv-power-nat-Ω-sequential-colimit-pointed-endomap :
      is-equiv (power-nat-Ω m (T , t₀))
    is-equiv-power-nat-Ω-sequential-colimit-pointed-endomap =
      is-equiv-htpy'
        ( power-nat-parallel-Id m refl)
        ( compute-power-nat-parallel-Id-refl m)
        ( is-fiberwise-equiv-is-equiv-tot
          ( is-equiv-map-power-nat-parallel-Id-point-sequential-colimit-pointed-endomap)
          ( t₀ , refl))

  is-power-local-sequential-colimit-pointed-endomap :
    is-0-connected (type-Pointed-Type X) → is-power-local m T
  is-power-local-sequential-colimit-pointed-endomap H =
    is-power-local-is-equiv-power-nat-Ω-is-0-connected m
      ( is-connected-sequential-colimit zero-𝕋 c up-c (λ _ → H))
      ( t₀)
      ( is-equiv-power-nat-Ω-sequential-colimit-pointed-endomap)
```

## References

{{#bibliography}}
