# Cohomology of the pants graph

```agda
module synthetic-homotopy-theory.cohomology-pants-graph where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-types
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.propositional-truncations
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-multiples-of-elements-abelian-groups

open import structured-types.pointed-maps

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cohomology-circle
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.power-maps-circle
open import synthetic-homotopy-theory.powers-of-loops
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
open import synthetic-homotopy-theory.wedges-of-pointed-types
```

</details>

## Idea

The
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
`Hⁿ(𝕊¹ ∨ 𝕊¹ ; A)` of the
[pants graph](synthetic-homotopy-theory.finite-seifert-types.md) are trivial
for `n ≥ 2`, and the restrictions along the first two boundary maps form an
[equivalence](foundation-core.equivalences.md)

```text
  H¹(𝕊¹ ∨ 𝕊¹ ; A) ≃ H¹(𝕊¹ ; A) × H¹(𝕊¹ ; A).
```

Its inverse is `(u , v) ↦ χ₁* u + χ₂* v`, where the maps `χ₁ χ₂ : 𝕊¹ ∨ 𝕊¹ → 𝕊¹`
send one of the two loops of the pants graph to the loop of the circle and the
other one to the constant loop. In these coordinates the restriction along the
third boundary map, which is the inverse of the composite of the two loops, is
`(u , v) ↦ - (u + v)`.

## Definitions

### The map from the pants graph to the circle that sends the second loop to the loop of the circle

The map `χ₁` is the map `winding-map-pants-graph`.

```agda
loop-bouquet-structure-second-winding-map-pants-graph :
  unit + unit → base-𝕊¹ ＝ base-𝕊¹
loop-bouquet-structure-second-winding-map-pants-graph (inl star) = refl
loop-bouquet-structure-second-winding-map-pants-graph (inr star) = loop-𝕊¹

second-winding-map-pants-graph : pants-graph → 𝕊¹
second-winding-map-pants-graph =
  map-inv-is-equiv
    ( up-bouquet-structure-pants-graph 𝕊¹)
    ( base-𝕊¹ , loop-bouquet-structure-second-winding-map-pants-graph)

Eq-bouquet-structure-second-winding-map-pants-graph :
  Eq-bouquet-structure
    ( ev-bouquet-structure
      ( bouquet-structure-pants-graph)
      ( 𝕊¹)
      ( second-winding-map-pants-graph))
    ( base-𝕊¹ , loop-bouquet-structure-second-winding-map-pants-graph)
Eq-bouquet-structure-second-winding-map-pants-graph =
  Eq-eq-bouquet-structure _ _
    ( is-section-map-inv-is-equiv
      ( up-bouquet-structure-pants-graph 𝕊¹)
      ( base-𝕊¹ , loop-bouquet-structure-second-winding-map-pants-graph))
```

### The restriction of cohomology classes of the pants graph to the first two boundary circles

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  map-restriction-boundary-cohomology-Ab-pants-graph :
    type-cohomology-Ab pants-graph A n →
    type-cohomology-Ab 𝕊¹ A n × type-cohomology-Ab 𝕊¹ A n
  map-restriction-boundary-cohomology-Ab-pants-graph c =
    ( map-precomp-cohomology-Ab first-boundary-map-pants-graph A n c ,
      map-precomp-cohomology-Ab second-boundary-map-pants-graph A n c)

  map-inv-restriction-boundary-cohomology-Ab-pants-graph :
    type-cohomology-Ab 𝕊¹ A n × type-cohomology-Ab 𝕊¹ A n →
    type-cohomology-Ab pants-graph A n
  map-inv-restriction-boundary-cohomology-Ab-pants-graph (u , v) =
    add-Ab
      ( cohomology-Ab pants-graph A n)
      ( map-precomp-cohomology-Ab winding-map-pants-graph A n u)
      ( map-precomp-cohomology-Ab second-winding-map-pants-graph A n v)
```

## Properties

### The loops of the boundary circles of a map out of the pants graph

```agda
module _
  {l1 l2 : Level} {S : UU l1} {Z : UU l2} (f : S → Z)
  where

  coherence-square-ap-conjugate-Id :
    {x y : S} (g : x ＝ y) (q : y ＝ y) {z : Z} (p : f x ＝ z) (ω : z ＝ z) →
    ap f (g ∙ (q ∙ inv g)) ∙ p ＝ p ∙ ω →
    ap f q ∙ (ap f (inv g) ∙ p) ＝ (ap f (inv g) ∙ p) ∙ ω
  coherence-square-ap-conjugate-Id refl q p ω α =
    ap (λ r → ap f r ∙ p) (inv right-unit) ∙ α

module _
  {l : Level} {Z : UU l} (χ : pants-graph → Z)
  {z : Z} {ω : unit + unit → z ＝ z}
  (E :
    Eq-bouquet-structure
      ( ev-bouquet-structure bouquet-structure-pants-graph Z χ)
      ( z , ω))
  where

  pointed-map-first-boundary-map-pants-graph : 𝕊¹-Pointed-Type →∗ (Z , z)
  pointed-map-first-boundary-map-pants-graph =
    ( χ ∘ first-boundary-map-pants-graph , pr1 E)

  compute-map-Ω-pointed-map-first-boundary-map-pants-graph :
    map-Ω pointed-map-first-boundary-map-pants-graph loop-𝕊¹ ＝ ω (inl star)
  compute-map-Ω-pointed-map-first-boundary-map-pants-graph =
    compute-conjugation-coherence-square-Ω
      ( pr1 E)
      ( ap (χ ∘ first-boundary-map-pants-graph) loop-𝕊¹)
      ( ω (inl star))
      ( ( ap (_∙ pr1 E) (ap-comp χ first-boundary-map-pants-graph loop-𝕊¹)) ∙
        ( pr2 E (inl star)))

  pointed-map-second-boundary-map-pants-graph : 𝕊¹-Pointed-Type →∗ (Z , z)
  pointed-map-second-boundary-map-pants-graph =
    ( χ ∘ second-boundary-map-pants-graph ,
      ap χ (inv (glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)) ∙
      pr1 E)

  compute-map-Ω-pointed-map-second-boundary-map-pants-graph :
    map-Ω pointed-map-second-boundary-map-pants-graph loop-𝕊¹ ＝ ω (inr star)
  compute-map-Ω-pointed-map-second-boundary-map-pants-graph =
    compute-conjugation-coherence-square-Ω
      ( ap χ (inv (glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)) ∙
        pr1 E)
      ( ap (χ ∘ second-boundary-map-pants-graph) loop-𝕊¹)
      ( ω (inr star))
      ( ( ap
          ( _∙
            ( ap χ
              ( inv (glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)) ∙
              pr1 E))
          ( ap-comp χ second-boundary-map-pants-graph loop-𝕊¹)) ∙
        ( coherence-square-ap-conjugate-Id χ
          ( glue-wedge-Pointed-Type 𝕊¹-Pointed-Type 𝕊¹-Pointed-Type)
          ( ap second-boundary-map-pants-graph loop-𝕊¹)
          ( pr1 E)
          ( ω (inr star))
          ( pr2 E (inr star))))

  pointed-map-third-boundary-map-pants-graph : 𝕊¹-Pointed-Type →∗ (Z , z)
  pointed-map-third-boundary-map-pants-graph =
    ( χ ∘ third-boundary-map-pants-graph ,
      ap χ compute-base-third-boundary-map-pants-graph ∙ pr1 E)

  compute-map-Ω-pointed-map-third-boundary-map-pants-graph :
    map-Ω pointed-map-third-boundary-map-pants-graph loop-𝕊¹ ＝
    inv (ω (inl star) ∙ ω (inr star))
  compute-map-Ω-pointed-map-third-boundary-map-pants-graph =
    compute-conjugation-coherence-square-Ω
      ( ap χ compute-base-third-boundary-map-pants-graph ∙ pr1 E)
      ( ap (χ ∘ third-boundary-map-pants-graph) loop-𝕊¹)
      ( inv (ω (inl star) ∙ ω (inr star)))
      ( vertical-concat-coherence-square-Id
        ( ap (χ ∘ third-boundary-map-pants-graph) loop-𝕊¹)
        ( ap χ compute-base-third-boundary-map-pants-graph)
        ( ap χ compute-base-third-boundary-map-pants-graph)
        ( ap χ third-loop-pants-graph)
        ( pr1 E)
        ( pr1 E)
        ( inv (ω (inl star) ∙ ω (inr star)))
        ( map-coherence-square-ap-Id χ
          ( loop-𝕊¹)
          ( compute-base-third-boundary-map-pants-graph)
          ( compute-base-third-boundary-map-pants-graph)
          ( third-loop-pants-graph)
          ( compute-loop-third-boundary-map-pants-graph))
        ( coherence-square-ap-inv-concat-Id χ
          ( first-loop-pants-graph)
          ( second-loop-pants-graph)
          ( pr1 E)
          ( pr1 E)
          ( pr1 E)
          ( ω (inl star))
          ( ω (inr star))
          ( pr2 E (inl star))
          ( pr2 E (inr star))))
```

### The restrictions of the two winding maps to the boundary circles

```agda
module _
  {l : Level} (A : Ab l) (θ : type-cohomology-Ab 𝕊¹ A 1)
  where

  abstract
    compute-first-boundary-winding-map-cohomology-Ab-pants-graph :
      map-precomp-cohomology-Ab first-boundary-map-pants-graph A 1
        ( map-precomp-cohomology-Ab winding-map-pants-graph A 1 θ) ＝
      θ
    compute-first-boundary-winding-map-cohomology-Ab-pants-graph =
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( winding-map-pants-graph)
          ( first-boundary-map-pants-graph)
          ( A)
          ( 1)
          ( θ))) ∙
      ( compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ A
        ( pointed-map-first-boundary-map-pants-graph
          ( winding-map-pants-graph)
          ( Eq-bouquet-structure-winding-map-pants-graph))
        ( one-ℤ)
        ( compute-map-Ω-pointed-map-first-boundary-map-pants-graph
          ( winding-map-pants-graph)
          ( Eq-bouquet-structure-winding-map-pants-graph))
        ( θ)) ∙
      ( integer-multiple-one-Ab (cohomology-Ab 𝕊¹ A 1) θ)

    compute-second-boundary-winding-map-cohomology-Ab-pants-graph :
      map-precomp-cohomology-Ab second-boundary-map-pants-graph A 1
        ( map-precomp-cohomology-Ab winding-map-pants-graph A 1 θ) ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1)
    compute-second-boundary-winding-map-cohomology-Ab-pants-graph =
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( winding-map-pants-graph)
          ( second-boundary-map-pants-graph)
          ( A)
          ( 1)
          ( θ))) ∙
      ( compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ A
        ( pointed-map-second-boundary-map-pants-graph
          ( winding-map-pants-graph)
          ( Eq-bouquet-structure-winding-map-pants-graph))
        ( zero-ℤ)
        ( compute-map-Ω-pointed-map-second-boundary-map-pants-graph
          ( winding-map-pants-graph)
          ( Eq-bouquet-structure-winding-map-pants-graph))
        ( θ)) ∙
      ( integer-multiple-zero-Ab (cohomology-Ab 𝕊¹ A 1) θ)

    compute-third-boundary-winding-map-cohomology-Ab-pants-graph :
      map-precomp-cohomology-Ab third-boundary-map-pants-graph A 1
        ( map-precomp-cohomology-Ab winding-map-pants-graph A 1 θ) ＝
      neg-Ab (cohomology-Ab 𝕊¹ A 1) θ
    compute-third-boundary-winding-map-cohomology-Ab-pants-graph =
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( winding-map-pants-graph)
          ( third-boundary-map-pants-graph)
          ( A)
          ( 1)
          ( θ))) ∙
      ( compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ A
        ( pointed-map-third-boundary-map-pants-graph
          ( winding-map-pants-graph)
          ( Eq-bouquet-structure-winding-map-pants-graph))
        ( neg-one-ℤ)
        ( ( compute-map-Ω-pointed-map-third-boundary-map-pants-graph
            ( winding-map-pants-graph)
            ( Eq-bouquet-structure-winding-map-pants-graph)) ∙
          ( ap inv right-unit) ∙
          ( inv (power-int-neg-one-Ω 𝕊¹-Pointed-Type loop-𝕊¹)))
        ( θ)) ∙
      ( integer-multiple-neg-one-Ab (cohomology-Ab 𝕊¹ A 1) θ)

    compute-first-boundary-second-winding-map-cohomology-Ab-pants-graph :
      map-precomp-cohomology-Ab first-boundary-map-pants-graph A 1
        ( map-precomp-cohomology-Ab second-winding-map-pants-graph A 1 θ) ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1)
    compute-first-boundary-second-winding-map-cohomology-Ab-pants-graph =
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( second-winding-map-pants-graph)
          ( first-boundary-map-pants-graph)
          ( A)
          ( 1)
          ( θ))) ∙
      ( compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ A
        ( pointed-map-first-boundary-map-pants-graph
          ( second-winding-map-pants-graph)
          ( Eq-bouquet-structure-second-winding-map-pants-graph))
        ( zero-ℤ)
        ( compute-map-Ω-pointed-map-first-boundary-map-pants-graph
          ( second-winding-map-pants-graph)
          ( Eq-bouquet-structure-second-winding-map-pants-graph))
        ( θ)) ∙
      ( integer-multiple-zero-Ab (cohomology-Ab 𝕊¹ A 1) θ)

    compute-second-boundary-second-winding-map-cohomology-Ab-pants-graph :
      map-precomp-cohomology-Ab second-boundary-map-pants-graph A 1
        ( map-precomp-cohomology-Ab second-winding-map-pants-graph A 1 θ) ＝
      θ
    compute-second-boundary-second-winding-map-cohomology-Ab-pants-graph =
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( second-winding-map-pants-graph)
          ( second-boundary-map-pants-graph)
          ( A)
          ( 1)
          ( θ))) ∙
      ( compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ A
        ( pointed-map-second-boundary-map-pants-graph
          ( second-winding-map-pants-graph)
          ( Eq-bouquet-structure-second-winding-map-pants-graph))
        ( one-ℤ)
        ( compute-map-Ω-pointed-map-second-boundary-map-pants-graph
          ( second-winding-map-pants-graph)
          ( Eq-bouquet-structure-second-winding-map-pants-graph))
        ( θ)) ∙
      ( integer-multiple-one-Ab (cohomology-Ab 𝕊¹ A 1) θ)

    compute-third-boundary-second-winding-map-cohomology-Ab-pants-graph :
      map-precomp-cohomology-Ab third-boundary-map-pants-graph A 1
        ( map-precomp-cohomology-Ab second-winding-map-pants-graph A 1 θ) ＝
      neg-Ab (cohomology-Ab 𝕊¹ A 1) θ
    compute-third-boundary-second-winding-map-cohomology-Ab-pants-graph =
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( second-winding-map-pants-graph)
          ( third-boundary-map-pants-graph)
          ( A)
          ( 1)
          ( θ))) ∙
      ( compute-map-precomp-cohomology-Ab-eq-map-Ω-loop-𝕊¹ A
        ( pointed-map-third-boundary-map-pants-graph
          ( second-winding-map-pants-graph)
          ( Eq-bouquet-structure-second-winding-map-pants-graph))
        ( neg-one-ℤ)
        ( ( compute-map-Ω-pointed-map-third-boundary-map-pants-graph
            ( second-winding-map-pants-graph)
            ( Eq-bouquet-structure-second-winding-map-pants-graph)) ∙
          ( inv (power-int-neg-one-Ω 𝕊¹-Pointed-Type loop-𝕊¹)))
        ( θ)) ∙
      ( integer-multiple-neg-one-Ab (cohomology-Ab 𝕊¹ A 1) θ)
```

### The cohomology groups of the pants graph are trivial in degrees at least two

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-succ-pants-graph :
      is-contr (type-cohomology-Ab pants-graph A (succ-ℕ (succ-ℕ n)))
    is-contr-cohomology-Ab-succ-succ-pants-graph =
      is-contr-cohomology-Ab-succ-universal-property-pushout
        ( point base-𝕊¹)
        ( point base-𝕊¹)
        ( cocone-pushout (point base-𝕊¹) (point base-𝕊¹))
        ( up-pushout (point base-𝕊¹) (point base-𝕊¹))
        ( A)
        ( succ-ℕ n)
        ( is-contr-cohomology-Ab-succ-is-contr unit A n is-contr-unit)
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n)
        ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n)
```

### The first cohomology group of the pants graph

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph :
      ( map-restriction-boundary-cohomology-Ab-pants-graph A 1 ∘
        map-inv-restriction-boundary-cohomology-Ab-pants-graph A 1) ~
      id
    is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph (u , v) =
      eq-pair
        ( ( preserves-add-hom-Ab
            ( cohomology-Ab pants-graph A 1)
            ( cohomology-Ab 𝕊¹ A 1)
            ( hom-precomp-cohomology-Ab first-boundary-map-pants-graph A 1)) ∙
          ( ap-binary
            ( add-Ab (cohomology-Ab 𝕊¹ A 1))
            ( compute-first-boundary-winding-map-cohomology-Ab-pants-graph A u)
            ( compute-first-boundary-second-winding-map-cohomology-Ab-pants-graph
              ( A)
              ( v))) ∙
          ( right-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) u))
        ( ( preserves-add-hom-Ab
            ( cohomology-Ab pants-graph A 1)
            ( cohomology-Ab 𝕊¹ A 1)
            ( hom-precomp-cohomology-Ab second-boundary-map-pants-graph A 1)) ∙
          ( ap-binary
            ( add-Ab (cohomology-Ab 𝕊¹ A 1))
            ( compute-second-boundary-winding-map-cohomology-Ab-pants-graph A u)
            ( compute-second-boundary-second-winding-map-cohomology-Ab-pants-graph
              ( A)
              ( v))) ∙
          ( left-unit-law-add-Ab (cohomology-Ab 𝕊¹ A 1) v))

    is-retraction-map-inv-restriction-boundary-cohomology-Ab-pants-graph :
      ( map-inv-restriction-boundary-cohomology-Ab-pants-graph A 1 ∘
        map-restriction-boundary-cohomology-Ab-pants-graph A 1) ~
      id
    is-retraction-map-inv-restriction-boundary-cohomology-Ab-pants-graph c =
      eq-eq-restriction-cohomology-Ab
        ( point base-𝕊¹)
        ( point base-𝕊¹)
        ( cocone-pushout (point base-𝕊¹) (point base-𝕊¹))
        ( up-pushout (point base-𝕊¹) (point base-𝕊¹))
        ( A)
        ( 0)
        ( λ w →
          unit-trunc-Prop
            ( zero-Ab (cohomology-Ab 𝕊¹ A 0) ,
              map-precomp-cohomology-Ab (terminal-map 𝕊¹) A 0 w ,
              ( left-zero-law-difference-map-cohomology-Ab
                ( point base-𝕊¹)
                ( point base-𝕊¹)
                ( A)
                ( 0)
                ( _)) ∙
              ( inv
                ( preserves-comp-map-precomp-cohomology-Ab
                  ( terminal-map 𝕊¹)
                  ( point base-𝕊¹)
                  ( A)
                  ( 0)
                  ( w))) ∙
              ( preserves-id-map-precomp-cohomology-Ab unit A 0 w)))
        ( _)
        ( c)
        ( ap
          ( pr1)
          ( is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph
            ( map-restriction-boundary-cohomology-Ab-pants-graph A 1 c)))
        ( ap
          ( pr2)
          ( is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph
            ( map-restriction-boundary-cohomology-Ab-pants-graph A 1 c)))

  is-equiv-map-restriction-boundary-cohomology-Ab-pants-graph :
    is-equiv (map-restriction-boundary-cohomology-Ab-pants-graph A 1)
  is-equiv-map-restriction-boundary-cohomology-Ab-pants-graph =
    is-equiv-is-invertible
      ( map-inv-restriction-boundary-cohomology-Ab-pants-graph A 1)
      ( is-section-map-inv-restriction-boundary-cohomology-Ab-pants-graph)
      ( is-retraction-map-inv-restriction-boundary-cohomology-Ab-pants-graph)
```

### The restriction to the third boundary circle

```agda
module _
  {l : Level} (A : Ab l)
  where

  abstract
    compute-third-boundary-cohomology-Ab-pants-graph :
      (c : type-cohomology-Ab pants-graph A 1) →
      map-precomp-cohomology-Ab third-boundary-map-pants-graph A 1 c ＝
      neg-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( add-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( map-precomp-cohomology-Ab first-boundary-map-pants-graph A 1 c)
          ( map-precomp-cohomology-Ab second-boundary-map-pants-graph A 1 c))
    compute-third-boundary-cohomology-Ab-pants-graph c =
      ( ap
        ( map-precomp-cohomology-Ab third-boundary-map-pants-graph A 1)
        ( inv
          ( is-retraction-map-inv-restriction-boundary-cohomology-Ab-pants-graph
            ( A)
            ( c)))) ∙
      ( preserves-add-hom-Ab
        ( cohomology-Ab pants-graph A 1)
        ( cohomology-Ab 𝕊¹ A 1)
        ( hom-precomp-cohomology-Ab third-boundary-map-pants-graph A 1)) ∙
      ( ap-binary
        ( add-Ab (cohomology-Ab 𝕊¹ A 1))
        ( compute-third-boundary-winding-map-cohomology-Ab-pants-graph A _)
        ( compute-third-boundary-second-winding-map-cohomology-Ab-pants-graph
          ( A)
          ( _))) ∙
      ( inv (distributive-neg-add-Ab (cohomology-Ab 𝕊¹ A 1) _ _))
```
