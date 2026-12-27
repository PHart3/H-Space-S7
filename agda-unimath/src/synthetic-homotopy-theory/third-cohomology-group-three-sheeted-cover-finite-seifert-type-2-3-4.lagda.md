# The third cohomology group of the three-sheeted cover of the finite Seifert type `M(2,3,4)`

```agda
module synthetic-homotopy-theory.third-cohomology-group-three-sheeted-cover-finite-seifert-type-2-3-4 where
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
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.propositional-truncations
open import foundation.sets
open import foundation.surjective-maps
open import foundation.unit-type
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-linear-expressions-abelian-groups
open import group-theory.multiples-of-elements-abelian-groups

open import lists.tuples

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.cohomology-circle
open import synthetic-homotopy-theory.cohomology-connected-types
open import synthetic-homotopy-theory.cohomology-coproduct-types
open import synthetic-homotopy-theory.cohomology-finite-seifert-types
open import synthetic-homotopy-theory.cohomology-products-with-circle
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.free-loops-of-maps-out-of-circle
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.restriction-first-cohomology-classes-along-loops
open import synthetic-homotopy-theory.third-cohomology-group-finite-seifert-types
open import synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4
open import synthetic-homotopy-theory.three-sheeted-covers-bouquets-of-two-circles
open import synthetic-homotopy-theory.three-sheeted-covers-circle
open import synthetic-homotopy-theory.universal-property-bouquets-of-circles
```

</details>

## Idea

Let `Q` be the
[three-sheeted cover](synthetic-homotopy-theory.three-sheeted-cover-finite-seifert-type-2-3-4.md)
of the
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2,3,4)` and let `A` be an [abelian group](group-theory.abelian-groups.md)
such that the map `θ ↦ 3θ` is an [equivalence](foundation-core.equivalences.md)
on `H¹(𝕊¹ ; A)`. Then the projection `Σ M(2,3,4) Q → M(2,3,4)` induces an
equivalence

```text
  H³(M(2,3,4) ; A) ≃ H³(Σ M(2,3,4) Q ; A)
```

on third
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md).

The total space `Σ M(2,3,4) Q` is the pushout of a span of five tori and five
circles under `W̃ × 𝕊¹`, where `W̃` is a bouquet of four circles with loops
`ξ₁ , ξ₂ , ξ₃ , ξ₄`. Write `xᵢ` for the restriction of a class `β : H¹(W̃ ; A)`
along `ξᵢ`. By the free loops of the five boundary maps, the Mayer–Vietoris
difference of the class of `H²(W̃ × 𝕊¹ ; A)` determined by `β` restricts on the
five tori to the classes determined by

```text
  - x₁ ,   - x₃ ,   - (x₄ + x₂) ,   x₄ + x₃ + x₁ ,   x₂.
```

These five elements can be prescribed freely subject to the condition that their
sum is zero. The second torus of `M(2,3,4)` is covered by the third of the five
tori alone, by the map `(u , t) ↦ (3u , t)`. Hence the class of
`H³(M(2,3,4) ; A)` determined by `θ` on the second torus is sent to the class
determined by `3θ` on the third of the five tori.

## Properties

### The cohomology groups of the pieces of the span of five tori

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-succ-total-space-three-sheeted-cover-pants-graph :
      is-contr
        ( type-cohomology-Ab
          ( total-space-three-sheeted-cover-pants-graph)
          ( A)
          ( succ-ℕ (succ-ℕ n)))
    is-contr-cohomology-Ab-succ-succ-total-space-three-sheeted-cover-pants-graph =
      is-contr-cohomology-Ab-succ-is-merely-null-homotopic-map
        ( total-space-three-sheeted-cover-pants-graph)
        ( A)
        ( succ-ℕ n)
        ( is-merely-null-homotopic-map-is-finite-bouquet-structure-is-1-connected
          ( bouquet-structure-total-space-three-sheeted-cover-pants-graph)
          ( up-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
          ( is-finite-index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles)
          ( is-1-connected-eilenberg-mac-lane-space-Ab-succ A n))

module _
  {l : Level} (A : Ab l) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-succ-succ-product-total-space-three-sheeted-cover-pants-graph-𝕊¹ :
      is-contr
        ( type-cohomology-Ab
          ( total-space-three-sheeted-cover-pants-graph × 𝕊¹)
          ( A)
          ( succ-ℕ (succ-ℕ (succ-ℕ n))))
    is-contr-cohomology-Ab-succ-succ-succ-product-total-space-three-sheeted-cover-pants-graph-𝕊¹ =
      is-contr-cohomology-Ab-product-𝕊¹
        ( total-space-three-sheeted-cover-pants-graph)
        ( A)
        ( succ-ℕ (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-total-space-three-sheeted-cover-pants-graph
          ( A)
          ( succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-total-space-three-sheeted-cover-pants-graph
          ( A)
          ( n))

    is-contr-cohomology-Ab-succ-succ-codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      is-contr
        ( type-cohomology-Ab
          ( codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( succ-ℕ (succ-ℕ n)))
    is-contr-cohomology-Ab-succ-succ-codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      is-contr-cohomology-Ab-coproduct ((𝕊¹ + 𝕊¹) + 𝕊¹) (𝕊¹ + 𝕊¹) A
        ( succ-ℕ (succ-ℕ n))
        ( is-contr-cohomology-Ab-succ-succ-coproduct-three-𝕊¹ A n)
        ( is-contr-cohomology-Ab-coproduct 𝕊¹ 𝕊¹ A (succ-ℕ (succ-ℕ n))
          ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n)
          ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A n))
```

### The five coordinates of the difference map

```agda
module _
  {l : Level} (A : Ab l)
  ( x :
    index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles →
    type-cohomology-Ab 𝕊¹ A 1)
  where

  first-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    type-cohomology-Ab 𝕊¹ A 1
  first-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    neg-Ab (cohomology-Ab 𝕊¹ A 1) (x (inl (inl star)))

  second-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    type-cohomology-Ab 𝕊¹ A 1
  second-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    neg-Ab (cohomology-Ab 𝕊¹ A 1) (x (inr (inl star)))

  third-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    type-cohomology-Ab 𝕊¹ A 1
  third-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    neg-Ab
      ( cohomology-Ab 𝕊¹ A 1)
      ( add-Ab (cohomology-Ab 𝕊¹ A 1) (x (inr (inr star))) (x (inl (inr star))))

  fourth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    type-cohomology-Ab 𝕊¹ A 1
  fourth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    neg-Ab
      ( cohomology-Ab 𝕊¹ A 1)
      ( add-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( neg-Ab (cohomology-Ab 𝕊¹ A 1) (x (inr (inr star))))
        ( add-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( neg-Ab (cohomology-Ab 𝕊¹ A 1) (x (inr (inl star))))
          ( neg-Ab (cohomology-Ab 𝕊¹ A 1) (x (inl (inl star))))))

  fifth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    type-cohomology-Ab 𝕊¹ A 1
  fifth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
    neg-Ab
      ( cohomology-Ab 𝕊¹ A 1)
      ( neg-Ab (cohomology-Ab 𝕊¹ A 1) (x (inl (inr star))))

  abstract
    is-zero-sum-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      add-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( add-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( add-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( third-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( fourth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
            ( first-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
          ( second-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4))
        ( fifth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4) ＝
      zero-Ab (cohomology-Ab 𝕊¹ A 1)
    is-zero-sum-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      eq-ev-eq-coefficients-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( add-integer-linear-expression
          ( add-integer-linear-expression
            ( add-integer-linear-expression
              ( add-integer-linear-expression
                ( neg-integer-linear-expression
                  ( add-integer-linear-expression
                    ( var-three-integer-linear-expression)
                    ( var-one-integer-linear-expression)))
                ( neg-integer-linear-expression
                  ( add-integer-linear-expression
                    ( neg-integer-linear-expression
                      ( var-three-integer-linear-expression))
                    ( add-integer-linear-expression
                      ( neg-integer-linear-expression
                        ( var-two-integer-linear-expression))
                      ( neg-integer-linear-expression
                        ( var-zero-integer-linear-expression))))))
              ( neg-integer-linear-expression
                ( var-zero-integer-linear-expression)))
            ( neg-integer-linear-expression
              ( var-two-integer-linear-expression)))
          ( neg-integer-linear-expression
            ( neg-integer-linear-expression
              ( var-one-integer-linear-expression))))
        ( zero-integer-linear-expression)
        ( refl)
        ( x (inl (inl star)) ∷
          x (inl (inr star)) ∷
          x (inr (inl star)) ∷
          x (inr (inr star)) ∷
          empty-tuple)
```

### The restrictions of the difference map to the five tori

```agda
module _
  {l : Level} (A : Ab l)
  (let
    f =
      left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    g =
      right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    v₀ =
      base-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-pants-graph))
  (let
    ξ =
      loop-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-pants-graph))
  (β : type-cohomology-Ab total-space-three-sheeted-cover-pants-graph A 1)
  (b :
    type-cohomology-Ab
      ( codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( A)
      ( 2))
  (let x = λ i → map-restriction-loop-cohomology-Ab A (ξ i) β)
  where

  abstract
    compute-map-precomp-difference-map-cohomology-Ab-two-has-free-loop-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      ( j :
        𝕊¹ × 𝕊¹ →
        spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      (k : 𝕊¹ → total-space-three-sheeted-cover-pants-graph) →
      f ∘ j ~ map-product k id →
      {u : v₀ ＝ v₀} → has-free-loop-map-𝕊¹ k (v₀ , u) →
      map-precomp-cohomology-Ab j A 2
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹
            ( total-space-three-sheeted-cover-pants-graph)
            ( A)
            ( 1)
            ( β))
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( neg-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( map-restriction-loop-cohomology-Ab A u β))
    compute-map-precomp-difference-map-cohomology-Ab-two-has-free-loop-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
      j k K E =
      ( compute-map-precomp-difference-map-right-summand-cohomology-Ab-product-𝕊¹
        ( f)
        ( g)
        ( A)
        ( 1)
        ( is-contr-cohomology-Ab-succ-succ-codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( A)
          ( 0))
        ( j)
        ( k)
        ( K)
        ( β)
        ( b)) ∙
      ( ap
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
          neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ A k E β))

    compute-first-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A 2
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹
            ( total-space-three-sheeted-cover-pants-graph)
            ( A)
            ( 1)
            ( β))
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( first-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( A)
          ( x))
    compute-first-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      compute-map-precomp-difference-map-cohomology-Ab-two-has-free-loop-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( inl ∘ inl ∘ inl)
        ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
          inl ∘ inl ∘ inl)
        ( refl-htpy)
        ( has-free-loop-first-boundary-map-total-space-three-sheeted-cover-pants-graph)

    compute-second-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A 2
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹
            ( total-space-three-sheeted-cover-pants-graph)
            ( A)
            ( 1)
            ( β))
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( second-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( A)
          ( x))
    compute-second-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      compute-map-precomp-difference-map-cohomology-Ab-two-has-free-loop-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( inl ∘ inl ∘ inr)
        ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
          inl ∘ inl ∘ inr)
        ( refl-htpy)
        ( has-free-loop-second-boundary-map-total-space-three-sheeted-cover-pants-graph)

    compute-third-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inl ∘ inr) A 2
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹
            ( total-space-three-sheeted-cover-pants-graph)
            ( A)
            ( 1)
            ( β))
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( third-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( A)
          ( x))
    compute-third-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      ( compute-map-precomp-difference-map-cohomology-Ab-two-has-free-loop-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( inl ∘ inr)
        ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
          inl ∘ inr)
        ( refl-htpy)
        ( has-free-loop-third-boundary-map-total-space-three-sheeted-cover-pants-graph)) ∙
      ( ap
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
          neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( compute-map-restriction-loop-cohomology-Ab-concat A
          ( ξ (inr (inr star)))
          ( ξ (inl (inr star)))
          ( β)))

    compute-fourth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inr ∘ inl) A 2
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹
            ( total-space-three-sheeted-cover-pants-graph)
            ( A)
            ( 1)
            ( β))
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( fourth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( A)
          ( x))
    compute-fourth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      ( compute-map-precomp-difference-map-cohomology-Ab-two-has-free-loop-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( inr ∘ inl)
        ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
          inr ∘ inl)
        ( refl-htpy)
        ( has-free-loop-fourth-boundary-map-total-space-three-sheeted-cover-pants-graph)) ∙
      ( ap
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
          neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( ( compute-map-restriction-loop-cohomology-Ab-concat A
            ( inv (ξ (inr (inr star))))
            ( inv (ξ (inr (inl star))) ∙ inv (ξ (inl (inl star))))
            ( β)) ∙
          ( ap-binary
            ( add-Ab (cohomology-Ab 𝕊¹ A 1))
            ( compute-map-restriction-loop-cohomology-Ab-inv A
              ( ξ (inr (inr star)))
              ( β))
            ( ( compute-map-restriction-loop-cohomology-Ab-concat A
                ( inv (ξ (inr (inl star))))
                ( inv (ξ (inl (inl star))))
                ( β)) ∙
              ( ap-binary
                ( add-Ab (cohomology-Ab 𝕊¹ A 1))
                ( compute-map-restriction-loop-cohomology-Ab-inv A
                  ( ξ (inr (inl star)))
                  ( β))
                ( compute-map-restriction-loop-cohomology-Ab-inv A
                  ( ξ (inl (inl star)))
                  ( β)))))))

    compute-fifth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inr ∘ inr) A 2
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹
            ( total-space-three-sheeted-cover-pants-graph)
            ( A)
            ( 1)
            ( β))
          ( b)) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( fifth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( A)
          ( x))
    compute-fifth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      ( compute-map-precomp-difference-map-cohomology-Ab-two-has-free-loop-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( inr ∘ inr)
        ( boundary-map-total-space-three-sheeted-cover-pants-graph ∘
          inr ∘ inr)
        ( refl-htpy)
        ( has-free-loop-fifth-boundary-map-total-space-three-sheeted-cover-pants-graph)) ∙
      ( ap
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
          neg-Ab (cohomology-Ab 𝕊¹ A 1))
        ( compute-map-restriction-loop-cohomology-Ab-inv A
          ( ξ (inl (inr star)))
          ( β)))
```

### The restrictions to the five tori of classes on the three tori of `M(2,3,4)`

```agda
module _
  {l : Level} (A : Ab l)
  (let
    k =
      pr1 ∘
      map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (w : type-cohomology-Ab (((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹)) A 2)
  where

  abstract
    eq-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      ( j :
        𝕊¹ × 𝕊¹ →
        spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      (j' : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
      (m : 𝕊¹ × 𝕊¹ → 𝕊¹ × 𝕊¹) → k ∘ j ~ j' ∘ m →
      map-precomp-cohomology-Ab j A 2 (map-precomp-cohomology-Ab k A 2 w) ＝
      map-precomp-cohomology-Ab m A 2 (map-precomp-cohomology-Ab j' A 2 w)
    eq-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
      j j' m K =
      ( inv (preserves-comp-map-precomp-cohomology-Ab k j A 2 w)) ∙
      ( htpy-map-precomp-cohomology-Ab A 2 K w) ∙
      ( preserves-comp-map-precomp-cohomology-Ab j' m A 2 w)

    is-zero-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      ( j :
        𝕊¹ × 𝕊¹ →
        spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      (j' : 𝕊¹ × 𝕊¹ → ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
      (m : 𝕊¹ × 𝕊¹ → 𝕊¹ × 𝕊¹) → k ∘ j ~ j' ∘ m →
      map-precomp-cohomology-Ab j' A 2 w ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2) →
      map-precomp-cohomology-Ab j A 2 (map-precomp-cohomology-Ab k A 2 w) ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
    is-zero-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
      j j' m K α =
      ( eq-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        j j' m K) ∙
      ( ap (map-precomp-cohomology-Ab m A 2) α) ∙
      ( preserves-zero-hom-Ab
        ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
        ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
        ( hom-precomp-cohomology-Ab m A 2))

module _
  {l : Level} (A : Ab l)
  (let
    k =
      pr1 ∘
      map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (θ : type-cohomology-Ab 𝕊¹ A 1)
  where

  abstract
    is-zero-inl-inl-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus :
      map-precomp-cohomology-Ab (inl ∘ inl) A 2
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))) ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
    is-zero-inl-inl-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus =
      ( compute-inl-inl-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
        ( A)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( θ)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))) ∙
      ( preserves-zero-hom-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
        ( hom-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1))

    is-zero-inr-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus :
      map-precomp-cohomology-Ab inr A 2
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))) ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
    is-zero-inr-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus =
      ( compute-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
        ( A)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( θ)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))) ∙
      ( preserves-zero-hom-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
        ( hom-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1))

    is-zero-first-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A 2
        ( map-precomp-cohomology-Ab k A 2
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
    is-zero-first-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      is-zero-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( _)
        ( inl ∘ inl ∘ inl)
        ( inl ∘ inl)
        ( map-product
          ( pr1 ∘ double-map-first-boundary-three-sheeted-cover-pants-graph)
          ( id))
        ( refl-htpy)
        ( is-zero-inl-inl-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus)

    is-zero-second-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A 2
        ( map-precomp-cohomology-Ab k A 2
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
    is-zero-second-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      is-zero-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( _)
        ( inl ∘ inl ∘ inr)
        ( inl ∘ inl)
        ( map-product
          ( pr1 ∘ single-map-first-boundary-three-sheeted-cover-pants-graph)
          ( id))
        ( refl-htpy)
        ( is-zero-inl-inl-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus)

    is-zero-fourth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inr ∘ inl) A 2
        ( map-precomp-cohomology-Ab k A 2
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
    is-zero-fourth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      is-zero-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( _)
        ( inr ∘ inl)
        ( inr)
        ( map-product
          ( pr1 ∘ double-map-third-boundary-three-sheeted-cover-pants-graph)
          ( id))
        ( refl-htpy)
        ( is-zero-inr-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus)

    is-zero-fifth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inr ∘ inr) A 2
        ( map-precomp-cohomology-Ab k A 2
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ＝
      zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
    is-zero-fifth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      is-zero-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( _)
        ( inr ∘ inr)
        ( inr)
        ( map-product
          ( pr1 ∘ single-map-third-boundary-three-sheeted-cover-pants-graph)
          ( id))
        ( refl-htpy)
        ( is-zero-inr-map-inv-coordinates-second-torus-cohomology-Ab-coproduct-three-torus)

    compute-third-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab (inl ∘ inr) A 2
        ( map-precomp-cohomology-Ab k A 2
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ＝
      map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
        ( multiple-Ab (cohomology-Ab 𝕊¹ A 1) 3 θ)
    compute-third-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      ( eq-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( _)
        ( inl ∘ inr)
        ( inl ∘ inr)
        ( map-product
          ( pr1 ∘ map-second-boundary-three-sheeted-cover-pants-graph)
          ( id))
        ( refl-htpy)) ∙
      ( ap
        ( map-precomp-cohomology-Ab
          ( map-product
            ( pr1 ∘ map-second-boundary-three-sheeted-cover-pants-graph)
            ( id))
          ( A)
          ( 2))
        ( compute-inl-inr-map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus
          ( A)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( θ)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ∙
      ( naturality-precomp-map-right-summand-cohomology-Ab-product-𝕊¹
        ( pr1 ∘ map-second-boundary-three-sheeted-cover-pants-graph)
        ( A)
        ( 1)
        ( θ)) ∙
      ( ap
        ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
        ( ( compute-map-precomp-cohomology-Ab-has-free-loop-map-𝕊¹ A
            ( pr1 ∘ map-second-boundary-three-sheeted-cover-pants-graph)
            ( has-free-loop-pr1-map-compute-total-space-cycle-cover-𝕊¹
              ( second-boundary-three-sheeted-cover-pants-graph)
              ( equiv-chart-second-boundary-three-sheeted-cover-pants-graph)
              ( coherence-square-chart-second-boundary-three-sheeted-cover-pants-graph))
            ( θ)) ∙
          ( compute-map-restriction-loop-cohomology-Ab-concat A
            ( loop-𝕊¹ ∙ loop-𝕊¹)
            ( loop-𝕊¹)
            ( θ)) ∙
          ( ap-binary
            ( add-Ab (cohomology-Ab 𝕊¹ A 1))
            ( ( compute-map-restriction-loop-cohomology-Ab-concat A
                ( loop-𝕊¹)
                ( loop-𝕊¹)
                ( θ)) ∙
              ( ap-binary
                ( add-Ab (cohomology-Ab 𝕊¹ A 1))
                ( is-id-map-restriction-loop-cohomology-Ab-loop-𝕊¹ A θ)
                ( is-id-map-restriction-loop-cohomology-Ab-loop-𝕊¹ A θ)))
            ( is-id-map-restriction-loop-cohomology-Ab-loop-𝕊¹ A θ))))
```

### The projection of the three-sheeted cover on the classes of the second torus

```agda
module _
  {l : Level} (A : Ab l)
  (let
    f =
      left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    g =
      right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    k =
      pr1 ∘
      map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (θ : type-cohomology-Ab 𝕊¹ A 1)
  where

  abstract
    compute-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab
        ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
        ( A)
        ( 3)
        ( map-presentation-third-cohomology-Ab-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( int-ℕ 4)
          ( A)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( θ)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))) ＝
      connecting-map-cohomology-Ab f g
        ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( A)
        ( 2)
        ( map-precomp-cohomology-Ab k A 2
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
            ( θ)
            ( zero-Ab (cohomology-Ab 𝕊¹ A 1))))
    compute-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      ( ap
        ( map-precomp-cohomology-Ab pr1 A 3)
        ( compute-map-presentation-third-cohomology-Ab-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( int-ℕ 4)
          ( A)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( θ)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ∙
      ( naturality-precomp-connecting-map-cohomology-Ab
        ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
        ( cocone-pushout
          ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
          ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
        ( up-pushout
          ( left-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4))
          ( right-map-span-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4)))
        ( f)
        ( g)
        ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( pr1 ∘
          map-domain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( pr1 ∘
          map-codomain-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( k)
        ( pr1 ·l
          coherence-square-left-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( pr1 ·l
          coherence-square-right-map-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( pr1)
        ( htpy-cocone-map-pr1-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( A)
        ( 2)
        ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( θ)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))))
```

### The projection of the three-sheeted cover reflects zero on third cohomology

```agda
module _
  {l : Level} (A : Ab l)
  (let
    f =
      left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    g =
      right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    k =
      pr1 ∘
      map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    ξ =
      loop-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-pants-graph))
  (β : type-cohomology-Ab total-space-three-sheeted-cover-pants-graph A 1)
  (b :
    type-cohomology-Ab
      ( codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( A)
      ( 2))
  (θ : type-cohomology-Ab 𝕊¹ A 1)
  (let x = λ i → map-restriction-loop-cohomology-Ab A (ξ i) β)
  ( γ :
    difference-map-cohomology-Ab f g A 2
      ( map-right-summand-cohomology-Ab-product-𝕊¹
        ( total-space-three-sheeted-cover-pants-graph)
        ( A)
        ( 1)
        ( β))
      ( b) ＝
    map-precomp-cohomology-Ab k A 2
      ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
        ( θ)
        ( zero-Ab (cohomology-Ab 𝕊¹ A 1))))
  where

  abstract
    is-zero-multiple-three-eq-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      multiple-Ab (cohomology-Ab 𝕊¹ A 1) 3 θ ＝ zero-Ab (cohomology-Ab 𝕊¹ A 1)
    is-zero-multiple-three-eq-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      ( eq-ev-eq-coefficients-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( var-zero-integer-linear-expression)
        ( add-integer-linear-expression
          ( add-integer-linear-expression
            ( add-integer-linear-expression
              ( add-integer-linear-expression
                ( var-zero-integer-linear-expression)
                ( zero-integer-linear-expression))
              ( zero-integer-linear-expression))
            ( zero-integer-linear-expression))
          ( zero-integer-linear-expression))
        ( refl)
        ( multiple-Ab (cohomology-Ab 𝕊¹ A 1) 3 θ ∷ empty-tuple)) ∙
      ( ap-binary
        ( add-Ab (cohomology-Ab 𝕊¹ A 1))
        ( ap-binary
          ( add-Ab (cohomology-Ab 𝕊¹ A 1))
          ( ap-binary
            ( add-Ab (cohomology-Ab 𝕊¹ A 1))
            ( ap-binary
              ( add-Ab (cohomology-Ab 𝕊¹ A 1))
              ( is-injective-map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
                ( ( inv
                    ( compute-third-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                      ( A)
                      ( θ))) ∙
                  ( ap (map-precomp-cohomology-Ab (inl ∘ inr) A 2) (inv γ)) ∙
                  ( compute-third-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                    ( A)
                    ( β)
                    ( b))))
              ( H
                ( inr ∘ inl)
                ( is-zero-fourth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                  ( A)
                  ( θ))
                ( compute-fourth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                  ( A)
                  ( β)
                  ( b))))
            ( H
              ( inl ∘ inl ∘ inl)
              ( is-zero-first-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                ( A)
                ( θ))
              ( compute-first-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                ( A)
                ( β)
                ( b))))
          ( H
            ( inl ∘ inl ∘ inr)
            ( is-zero-second-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( A)
              ( θ))
            ( compute-second-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( A)
              ( β)
              ( b))))
        ( H
          ( inr ∘ inr)
          ( is-zero-fifth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
            ( A)
            ( θ))
          ( compute-fifth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
            ( A)
            ( β)
            ( b)))) ∙
      ( is-zero-sum-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( x))
      where
      H :
        ( j :
          𝕊¹ × 𝕊¹ →
          spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        {t : type-cohomology-Ab 𝕊¹ A 1} →
        map-precomp-cohomology-Ab j A 2
          ( map-precomp-cohomology-Ab k A 2
            ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
              ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
              ( θ)
              ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))) ＝
        zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2) →
        map-precomp-cohomology-Ab j A 2
          ( difference-map-cohomology-Ab f g A 2
            ( map-right-summand-cohomology-Ab-product-𝕊¹
              ( total-space-three-sheeted-cover-pants-graph)
              ( A)
              ( 1)
              ( β))
            ( b)) ＝
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 t →
        zero-Ab (cohomology-Ab 𝕊¹ A 1) ＝ t
      H j α δ =
        is-injective-map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1
          ( ( preserves-zero-hom-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
              ( hom-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)) ∙
            ( inv α) ∙
            ( ap (map-precomp-cohomology-Ab j A 2) (inv γ)) ∙
            ( δ))

module _
  {l : Level} (A : Ab l)
  (H : is-equiv (multiple-Ab (cohomology-Ab 𝕊¹ A 1) 3))
  (let
    f =
      left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    g =
      right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    k =
      pr1 ∘
      map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  where

  abstract
    is-zero-is-zero-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      (θ : type-cohomology-Ab 𝕊¹ A 1) →
      map-precomp-cohomology-Ab
        ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
        ( A)
        ( 3)
        ( map-presentation-third-cohomology-Ab-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( int-ℕ 4)
          ( A)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( θ)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))) ＝
      zero-Ab
        ( cohomology-Ab
          ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( 3)) →
      θ ＝ zero-Ab (cohomology-Ab 𝕊¹ A 1)
    is-zero-is-zero-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
      θ α =
      apply-universal-property-trunc-Prop
        ( exists-difference-is-zero-connecting-map-cohomology-Ab f g
          ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( 2)
          ( map-precomp-cohomology-Ab k A 2
            ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
              ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
              ( θ)
              ( zero-Ab (cohomology-Ab 𝕊¹ A 1))))
          ( ( inv
              ( compute-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                ( A)
                ( θ))) ∙
            ( α)))
        ( Id-Prop
          ( set-cohomology-Ab 𝕊¹ A 1)
          ( θ)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1)))
        ( λ t →
          is-injective-is-equiv H
            ( ( is-zero-multiple-three-eq-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                ( A)
                ( pr2
                  ( map-inv-equiv
                    ( equiv-cohomology-Ab-product-𝕊¹
                      ( total-space-three-sheeted-cover-pants-graph)
                      ( A)
                      ( 1))
                    ( pr1 t)))
                ( pr1 (pr2 t))
                ( θ)
                ( ( ap
                    ( λ z →
                      difference-map-cohomology-Ab f g A 2 z (pr1 (pr2 t)))
                    ( is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr
                      ( total-space-three-sheeted-cover-pants-graph)
                      ( A)
                      ( 1)
                      ( is-contr-cohomology-Ab-succ-succ-total-space-three-sheeted-cover-pants-graph
                        ( A)
                        ( 0))
                      ( pr1 t))) ∙
                  ( pr2 (pr2 t)))) ∙
              ( inv (multiple-zero-Ab (cohomology-Ab 𝕊¹ A 1) 3))))

    is-zero-is-zero-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      (e : type-cohomology-Ab finite-Seifert-type-2-3-4 A 3) →
      map-precomp-cohomology-Ab
        ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
        ( A)
        ( 3)
        ( e) ＝
      zero-Ab
        ( cohomology-Ab
          ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( 3)) →
      e ＝ zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 3)
    is-zero-is-zero-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
      e α =
      apply-universal-property-trunc-Prop
        ( is-surjective-map-third-cohomology-Ab-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( int-ℕ 4)
          ( A)
          ( e))
        ( Id-Prop
          ( set-cohomology-Ab finite-Seifert-type-2-3-4 A 3)
          ( e)
          ( zero-Ab (cohomology-Ab finite-Seifert-type-2-3-4 A 3)))
        ( λ (θ , q) →
          ( inv q) ∙
          ( ap
            ( map-third-cohomology-Ab-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 3)
              ( int-ℕ 4)
              ( A))
            ( is-zero-is-zero-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( θ)
              ( ( ap
                  ( map-precomp-cohomology-Ab pr1 A 3)
                  ( ( inv
                      ( compute-second-torus-map-third-cohomology-Ab-finite-Seifert-type
                        ( int-ℕ 2)
                        ( int-ℕ 3)
                        ( int-ℕ 4)
                        ( A)
                        ( θ))) ∙
                    ( q))) ∙
                ( α)))) ∙
          ( preserves-zero-hom-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( cohomology-Ab finite-Seifert-type-2-3-4 A 3)
            ( hom-third-cohomology-Ab-finite-Seifert-type
              ( int-ℕ 2)
              ( int-ℕ 3)
              ( int-ℕ 4)
              ( A))))
```

### Cohomology classes of the five tori with equal restrictions are equal

```agda
module _
  {l : Level} (A : Ab l) (n : ℕ)
  ( c c' :
    type-cohomology-Ab
      ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( A)
      ( n))
  ( α-first :
    map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A n c ＝
    map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A n c')
  ( α-second :
    map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A n c ＝
    map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A n c')
  ( α-third :
    map-precomp-cohomology-Ab (inl ∘ inr) A n c ＝
    map-precomp-cohomology-Ab (inl ∘ inr) A n c')
  ( α-fourth :
    map-precomp-cohomology-Ab (inr ∘ inl) A n c ＝
    map-precomp-cohomology-Ab (inr ∘ inl) A n c')
  ( α-fifth :
    map-precomp-cohomology-Ab (inr ∘ inr) A n c ＝
    map-precomp-cohomology-Ab (inr ∘ inr) A n c')
  where

  abstract
    eq-cohomology-Ab-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      c ＝ c'
    eq-cohomology-Ab-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      eq-cohomology-Ab-coproduct
        ( ((𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹)) + (𝕊¹ × 𝕊¹))
        ( (𝕊¹ × 𝕊¹) + (𝕊¹ × 𝕊¹))
        ( A)
        ( n)
        ( c)
        ( c')
        ( eq-cohomology-Ab-coproduct-three (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) A n
          ( map-precomp-cohomology-Ab inl A n c)
          ( map-precomp-cohomology-Ab inl A n c')
          ( ( inv
              ( preserves-comp-map-precomp-cohomology-Ab
                ( inl)
                ( inl ∘ inl)
                ( A)
                ( n)
                ( c))) ∙
            ( α-first) ∙
            ( preserves-comp-map-precomp-cohomology-Ab inl (inl ∘ inl) A n c'))
          ( ( inv
              ( preserves-comp-map-precomp-cohomology-Ab
                ( inl)
                ( inl ∘ inr)
                ( A)
                ( n)
                ( c))) ∙
            ( α-second) ∙
            ( preserves-comp-map-precomp-cohomology-Ab inl (inl ∘ inr) A n c'))
          ( ( inv (preserves-comp-map-precomp-cohomology-Ab inl inr A n c)) ∙
            ( α-third) ∙
            ( preserves-comp-map-precomp-cohomology-Ab inl inr A n c')))
        ( eq-cohomology-Ab-coproduct (𝕊¹ × 𝕊¹) (𝕊¹ × 𝕊¹) A n
          ( map-precomp-cohomology-Ab inr A n c)
          ( map-precomp-cohomology-Ab inr A n c')
          ( ( inv (preserves-comp-map-precomp-cohomology-Ab inr inl A n c)) ∙
            ( α-fourth) ∙
            ( preserves-comp-map-precomp-cohomology-Ab inr inl A n c'))
          ( ( inv (preserves-comp-map-precomp-cohomology-Ab inr inr A n c)) ∙
            ( α-fifth) ∙
            ( preserves-comp-map-precomp-cohomology-Ab inr inr A n c')))
```

### Classes of the five tori as sums of classes of `M(2,3,4)` and differences

Consider a class `w` in the second cohomology group of the five tori that
restricts to the classes determined by `a₁ , … , a₅`, and consider `θ` such that
`3θ ＝ a₁ + a₂ + a₃ + a₄ + a₅`. Then `w` is the sum of the restriction of the
class determined by `θ` on the second torus of `M(2,3,4)` and a difference.

```agda
module _
  {l : Level} (A : Ab l) (a₁ a₂ a₄ a₅ : type-cohomology-Ab 𝕊¹ A 1)
  where

  restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
    index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles →
    type-cohomology-Ab 𝕊¹ A 1
  restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
    ( inl (inl _)) =
    neg-Ab (cohomology-Ab 𝕊¹ A 1) a₁
  restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
    ( inl (inr _)) =
    a₅
  restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
    ( inr (inl _)) =
    neg-Ab (cohomology-Ab 𝕊¹ A 1) a₂
  restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
    ( inr (inr _)) =
    add-Ab (cohomology-Ab 𝕊¹ A 1) (add-Ab (cohomology-Ab 𝕊¹ A 1) a₄ a₁) a₂

module _
  {l : Level} (A : Ab l)
  (let
    f =
      left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    g =
      right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    k =
      pr1 ∘
      map-spanning-type-equiv-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    ξ =
      loop-bouquet-structure
        ( bouquet-structure-total-space-three-sheeted-cover-pants-graph))
  ( w :
    type-cohomology-Ab
      ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( A)
      ( 2))
  (a₁ a₂ a₃ a₄ a₅ : type-cohomology-Ab 𝕊¹ A 1)
  ( α-first :
    map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₁ ＝
    map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A 2 w)
  ( α-second :
    map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₂ ＝
    map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A 2 w)
  ( α-third :
    map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₃ ＝
    map-precomp-cohomology-Ab (inl ∘ inr) A 2 w)
  ( α-fourth :
    map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₄ ＝
    map-precomp-cohomology-Ab (inr ∘ inl) A 2 w)
  ( α-fifth :
    map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₅ ＝
    map-precomp-cohomology-Ab (inr ∘ inr) A 2 w)
  (θ : type-cohomology-Ab 𝕊¹ A 1)
  ( τ :
    multiple-Ab (cohomology-Ab 𝕊¹ A 1) 3 θ ＝
    ( add-Ab
      ( cohomology-Ab 𝕊¹ A 1)
      ( add-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( add-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( add-Ab (cohomology-Ab 𝕊¹ A 1) a₁ a₂)
          ( a₃))
        ( a₄))
      ( a₅)))
  (β : type-cohomology-Ab total-space-three-sheeted-cover-pants-graph A 1)
  ( ρ :
    ( i : index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles) →
    map-restriction-loop-cohomology-Ab A (ξ i) β ＝
    restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
      A a₁ a₂ a₄ a₅ i)
  where

  abstract
    eq-add-map-precomp-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      w ＝
      ( add-Ab
        ( cohomology-Ab
          ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( 2))
        ( map-precomp-cohomology-Ab k A 2
          ( map-inv-coordinates-second-cohomology-Ab-coproduct-three-torus A
      ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
      ( θ)
      ( zero-Ab (cohomology-Ab 𝕊¹ A 1))))
        ( difference-map-cohomology-Ab f g A 2
          ( map-right-summand-cohomology-Ab-product-𝕊¹
      ( total-space-three-sheeted-cover-pants-graph)
      ( A)
      ( 1)
      ( β))
          ( zero-Ab
            ( cohomology-Ab
              ( codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 2)))))
    eq-add-map-precomp-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      eq-cohomology-Ab-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( 2)
        ( w)
        ( _)
        ( H
          ( inl ∘ inl ∘ inl)
          ( α-first)
          ( inv (neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) a₁))
          ( is-zero-first-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
            ( A)
            ( θ))
          ( ( compute-first-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( A)
              ( β)
              ( _)) ∙
            ( ap
              ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
                first-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                  ( A))
              ( eq-htpy ρ))))
        ( H
          ( inl ∘ inl ∘ inr)
          ( α-second)
          ( inv (neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) a₂))
          ( is-zero-second-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
            ( A)
            ( θ))
          ( ( compute-second-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( A)
              ( β)
              ( _)) ∙
            ( ap
              ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
                second-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                  ( A))
              ( eq-htpy ρ))))
        ( ( inv α-third) ∙
          ( ap
            ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
            ( ( eq-ev-eq-coefficients-integer-linear-expression
                ( cohomology-Ab 𝕊¹ A 1)
                ( var-two-integer-linear-expression)
                ( add-integer-linear-expression
                  ( add-integer-linear-expression
                    ( add-integer-linear-expression
                      ( add-integer-linear-expression
                        ( add-integer-linear-expression
                          ( var-zero-integer-linear-expression)
                          ( var-one-integer-linear-expression))
                        ( var-two-integer-linear-expression))
                      ( var-three-integer-linear-expression))
                    ( var-four-integer-linear-expression))
                  ( neg-integer-linear-expression
                    ( add-integer-linear-expression
                      ( add-integer-linear-expression
                        ( add-integer-linear-expression
                          ( var-three-integer-linear-expression)
                          ( var-zero-integer-linear-expression))
                        ( var-one-integer-linear-expression))
                      ( var-four-integer-linear-expression))))
                ( refl)
                ( a₁ ∷ a₂ ∷ a₃ ∷ a₄ ∷ a₅ ∷ empty-tuple)) ∙
              ( ap
                ( λ z →
                  add-Ab
                    ( cohomology-Ab 𝕊¹ A 1)
                    ( z)
                    ( third-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                      ( A)
                      ( restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                        A a₁ a₂ a₄ a₅)))
                ( inv τ)))) ∙
          ( preserves-add-hom-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
            ( hom-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)) ∙
          ( inv
            ( ( preserves-add-hom-Ab
                ( cohomology-Ab
                  ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                  ( A)
                  ( 2))
                ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
                ( hom-precomp-cohomology-Ab (inl ∘ inr) A 2)) ∙
              ( ap-binary
                ( add-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2))
                ( compute-third-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                  ( A)
                  ( θ))
                ( ( compute-third-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                    ( A)
                    ( β)
                    ( _)) ∙
                  ( ap
                    ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
                      third-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                        ( A))
                    ( eq-htpy ρ)))))))
        ( H
          ( inr ∘ inl)
          ( α-fourth)
          ( eq-ev-eq-coefficients-integer-linear-expression
            ( cohomology-Ab 𝕊¹ A 1)
            ( var-two-integer-linear-expression)
            ( neg-integer-linear-expression
              ( add-integer-linear-expression
                ( neg-integer-linear-expression
                  ( add-integer-linear-expression
                    ( add-integer-linear-expression
                      ( var-two-integer-linear-expression)
                      ( var-zero-integer-linear-expression))
                    ( var-one-integer-linear-expression)))
                ( add-integer-linear-expression
                  ( neg-integer-linear-expression
                    ( neg-integer-linear-expression
                      ( var-one-integer-linear-expression)))
                  ( neg-integer-linear-expression
                    ( neg-integer-linear-expression
                      ( var-zero-integer-linear-expression))))))
            ( refl)
            ( a₁ ∷ a₂ ∷ a₄ ∷ empty-tuple))
          ( is-zero-fourth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
            ( A)
            ( θ))
          ( ( compute-fourth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( A)
              ( β)
              ( _)) ∙
            ( ap
              ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
                fourth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                  ( A))
              ( eq-htpy ρ))))
        ( H
          ( inr ∘ inr)
          ( α-fifth)
          ( inv (neg-neg-Ab (cohomology-Ab 𝕊¹ A 1) a₅))
          ( is-zero-fifth-torus-map-precomp-map-spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
            ( A)
            ( θ))
          ( ( compute-fifth-torus-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( A)
              ( β)
              ( _)) ∙
            ( ap
              ( map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 ∘
                fifth-coordinate-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                  ( A))
              ( eq-htpy ρ))))
      where
      H :
        ( j :
          𝕊¹ × 𝕊¹ →
          spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        {a t : type-cohomology-Ab 𝕊¹ A 1}
        { u v :
          type-cohomology-Ab
            ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
            ( A)
            ( 2)} →
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a ＝
        map-precomp-cohomology-Ab j A 2 w →
        a ＝ t →
        map-precomp-cohomology-Ab j A 2 u ＝
        zero-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2) →
        map-precomp-cohomology-Ab j A 2 v ＝
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 t →
        map-precomp-cohomology-Ab j A 2 w ＝
        map-precomp-cohomology-Ab j A 2
          ( add-Ab
            ( cohomology-Ab
              ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 2))
            ( u)
            ( v))
      H j α ε δ δ' =
        ( inv α) ∙
        ( ap (map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1) ε) ∙
        ( inv
          ( ( preserves-add-hom-Ab
              ( cohomology-Ab
                ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( A)
                ( 2))
              ( cohomology-Ab (𝕊¹ × 𝕊¹) A 2)
              ( hom-precomp-cohomology-Ab j A 2)) ∙
            ( ap-binary (add-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2)) δ δ') ∙
            ( left-unit-law-add-Ab (cohomology-Ab (𝕊¹ × 𝕊¹) A 2) _)))

    eq-connecting-map-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      map-precomp-cohomology-Ab
        ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
        ( A)
        ( 3)
        ( map-presentation-third-cohomology-Ab-finite-Seifert-type
          ( int-ℕ 2)
          ( int-ℕ 3)
          ( int-ℕ 4)
          ( A)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))
          ( θ)
          ( zero-Ab (cohomology-Ab 𝕊¹ A 1))) ＝
      connecting-map-cohomology-Ab f g
        ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( A)
        ( 2)
        ( w)
    eq-connecting-map-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
      ( compute-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        ( A)
        ( θ)) ∙
      ( inv
        ( ( ap
            ( connecting-map-cohomology-Ab f g
                ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( A)
                ( 2))
            ( eq-add-map-precomp-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)) ∙
          ( preserves-add-hom-Ab
            ( cohomology-Ab
              ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 2))
            ( cohomology-Ab
              ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 3))
            ( hom-connecting-cohomology-Ab f g
              ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 2))) ∙
          ( ap
            ( add-Ab
              ( cohomology-Ab
                ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
                ( A)
                ( 3))
              ( _))
            ( is-zero-connecting-map-difference-map-cohomology-Ab f g
              ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 2)
              ( _)
              ( _))) ∙
          ( right-unit-law-add-Ab
            ( cohomology-Ab
              ( total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 3))
            ( _))))
```

### The projection of the three-sheeted cover induces a surjective map on third cohomology

```agda
module _
  {l : Level} (A : Ab l)
  (H : is-equiv (multiple-Ab (cohomology-Ab 𝕊¹ A 1) 3))
  (let
    f =
      left-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  (let
    g =
      right-map-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
  where

  module _
    ( w :
      type-cohomology-Ab
        ( spanning-type-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
        ( A)
        ( 2))
    where

    abstract
      exists-eq-connecting-map-map-precomp-pr1-third-cohomology-Ab-eq-coordinates-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
        (a₁ a₂ a₃ a₄ a₅ : type-cohomology-Ab 𝕊¹ A 1) →
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₁ ＝
        map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A 2 w →
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₂ ＝
        map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A 2 w →
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₃ ＝
        map-precomp-cohomology-Ab (inl ∘ inr) A 2 w →
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₄ ＝
        map-precomp-cohomology-Ab (inr ∘ inl) A 2 w →
        map-right-summand-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1 a₅ ＝
        map-precomp-cohomology-Ab (inr ∘ inr) A 2 w →
        type-trunc-Prop
          ( fiber
            ( map-precomp-cohomology-Ab
              ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
              ( A)
              ( 3))
            ( connecting-map-cohomology-Ab f g
              ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 2)
              ( w)))
      exists-eq-connecting-map-map-precomp-pr1-third-cohomology-Ab-eq-coordinates-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
        a₁ a₂ a₃ a₄ a₅ α₁ α₂ α₃ α₄ α₅ =
        map-trunc-Prop
          ( λ u →
            ( map-third-cohomology-Ab-finite-Seifert-type
                ( int-ℕ 2)
                ( int-ℕ 3)
                ( int-ℕ 4)
                ( A)
                ( θ)) ,
            ( ( ap
                ( map-precomp-cohomology-Ab pr1 A 3)
                ( compute-second-torus-map-third-cohomology-Ab-finite-Seifert-type
                  ( int-ℕ 2)
                  ( int-ℕ 3)
                  ( int-ℕ 4)
                  ( A)
                  ( θ))) ∙
              ( eq-connecting-map-map-precomp-pr1-map-presentation-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
                A w a₁ a₂ a₃ a₄ a₅ α₁ α₂ α₃ α₄ α₅ θ τ (pr1 u) (pr2 u))))
          ( exists-class-eq-map-restriction-loop-cohomology-Ab-bouquet-structure
            ( bouquet-structure-total-space-three-sheeted-cover-pants-graph)
            ( up-bouquet-structure-total-space-three-sheeted-cover-pants-graph)
            ( A)
            ( restriction-loops-coordinates-difference-map-cohomology-Ab-two-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              A a₁ a₂ a₄ a₅)
            ( is-finite-index-loop-total-space-three-sheeted-cover-bouquet-of-two-circles))
        where
        θ : type-cohomology-Ab 𝕊¹ A 1
        θ =
          map-inv-is-equiv H
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( add-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab
                  ( cohomology-Ab 𝕊¹ A 1)
                  ( add-Ab (cohomology-Ab 𝕊¹ A 1) a₁ a₂)
                  ( a₃))
                ( a₄))
              ( a₅))
        τ :
          multiple-Ab (cohomology-Ab 𝕊¹ A 1) 3 θ ＝
          ( add-Ab
            ( cohomology-Ab 𝕊¹ A 1)
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( add-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab (cohomology-Ab 𝕊¹ A 1) a₁ a₂)
                ( a₃))
              ( a₄))
            ( a₅))
        τ =
          is-section-map-inv-is-equiv H
            ( add-Ab
              ( cohomology-Ab 𝕊¹ A 1)
              ( add-Ab
                ( cohomology-Ab 𝕊¹ A 1)
                ( add-Ab
                  ( cohomology-Ab 𝕊¹ A 1)
                  ( add-Ab (cohomology-Ab 𝕊¹ A 1) a₁ a₂)
                  ( a₃))
                ( a₄))
              ( a₅))

      exists-eq-connecting-map-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
        type-trunc-Prop
          ( fiber
            ( map-precomp-cohomology-Ab
              ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
              ( A)
              ( 3))
            ( connecting-map-cohomology-Ab f g
              ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
              ( A)
              ( 2)
              ( w)))
      exists-eq-connecting-map-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 =
        exists-eq-connecting-map-map-precomp-pr1-third-cohomology-Ab-eq-coordinates-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( pr2
            ( map-inv-equiv
              ( equiv-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A 2 w)))
          ( pr2
            ( map-inv-equiv
              ( equiv-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A 2 w)))
          ( pr2
            ( map-inv-equiv
              ( equiv-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( map-precomp-cohomology-Ab (inl ∘ inr) A 2 w)))
          ( pr2
            ( map-inv-equiv
              ( equiv-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( map-precomp-cohomology-Ab (inr ∘ inl) A 2 w)))
          ( pr2
            ( map-inv-equiv
              ( equiv-cohomology-Ab-product-𝕊¹ 𝕊¹ A 1)
              ( map-precomp-cohomology-Ab (inr ∘ inr) A 2 w)))
          ( is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr
            ( 𝕊¹)
            ( A)
            ( 1)
              ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A 0)
              ( map-precomp-cohomology-Ab (inl ∘ inl ∘ inl) A 2 w))
          ( is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr
            ( 𝕊¹)
            ( A)
            ( 1)
              ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A 0)
              ( map-precomp-cohomology-Ab (inl ∘ inl ∘ inr) A 2 w))
          ( is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr
            ( 𝕊¹)
            ( A)
            ( 1)
              ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A 0)
              ( map-precomp-cohomology-Ab (inl ∘ inr) A 2 w))
          ( is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr
            ( 𝕊¹)
            ( A)
            ( 1)
              ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A 0)
              ( map-precomp-cohomology-Ab (inr ∘ inl) A 2 w))
          ( is-section-map-right-summand-cohomology-Ab-product-𝕊¹-is-contr
            ( 𝕊¹)
            ( A)
            ( 1)
              ( is-contr-cohomology-Ab-succ-succ-𝕊¹ A 0)
              ( map-precomp-cohomology-Ab (inr ∘ inr) A 2 w))

  abstract
    is-surjective-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4 :
      is-surjective
        ( map-precomp-cohomology-Ab
          ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
          ( A)
          ( 3))
    is-surjective-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
      e =
      apply-universal-property-trunc-Prop
        ( exists-class-is-zero-restriction-cohomology-Ab f g
          ( cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( up-cocone-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4)
          ( A)
          ( 2)
          ( e)
          ( eq-is-contr
            ( is-contr-cohomology-Ab-succ-succ-succ-product-total-space-three-sheeted-cover-pants-graph-𝕊¹
              ( A)
              ( 0)))
          ( eq-is-contr
            ( is-contr-cohomology-Ab-succ-succ-codomain-span-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( A)
              ( 1))))
        ( trunc-Prop
          ( fiber
            ( map-precomp-cohomology-Ab
              ( pr1 {B = three-sheeted-cover-finite-Seifert-type-2-3-4})
              ( A)
              ( 3))
            ( e)))
        ( λ u →
          map-trunc-Prop
            ( λ v → (pr1 v , pr2 v ∙ pr2 u))
            ( exists-eq-connecting-map-map-precomp-pr1-third-cohomology-Ab-total-space-three-sheeted-cover-finite-Seifert-type-2-3-4
              ( pr1 u)))
```
