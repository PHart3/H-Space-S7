# Bouquets of circles

```agda
module synthetic-homotopy-theory.bouquets-of-circles where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.dependent-universal-property-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.decidable-equality
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.dependent-universal-property-equivalences
open import foundation.equality-dependent-function-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.fundamental-theorem-of-identity-types
open import foundation.homotopies
open import foundation.homotopy-induction
open import foundation.identity-types
open import foundation.precomposition-dependent-functions
open import foundation.propositions
open import foundation.raising-universe-levels
open import foundation.raising-universe-levels-unit-type
open import foundation.sets
open import foundation.span-diagrams
open import foundation.subuniverse-of-truncated-types
open import foundation.torsorial-type-families
open import foundation.transport-along-identifications
open import foundation.truncation-levels
open import foundation.type-arithmetic-coproduct-types
open import foundation.type-arithmetic-dependent-pair-types
open import foundation.unit-type
open import foundation.universal-property-contractible-types
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import group-theory.reduced-words

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.descent-data-pushouts
open import synthetic-homotopy-theory.descent-pushouts
open import synthetic-homotopy-theory.flattening-lemma-pushouts
open import synthetic-homotopy-theory.suspensions-of-types
```

</details>

## Idea

The {{#concept "bouquet of circles" Agda=bouquet-of-circles}} indexed by a type
`A` is the [suspension](synthetic-homotopy-theory.suspensions-of-types.md) of
`A + 1`. It has a base point, the north pole, and a loop at the base point for
every element `a : A`, obtained by concatenating the meridian of `a` with the
inverse of the meridian of the added point.

If `A` has [decidable equality](foundation.decidable-equality.md), then the
bouquet of circles indexed by `A` is a [1-type](foundation-core.1-types.md)
{{#cite KA18}}. To prove this, we define a family of
[sets](foundation-core.sets.md) over the bouquet whose fibers over the poles
are the type of [reduced words](group-theory.reduced-words.md) over `A`. The
transport along the loop of `a` is left multiplication by the generator `a`.
The total space of this family is the Cayley graph of the free group on `A`,
which is a tree: every nonempty reduced word is joined by exactly one edge to
a shorter word. Hence the total space is
[contractible](foundation-core.contractible-types.md), so the identity types of
the bouquet at its base point are the fibers of the family.

## Definitions

### Bouquets of circles

```agda
module _
  {l : Level} (A : UU l)
  where

  bouquet-of-circles : UU l
  bouquet-of-circles = suspension (A + unit)

  base-bouquet-of-circles : bouquet-of-circles
  base-bouquet-of-circles = north-suspension

  loop-bouquet-of-circles :
    A → base-bouquet-of-circles ＝ base-bouquet-of-circles
  loop-bouquet-of-circles a =
    meridian-suspension (inl a) ∙ inv (meridian-suspension (inr star))
```

### The family of reduced words over a bouquet of circles

Multiplication by the generator `a` sends a word `w` that does not start with
the inverse of `a` to the word obtained by prepending `a`, and a word obtained
by prepending the inverse of `a` to a word `w` to the word `w`.

```agda
module _
  {l : Level} {A : UU l} (d : has-decidable-equality A)
  where

  left-map-span-mul-generator-reduced-word :
    (a : A) →
    reduced-word-not-starting-with A (inr a) +
    reduced-word-not-starting-with A (inl a) →
    reduced-word A
  left-map-span-mul-generator-reduced-word a =
    map-decomposition-reduced-word A (inr a)

  right-map-span-mul-generator-reduced-word :
    (a : A) →
    reduced-word-not-starting-with A (inr a) +
    reduced-word-not-starting-with A (inl a) →
    reduced-word A
  right-map-span-mul-generator-reduced-word a =
    map-decomposition-reduced-word A (inl a) ∘ map-commutative-coproduct

  equiv-mul-generator-reduced-word : A → reduced-word A ≃ reduced-word A
  equiv-mul-generator-reduced-word a =
    ( ( equiv-decomposition-reduced-word d (inl a)) ∘e
      ( commutative-coproduct)) ∘e
    ( inv-equiv (equiv-decomposition-reduced-word d (inr a)))

  mul-generator-reduced-word : A → reduced-word A → reduced-word A
  mul-generator-reduced-word a = map-equiv (equiv-mul-generator-reduced-word a)

  compute-mul-generator-reduced-word :
    (a : A) →
    mul-generator-reduced-word a ∘ left-map-span-mul-generator-reduced-word a ~
    right-map-span-mul-generator-reduced-word a
  compute-mul-generator-reduced-word a t =
    ap
      ( right-map-span-mul-generator-reduced-word a)
      ( is-retraction-map-inv-equiv
        ( equiv-decomposition-reduced-word d (inr a))
        ( t))

  equiv-descent-data-reduced-word-bouquet-of-circles :
    A + unit → reduced-word A ≃ reduced-word A
  equiv-descent-data-reduced-word-bouquet-of-circles (inl a) =
    equiv-mul-generator-reduced-word a
  equiv-descent-data-reduced-word-bouquet-of-circles (inr star) = id-equiv

  descent-data-reduced-word-bouquet-of-circles :
    descent-data-pushout
      ( make-span-diagram (terminal-map (A + unit)) (terminal-map (A + unit)))
      ( l)
      ( l)
  pr1 descent-data-reduced-word-bouquet-of-circles _ = reduced-word A
  pr1 (pr2 descent-data-reduced-word-bouquet-of-circles) _ = reduced-word A
  pr2 (pr2 descent-data-reduced-word-bouquet-of-circles) =
    equiv-descent-data-reduced-word-bouquet-of-circles

  family-reduced-word-bouquet-of-circles : bouquet-of-circles A → UU l
  family-reduced-word-bouquet-of-circles =
    family-cocone-descent-data-pushout
      ( up-suspension' (A + unit))
      ( descent-data-reduced-word-bouquet-of-circles)

  compute-north-family-reduced-word-bouquet-of-circles :
    family-reduced-word-bouquet-of-circles north-suspension ≃ reduced-word A
  compute-north-family-reduced-word-bouquet-of-circles =
    compute-left-family-cocone-descent-data-pushout
      ( up-suspension' (A + unit))
      ( descent-data-reduced-word-bouquet-of-circles)
      ( star)

  compute-south-family-reduced-word-bouquet-of-circles :
    family-reduced-word-bouquet-of-circles south-suspension ≃ reduced-word A
  compute-south-family-reduced-word-bouquet-of-circles =
    compute-right-family-cocone-descent-data-pushout
      ( up-suspension' (A + unit))
      ( descent-data-reduced-word-bouquet-of-circles)
      ( star)
```

## Properties

### The family of reduced words is a family of sets

```agda
  abstract
    is-set-family-reduced-word-bouquet-of-circles :
      (x : bouquet-of-circles A) →
      is-set (family-reduced-word-bouquet-of-circles x)
    is-set-family-reduced-word-bouquet-of-circles =
      dependent-cogap-suspension
        ( λ x → is-set (family-reduced-word-bouquet-of-circles x))
        ( ( is-set-equiv
            ( reduced-word A)
            ( compute-north-family-reduced-word-bouquet-of-circles)
            ( is-set-reduced-word d)) ,
          ( is-set-equiv
            ( reduced-word A)
            ( compute-south-family-reduced-word-bouquet-of-circles)
            ( is-set-reduced-word d)) ,
          ( λ x → eq-is-prop (is-property-is-trunc zero-𝕋 _)))
```

### Functions on reduced words that are invariant under multiplication by generators

A function `u` on reduced words equipped with identifications
`u w ＝ u (a w)` for every generator `a` and every reduced word `w` is
determined by its value at the empty word. Indeed, such a structure consists
of an identification between the values of `u` at `w` and at `x w` for every
letter `x` and every reduced word `w` that does not start with the inverse of
`x`. By induction on the length of words, this determines `u`.

```agda
module _
  {l1 l2 : Level} {A : UU l1} (Z : UU l2)
  where

  relation-letter-reduced-word : letter-reduced-word A → Z → Z → UU l2
  relation-letter-reduced-word (inl a) z z' = (z ＝ z')
  relation-letter-reduced-word (inr a) z z' = (z' ＝ z)

  refl-relation-letter-reduced-word :
    (x : letter-reduced-word A) (z : Z) → relation-letter-reduced-word x z z
  refl-relation-letter-reduced-word (inl a) z = refl
  refl-relation-letter-reduced-word (inr a) z = refl

  is-torsorial-relation-letter-reduced-word :
    (x : letter-reduced-word A) (z : Z) →
    is-torsorial (relation-letter-reduced-word x z)
  is-torsorial-relation-letter-reduced-word (inl a) z = is-torsorial-Id z
  is-torsorial-relation-letter-reduced-word (inr a) z = is-torsorial-Id' z

  tail-function-reduced-word-of-length :
    (k : ℕ) → (reduced-word-of-length A k → Z) →
    reduced-word-of-length A (succ-ℕ k) → Z
  tail-function-reduced-word-of-length k h w = h (pr1 (pr2 w))

  relation-function-reduced-word-of-length :
    (k : ℕ) (h' g : reduced-word-of-length A (succ-ℕ k) → Z) → UU (l1 ⊔ l2)
  relation-function-reduced-word-of-length k h' g =
    (w : reduced-word-of-length A (succ-ℕ k)) →
    relation-letter-reduced-word (pr1 w) (g w) (h' w)

  tree-function-reduced-word : UU (l1 ⊔ l2)
  tree-function-reduced-word =
    relational-structure-preserving-section-ℕ
      ( λ k → reduced-word-of-length A k → Z)
      ( tail-function-reduced-word-of-length)
      ( relation-function-reduced-word-of-length)

  ev-empty-tree-function-reduced-word : tree-function-reduced-word → Z
  ev-empty-tree-function-reduced-word h = pr1 h zero-ℕ raise-star

  abstract
    is-equiv-ev-empty-tree-function-reduced-word :
      is-equiv ev-empty-tree-function-reduced-word
    is-equiv-ev-empty-tree-function-reduced-word =
      is-equiv-comp
        ( λ (h : raise-unit l1 → Z) → h raise-star)
        ( λ h → pr1 h zero-ℕ)
        ( is-equiv-left-factor
          ( λ h → pr1 h zero-ℕ)
          ( relational-structure-preserving-section-point-ℕ
            ( λ k → reduced-word-of-length A k → Z)
            ( tail-function-reduced-word-of-length)
            ( relation-function-reduced-word-of-length)
            ( λ k h w → refl-relation-letter-reduced-word (pr1 w) (h w)))
          ( is-equiv-id)
          ( is-equiv-relational-structure-preserving-section-point-ℕ
            ( λ k → reduced-word-of-length A k → Z)
            ( tail-function-reduced-word-of-length)
            ( relation-function-reduced-word-of-length)
            ( λ k h w → refl-relation-letter-reduced-word (pr1 w) (h w))
            ( λ k g →
              is-torsorial-Eq-Π
                ( λ w →
                  is-torsorial-relation-letter-reduced-word (pr1 w) (g w)))))
        ( is-equiv-is-invertible
          ( λ z _ → z)
          ( refl-htpy)
          ( λ h → eq-htpy (λ where (map-raise star) → refl)))

module _
  {l1 l2 : Level} {A : UU l1} (d : has-decidable-equality A) (Z : UU l2)
  where

  invariant-function-reduced-word : UU (l1 ⊔ l2)
  invariant-function-reduced-word =
    Σ ( reduced-word A → Z)
      ( λ u →
        (a : A) (w : reduced-word A) →
        u w ＝ u (mul-generator-reduced-word d a w))

  span-invariant-function-reduced-word : (reduced-word A → Z) → UU (l1 ⊔ l2)
  span-invariant-function-reduced-word u =
    (a : A)
    (t :
      reduced-word-not-starting-with A (inr a) +
      reduced-word-not-starting-with A (inl a)) →
    u (left-map-span-mul-generator-reduced-word d a t) ＝
    u (right-map-span-mul-generator-reduced-word d a t)

  map-tree-span-invariant-function-reduced-word :
    (u : reduced-word A → Z) →
    span-invariant-function-reduced-word u →
    (k : ℕ) →
    relation-function-reduced-word-of-length Z k
      ( λ w → u (succ-ℕ k , w))
      ( λ w → u (k , pr1 (pr2 w)))
  map-tree-span-invariant-function-reduced-word u H k (inl a , w , ν) =
    H a (inl (k , w , ν))
  map-tree-span-invariant-function-reduced-word u H k (inr a , w , ν) =
    H a (inr (k , w , ν))

  map-inv-tree-span-invariant-function-reduced-word :
    (u : reduced-word A → Z) →
    ( (k : ℕ) →
      relation-function-reduced-word-of-length Z k
        ( λ w → u (succ-ℕ k , w))
        ( λ w → u (k , pr1 (pr2 w)))) →
    span-invariant-function-reduced-word u
  map-inv-tree-span-invariant-function-reduced-word u H a (inl (k , w , ν)) =
    H k (inl a , w , ν)
  map-inv-tree-span-invariant-function-reduced-word u H a (inr (k , w , ν)) =
    H k (inr a , w , ν)

  is-equiv-map-tree-span-invariant-function-reduced-word :
    (u : reduced-word A → Z) →
    is-equiv (map-tree-span-invariant-function-reduced-word u)
  is-equiv-map-tree-span-invariant-function-reduced-word u =
    is-equiv-is-invertible
      ( map-inv-tree-span-invariant-function-reduced-word u)
      ( λ H →
        eq-htpy
          ( λ k →
            eq-htpy
              ( λ where
                (inl a , w , ν) → refl
                (inr a , w , ν) → refl)))
      ( λ H →
        eq-htpy
          ( λ a →
            eq-htpy
              ( λ where
                (inl t) → refl
                (inr t) → refl)))

  tree-function-invariant-function-reduced-word :
    invariant-function-reduced-word → tree-function-reduced-word Z
  tree-function-invariant-function-reduced-word =
    map-Σ
      ( λ h →
        (k : ℕ) →
        relation-function-reduced-word-of-length Z k
          ( h (succ-ℕ k))
          ( tail-function-reduced-word-of-length Z k (h k)))
      ( ev-pair)
      ( λ u →
        ( map-tree-span-invariant-function-reduced-word u) ∘
        ( map-Π
          ( λ a →
            map-Π
              ( λ t →
                concat'
                  ( u (left-map-span-mul-generator-reduced-word d a t))
                  ( ap u (compute-mul-generator-reduced-word d a t))))) ∘
        ( map-Π
          ( λ a →
            precomp-Π
              ( left-map-span-mul-generator-reduced-word d a)
              ( λ w → u w ＝ u (mul-generator-reduced-word d a w)))))

  abstract
    is-equiv-tree-function-invariant-function-reduced-word :
      is-equiv tree-function-invariant-function-reduced-word
    is-equiv-tree-function-invariant-function-reduced-word =
      is-equiv-map-Σ
        ( λ h →
          (k : ℕ) →
          relation-function-reduced-word-of-length Z k
            ( h (succ-ℕ k))
            ( tail-function-reduced-word-of-length Z k (h k)))
        ( is-equiv-ev-pair)
        ( λ u →
          is-equiv-comp
            ( map-tree-span-invariant-function-reduced-word u)
            ( ( map-Π
                ( λ a →
                  map-Π
                    ( λ t →
                      concat'
                        ( u (left-map-span-mul-generator-reduced-word d a t))
                        ( ap u (compute-mul-generator-reduced-word d a t))))) ∘
              ( map-Π
                ( λ a →
                  precomp-Π
                    ( left-map-span-mul-generator-reduced-word d a)
                    ( λ w → u w ＝ u (mul-generator-reduced-word d a w)))))
            ( is-equiv-comp
              ( map-Π
                ( λ a →
                  map-Π
                    ( λ t →
                      concat'
                        ( u (left-map-span-mul-generator-reduced-word d a t))
                        ( ap u (compute-mul-generator-reduced-word d a t)))))
              ( map-Π
                ( λ a →
                  precomp-Π
                    ( left-map-span-mul-generator-reduced-word d a)
                    ( λ w → u w ＝ u (mul-generator-reduced-word d a w))))
              ( is-equiv-map-Π-is-fiberwise-equiv
                ( λ a →
                  is-equiv-precomp-Π-is-equiv
                    ( is-equiv-map-decomposition-reduced-word d (inr a))
                    ( λ w → u w ＝ u (mul-generator-reduced-word d a w))))
              ( is-equiv-map-Π-is-fiberwise-equiv
                ( λ a →
                  is-equiv-map-Π-is-fiberwise-equiv
                    ( λ t →
                      is-equiv-concat'
                        ( u (left-map-span-mul-generator-reduced-word d a t))
                        ( ap u (compute-mul-generator-reduced-word d a t))))))
            ( is-equiv-map-tree-span-invariant-function-reduced-word u))

  ev-empty-invariant-function-reduced-word :
    invariant-function-reduced-word → Z
  ev-empty-invariant-function-reduced-word u = pr1 u (empty-reduced-word A)

  abstract
    is-equiv-ev-empty-invariant-function-reduced-word :
      is-equiv ev-empty-invariant-function-reduced-word
    is-equiv-ev-empty-invariant-function-reduced-word =
      is-equiv-comp
        ( ev-empty-tree-function-reduced-word Z)
        ( tree-function-invariant-function-reduced-word)
        ( is-equiv-tree-function-invariant-function-reduced-word)
        ( is-equiv-ev-empty-tree-function-reduced-word Z)
```

### The total space of the family of reduced words is contractible

By the [flattening lemma](synthetic-homotopy-theory.flattening-lemma-pushouts.md),
a map out of the total space into a type `Z` consists of two functions `u` and
`v` on reduced words, a homotopy `u ~ v`, and identifications
`u w ＝ v (a w)` for every generator `a` and every reduced word `w`. Such
structures are functions on reduced words that are invariant under
multiplication by generators.

```agda
module _
  {l1 : Level} {A : UU l1} (d : has-decidable-equality A)
  where

  point-total-space-family-reduced-word-bouquet-of-circles :
    Σ (bouquet-of-circles A) (family-reduced-word-bouquet-of-circles d)
  point-total-space-family-reduced-word-bouquet-of-circles =
    horizontal-map-cocone-flattening-descent-data-pushout
      ( terminal-map (A + unit))
      ( terminal-map (A + unit))
      ( cocone-suspension (A + unit))
      ( descent-data-reduced-word-bouquet-of-circles d)
      ( family-reduced-word-bouquet-of-circles d)
      ( inv-equiv-family-cocone-descent-data-pushout
        ( up-suspension' (A + unit))
        ( descent-data-reduced-word-bouquet-of-circles d))
      ( star , empty-reduced-word A)

  module _
    {l2 : Level} (Z : UU l2)
    where

    extended-invariant-function-reduced-word : UU (l1 ⊔ l2)
    extended-invariant-function-reduced-word =
      Σ ( reduced-word A → Z)
        ( λ u →
          Σ ( reduced-word A → Z)
            ( λ v →
              ( u ~ v) ×
              ( (a : A) (w : reduced-word A) →
                u w ＝ v (mul-generator-reduced-word d a w))))

    extended-invariant-function-cocone-flattening-reduced-word :
      cocone
        ( vertical-map-span-flattening-descent-data-pushout
          ( descent-data-reduced-word-bouquet-of-circles d))
        ( horizontal-map-span-flattening-descent-data-pushout
          ( descent-data-reduced-word-bouquet-of-circles d))
        ( Z) →
      extended-invariant-function-reduced-word
    extended-invariant-function-cocone-flattening-reduced-word (u , v , K) =
      ( u ∘ pair star ,
        v ∘ pair star ,
        ( λ w → K (inr star , w)) ,
        ( λ a w → K (inl a , w)))

    coherence-cocone-flattening-extended-invariant-function-reduced-word :
      (x : extended-invariant-function-reduced-word)
      (s : Σ (A + unit) (λ _ → reduced-word A)) →
      pr1 x (pr2 s) ＝
      pr1
        ( pr2 x)
        ( map-equiv
          ( equiv-descent-data-reduced-word-bouquet-of-circles d (pr1 s))
          ( pr2 s))
    coherence-cocone-flattening-extended-invariant-function-reduced-word
      ( u , v , K₀ , K₁) (inl a , w) =
      K₁ a w
    coherence-cocone-flattening-extended-invariant-function-reduced-word
      ( u , v , K₀ , K₁) (inr star , w) =
      K₀ w

    cocone-flattening-extended-invariant-function-reduced-word :
      extended-invariant-function-reduced-word →
      cocone
        ( vertical-map-span-flattening-descent-data-pushout
          ( descent-data-reduced-word-bouquet-of-circles d))
        ( horizontal-map-span-flattening-descent-data-pushout
          ( descent-data-reduced-word-bouquet-of-circles d))
        ( Z)
    cocone-flattening-extended-invariant-function-reduced-word x =
      ( pr1 x ∘ pr2 ,
        pr1 (pr2 x) ∘ pr2 ,
        coherence-cocone-flattening-extended-invariant-function-reduced-word x)

    is-equiv-extended-invariant-function-cocone-flattening-reduced-word :
      is-equiv extended-invariant-function-cocone-flattening-reduced-word
    is-equiv-extended-invariant-function-cocone-flattening-reduced-word =
      is-equiv-is-invertible
        ( cocone-flattening-extended-invariant-function-reduced-word)
        ( refl-htpy)
        ( λ (u , v , K) →
          eq-pair-eq-fiber
            ( eq-pair-eq-fiber
              ( eq-htpy
                ( λ where
                  (inl a , w) → refl
                  (inr star , w) → refl))))

    extended-invariant-function-invariant-function-reduced-word :
      invariant-function-reduced-word d Z →
      extended-invariant-function-reduced-word
    extended-invariant-function-invariant-function-reduced-word (u , K) =
      ( u , u , refl-htpy , K)

    is-equiv-extended-invariant-function-invariant-function-reduced-word :
      is-equiv extended-invariant-function-invariant-function-reduced-word
    is-equiv-extended-invariant-function-invariant-function-reduced-word =
      is-equiv-comp
        ( λ (u , (v , K₀) , K₁) → (u , v , K₀ , K₁))
        ( tot
          ( λ u →
            map-inv-left-unit-law-Σ-is-contr
              { B =
                λ t →
                (a : A) (w : reduced-word A) →
                u w ＝ pr1 t (mul-generator-reduced-word d a w)}
              ( is-torsorial-htpy u)
              ( u , refl-htpy)))
        ( is-equiv-tot-is-fiberwise-equiv
          ( λ u →
            is-equiv-map-inv-left-unit-law-Σ-is-contr
              ( is-torsorial-htpy u)
              ( u , refl-htpy)))
        ( is-equiv-is-invertible
          ( λ (u , v , K₀ , K₁) → (u , (v , K₀) , K₁))
          ( refl-htpy)
          ( refl-htpy))

    ev-empty-extended-invariant-function-reduced-word :
      extended-invariant-function-reduced-word → Z
    ev-empty-extended-invariant-function-reduced-word x =
      pr1 x (empty-reduced-word A)

    is-equiv-ev-empty-extended-invariant-function-reduced-word :
      is-equiv ev-empty-extended-invariant-function-reduced-word
    is-equiv-ev-empty-extended-invariant-function-reduced-word =
      is-equiv-left-factor
        ( ev-empty-extended-invariant-function-reduced-word)
        ( extended-invariant-function-invariant-function-reduced-word)
        ( is-equiv-ev-empty-invariant-function-reduced-word d Z)
        ( is-equiv-extended-invariant-function-invariant-function-reduced-word)

    abstract
      is-equiv-ev-point-total-space-family-reduced-word-bouquet-of-circles :
        is-equiv
          ( ev-point'
            ( point-total-space-family-reduced-word-bouquet-of-circles)
            { Z})
      is-equiv-ev-point-total-space-family-reduced-word-bouquet-of-circles =
        is-equiv-comp
          ( ( ev-empty-extended-invariant-function-reduced-word) ∘
            ( extended-invariant-function-cocone-flattening-reduced-word))
          ( cocone-map
            ( vertical-map-span-flattening-descent-data-pushout
              ( descent-data-reduced-word-bouquet-of-circles d))
            ( horizontal-map-span-flattening-descent-data-pushout
              ( descent-data-reduced-word-bouquet-of-circles d))
            ( cocone-flattening-descent-data-pushout
              ( terminal-map (A + unit))
              ( terminal-map (A + unit))
              ( cocone-suspension (A + unit))
              ( descent-data-reduced-word-bouquet-of-circles d)
              ( family-reduced-word-bouquet-of-circles d)
              ( inv-equiv-family-cocone-descent-data-pushout
                ( up-suspension' (A + unit))
                ( descent-data-reduced-word-bouquet-of-circles d))))
          ( flattening-lemma-descent-data-pushout
            ( terminal-map (A + unit))
            ( terminal-map (A + unit))
            ( cocone-suspension (A + unit))
            ( descent-data-reduced-word-bouquet-of-circles d)
            ( family-reduced-word-bouquet-of-circles d)
            ( inv-equiv-family-cocone-descent-data-pushout
              ( up-suspension' (A + unit))
              ( descent-data-reduced-word-bouquet-of-circles d))
            ( up-suspension' (A + unit))
            ( Z))
          ( is-equiv-comp
            ( ev-empty-extended-invariant-function-reduced-word)
            ( extended-invariant-function-cocone-flattening-reduced-word)
            ( is-equiv-extended-invariant-function-cocone-flattening-reduced-word)
            ( is-equiv-ev-empty-extended-invariant-function-reduced-word))

  abstract
    is-torsorial-family-reduced-word-bouquet-of-circles :
      is-torsorial (family-reduced-word-bouquet-of-circles d)
    is-torsorial-family-reduced-word-bouquet-of-circles =
      is-contr-universal-property-contr
        ( point-total-space-family-reduced-word-bouquet-of-circles)
        ( is-equiv-ev-point-total-space-family-reduced-word-bouquet-of-circles)
```

### The bouquet of circles indexed by a type with decidable equality is a 1-type

```agda
  equiv-family-reduced-word-Id-base-bouquet-of-circles :
    (x : bouquet-of-circles A) →
    (base-bouquet-of-circles A ＝ x) ≃
    family-reduced-word-bouquet-of-circles d x
  equiv-family-reduced-word-Id-base-bouquet-of-circles x =
    ( ( λ p →
        tr
          ( family-reduced-word-bouquet-of-circles d)
          ( p)
          ( pr2 point-total-space-family-reduced-word-bouquet-of-circles)) ,
      ( fundamental-theorem-id
        ( is-torsorial-family-reduced-word-bouquet-of-circles)
        ( λ y p →
          tr
            ( family-reduced-word-bouquet-of-circles d)
            ( p)
            ( pr2 point-total-space-family-reduced-word-bouquet-of-circles))
        ( x)))

  is-set-Id-base-bouquet-of-circles :
    (x : bouquet-of-circles A) → is-set (base-bouquet-of-circles A ＝ x)
  is-set-Id-base-bouquet-of-circles x =
    is-set-equiv
      ( family-reduced-word-bouquet-of-circles d x)
      ( equiv-family-reduced-word-Id-base-bouquet-of-circles x)
      ( is-set-family-reduced-word-bouquet-of-circles d x)

  abstract
    is-1-type-bouquet-of-circles : is-1-type (bouquet-of-circles A)
    is-1-type-bouquet-of-circles =
      dependent-cogap-suspension
        ( λ x → (y : bouquet-of-circles A) → is-set (x ＝ y))
        ( ( is-set-Id-base-bouquet-of-circles) ,
          ( λ y →
            is-set-equiv
              ( base-bouquet-of-circles A ＝ y)
              ( equiv-concat (meridian-suspension (inr star)) y)
              ( is-set-Id-base-bouquet-of-circles y)) ,
          ( λ x →
            eq-is-prop
              ( is-prop-Π (λ y → is-property-is-trunc zero-𝕋 (_ ＝ y)))))
```

## References

{{#bibliography}}
