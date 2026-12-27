# Cohomology with coefficients in abelian groups

```agda
module synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.equality-cartesian-product-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.functoriality-propositional-truncation
open import foundation.functoriality-set-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.postcomposition-functions
open import foundation.precomposition-functions
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.set-truncations
open import foundation.sets
open import foundation.transposition-identifications-along-equivalences
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.homomorphisms-groups

open import linear-algebra.constant-tuples

open import lists.functoriality-tuples
open import lists.tuples

open import structured-types.dependent-products-pointed-types

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.cocycles-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces-function-types
open import synthetic-homotopy-theory.mayer-vietoris-sequences
open import synthetic-homotopy-theory.set-truncations-loop-spaces
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a type `X`, an [abelian group](group-theory.abelian-groups.md) `A` and
a [natural number](elementary-number-theory.natural-numbers.md) `n`. The
{{#concept "`n`-th cohomology group" Disambiguation="of a type with coefficients in an abelian group" Agda=cohomology-Ab}}
of `X` with coefficients in `A` is the
[set truncation](foundation.set-truncations.md)

```text
  Hⁿ(X ; A) := ║ Zⁿ(X ; A) ║₀
```

of the type of
[`n`-cocycles](synthetic-homotopy-theory.cocycles-with-coefficients-in-abelian-groups.md)
`Zⁿ(X ; A) := Ω (X → K(A , n+1))`. It is an abelian group under
[concatenation of loops](synthetic-homotopy-theory.set-truncations-loop-spaces.md).
Since `Zⁿ⁺¹(X ; A)` is equivalent to the type of maps `X → K(A , n+1)` into the
[Eilenberg–Mac Lane space](synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups.md),
the underlying set of `Hⁿ⁺¹(X ; A)` is `║ X → K(A , n+1) ║₀`.

Maps of types and
[homomorphisms](group-theory.homomorphisms-abelian-groups.md) of coefficients
act on cohomology by group homomorphisms. For a
[pushout](synthetic-homotopy-theory.universal-property-pushouts.md) `X` of a
span `A' <- S -> B'` with inclusions `i` and `j`, the
{{#concept "Mayer–Vietoris sequence" Disambiguation="of cohomology groups with coefficients in an abelian group" Agda=hom-connecting-cohomology-Ab}}

```text
  Hⁿ(X) -> Hⁿ(A') × Hⁿ(B') -> Hⁿ(S) -> Hⁿ⁺¹(X) -> Hⁿ⁺¹(A') × Hⁿ⁺¹(B')
```

consists of the restrictions `(i* , j*)`, the difference map
`(a , b) ↦ g* b - f* a` and the connecting homomorphism `δ`. Every class in the
kernel of one of these maps is merely in the image of the preceding map, and `δ`
is natural in `A` and in morphisms of spans. Furthermore, there is an
additive equivalence

```text
  Hⁿ⁺¹(X ; A) × Hⁿ(X ; A) ≃ Hⁿ⁺¹(X × 𝕊¹ ; A),
```

natural in `X` and in `A`. All of these statements are obtained from the
corresponding statements about cocycles by the universal property of the set
truncation.

## Definitions

### Cohomology groups with coefficients in an abelian group

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  cohomology-Ab : Ab (l1 ⊔ lsuc l2)
  cohomology-Ab =
    ab-trunc-Ω
      ( function-Pointed-Type X (eilenberg-mac-lane-space-Ab A n))
      ( commutative-concat-cocycle-Ab X A n)

  set-cohomology-Ab : Set (l1 ⊔ lsuc l2)
  set-cohomology-Ab = set-Ab cohomology-Ab

  type-cohomology-Ab : UU (l1 ⊔ lsuc l2)
  type-cohomology-Ab = type-Ab cohomology-Ab

  class-cocycle-Ab : cocycle-Ab X A n → type-cohomology-Ab
  class-cocycle-Ab = unit-trunc-Set
```

### The action of maps on cohomology

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  hom-precomp-cohomology-Ab :
    hom-Ab (cohomology-Ab X A n) (cohomology-Ab X' A n)
  hom-precomp-cohomology-Ab =
    hom-group-trunc-Ω
      ( function-Pointed-Type X (eilenberg-mac-lane-space-Ab A n))
      ( function-Pointed-Type X' (eilenberg-mac-lane-space-Ab A n))
      ( map-precomp-cocycle-Ab h A n)
      ( λ p q →
        preserves-mul-map-Ω
          ( pointed-map-precomp-function-Pointed-Type h
            ( eilenberg-mac-lane-space-Ab A n))
          { p}
          { q})

  map-precomp-cohomology-Ab :
    type-cohomology-Ab X A n → type-cohomology-Ab X' A n
  map-precomp-cohomology-Ab =
    map-hom-Ab
      ( cohomology-Ab X A n)
      ( cohomology-Ab X' A n)
      ( hom-precomp-cohomology-Ab)

  compute-class-map-precomp-cohomology-Ab :
    (e : cocycle-Ab X A n) →
    map-precomp-cohomology-Ab (class-cocycle-Ab X A n e) ＝
    class-cocycle-Ab X' A n (map-precomp-cocycle-Ab h A n e)
  compute-class-map-precomp-cohomology-Ab =
    naturality-unit-trunc-Set (map-precomp-cocycle-Ab h A n)
```

### The action of homomorphisms of abelian groups on cohomology

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  hom-hom-cohomology-Ab :
    hom-Ab (cohomology-Ab X A n) (cohomology-Ab X B n)
  hom-hom-cohomology-Ab =
    hom-group-trunc-Ω
      ( function-Pointed-Type X (eilenberg-mac-lane-space-Ab A n))
      ( function-Pointed-Type X (eilenberg-mac-lane-space-Ab B n))
      ( map-hom-cocycle-Ab X A B φ n)
      ( λ p q →
        preserves-mul-map-Ω
          ( pointed-map-postcomp-function-Pointed-Type X
            ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ n))
          { p}
          { q})

  map-hom-cohomology-Ab :
    type-cohomology-Ab X A n → type-cohomology-Ab X B n
  map-hom-cohomology-Ab =
    map-hom-Ab
      ( cohomology-Ab X A n)
      ( cohomology-Ab X B n)
      ( hom-hom-cohomology-Ab)

  compute-class-map-hom-cohomology-Ab :
    (e : cocycle-Ab X A n) →
    map-hom-cohomology-Ab (class-cocycle-Ab X A n e) ＝
    class-cocycle-Ab X B n (map-hom-cocycle-Ab X A B φ n e)
  compute-class-map-hom-cohomology-Ab =
    naturality-unit-trunc-Set (map-hom-cocycle-Ab X A B φ n)
```

### The difference map

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3}
  (f : S → A') (g : S → B') (A : Ab l4) (n : ℕ)
  where

  difference-map-cohomology-Ab :
    type-cohomology-Ab A' A n → type-cohomology-Ab B' A n →
    type-cohomology-Ab S A n
  difference-map-cohomology-Ab a b =
    add-Ab
      ( cohomology-Ab S A n)
      ( neg-Ab (cohomology-Ab S A n) (map-precomp-cohomology-Ab f A n a))
      ( map-precomp-cohomology-Ab g A n b)

  compute-class-difference-map-cohomology-Ab :
    (α : cocycle-Ab A' A n) (β : cocycle-Ab B' A n) →
    difference-map-cohomology-Ab
      ( class-cocycle-Ab A' A n α)
      ( class-cocycle-Ab B' A n β) ＝
    class-cocycle-Ab S A n (difference-map-cocycle-Ab f g A n α β)
  compute-class-difference-map-cohomology-Ab α β =
    ( ap-binary
      ( add-Ab (cohomology-Ab S A n))
      ( ( ap
          ( neg-Ab (cohomology-Ab S A n))
          ( compute-class-map-precomp-cohomology-Ab f A n α)) ∙
        ( compute-inv-trunc-Ω
          ( function-Pointed-Type S (eilenberg-mac-lane-space-Ab A n))
          ( map-precomp-cocycle-Ab f A n α)))
      ( compute-class-map-precomp-cohomology-Ab g A n β)) ∙
    ( compute-mul-trunc-Ω
      ( function-Pointed-Type S (eilenberg-mac-lane-space-Ab A n))
      ( inv (map-precomp-cocycle-Ab f A n α))
      ( map-precomp-cocycle-Ab g A n β))
```

### The connecting homomorphism of a pushout

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c) (A : Ab l5) (n : ℕ)
  where

  hom-connecting-cohomology-Ab :
    hom-Ab (cohomology-Ab S A n) (cohomology-Ab X A (succ-ℕ n))
  hom-connecting-cohomology-Ab =
    hom-group-trunc-Ω
      ( function-Pointed-Type S (eilenberg-mac-lane-space-Ab A n))
      ( function-Pointed-Type X (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
      ( connecting-map-cocycle-Ab f g c up-c A n)
      ( preserves-mul-connecting-map-cocycle-Ab f g c up-c A n)

  connecting-map-cohomology-Ab :
    type-cohomology-Ab S A n → type-cohomology-Ab X A (succ-ℕ n)
  connecting-map-cohomology-Ab =
    map-hom-Ab
      ( cohomology-Ab S A n)
      ( cohomology-Ab X A (succ-ℕ n))
      ( hom-connecting-cohomology-Ab)

  compute-class-connecting-map-cohomology-Ab :
    (w : cocycle-Ab S A n) →
    connecting-map-cohomology-Ab (class-cocycle-Ab S A n w) ＝
    class-cocycle-Ab X A (succ-ℕ n) (connecting-map-cocycle-Ab f g c up-c A n w)
  compute-class-connecting-map-cohomology-Ab =
    naturality-unit-trunc-Set (connecting-map-cocycle-Ab f g c up-c A n)
```

### The splitting map of a product with the circle

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  equiv-cohomology-Ab-product-𝕊¹ :
    type-cohomology-Ab X A (succ-ℕ n) × type-cohomology-Ab X A n ≃
    type-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n)
  equiv-cohomology-Ab-product-𝕊¹ =
    ( equiv-trunc-Set (equiv-cocycle-Ab-product-𝕊¹ X A n)) ∘e
    ( inv-equiv
      ( equiv-distributive-trunc-product-Set
        ( cocycle-Ab X A (succ-ℕ n))
        ( cocycle-Ab X A n)))

  map-cohomology-Ab-product-𝕊¹ :
    type-cohomology-Ab X A (succ-ℕ n) × type-cohomology-Ab X A n →
    type-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n)
  map-cohomology-Ab-product-𝕊¹ = map-equiv equiv-cohomology-Ab-product-𝕊¹

  compute-class-map-cohomology-Ab-product-𝕊¹ :
    (β : cocycle-Ab X A (succ-ℕ n)) (w : cocycle-Ab X A n) →
    map-cohomology-Ab-product-𝕊¹
      ( class-cocycle-Ab X A (succ-ℕ n) β , class-cocycle-Ab X A n w) ＝
    class-cocycle-Ab (X × 𝕊¹) A (succ-ℕ n)
      ( map-cocycle-Ab-product-𝕊¹ X A n (β , w))
  compute-class-map-cohomology-Ab-product-𝕊¹ β w =
    ( ap
      ( map-trunc-Set (map-cocycle-Ab-product-𝕊¹ X A n))
      ( map-eq-transpose-equiv-inv
        ( equiv-distributive-trunc-product-Set
          ( cocycle-Ab X A (succ-ℕ n))
          ( cocycle-Ab X A n))
        ( inv
          ( triangle-distributive-trunc-product-Set
            ( cocycle-Ab X A (succ-ℕ n))
            ( cocycle-Ab X A n)
            ( β , w))))) ∙
    ( naturality-unit-trunc-Set (map-cocycle-Ab-product-𝕊¹ X A n) (β , w))
```

## Properties

### Cohomology classes are connected components of maps into Eilenberg–Mac Lane spaces

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2)
  where

  equiv-trunc-map-cohomology-Ab-succ :
    (n : ℕ) →
    type-cohomology-Ab X A (succ-ℕ n) ≃
    type-trunc-Set (X → type-eilenberg-mac-lane-space-Ab A n)
  equiv-trunc-map-cohomology-Ab-succ n =
    equiv-trunc-Set (equiv-map-cocycle-Ab-succ X A n)
```

### The action of maps on cohomology preserves composition

```agda
module _
  {l1 l2 l3 l4 : Level} {X : UU l1} {X' : UU l2} {X'' : UU l3}
  (h : X' → X) (h' : X'' → X') (A : Ab l4) (n : ℕ)
  where

  preserves-comp-map-precomp-cohomology-Ab :
    map-precomp-cohomology-Ab (h ∘ h') A n ~
    map-precomp-cohomology-Ab h' A n ∘ map-precomp-cohomology-Ab h A n
  preserves-comp-map-precomp-cohomology-Ab =
    ( htpy-trunc-Set
      ( ap-comp
        ( precomp h' (type-eilenberg-mac-lane-space-Ab A n))
        ( precomp h (type-eilenberg-mac-lane-space-Ab A n)))) ∙h
    ( preserves-comp-map-trunc-Set
      ( map-precomp-cocycle-Ab h' A n)
      ( map-precomp-cocycle-Ab h A n))
```

### The zero laws of the difference map

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3}
  (f : S → A') (g : S → B') (A : Ab l4) (n : ℕ)
  where

  left-zero-law-difference-map-cohomology-Ab :
    (b : type-cohomology-Ab B' A n) →
    difference-map-cohomology-Ab f g A n (zero-Ab (cohomology-Ab A' A n)) b ＝
    map-precomp-cohomology-Ab g A n b
  left-zero-law-difference-map-cohomology-Ab b =
    ( ap
      ( λ x →
        add-Ab (cohomology-Ab S A n) x (map-precomp-cohomology-Ab g A n b))
      ( ( ap
          ( neg-Ab (cohomology-Ab S A n))
          ( preserves-zero-hom-Ab
            ( cohomology-Ab A' A n)
            ( cohomology-Ab S A n)
            ( hom-precomp-cohomology-Ab f A n))) ∙
        ( neg-zero-Ab (cohomology-Ab S A n)))) ∙
    ( left-unit-law-add-Ab (cohomology-Ab S A n) _)

  right-zero-law-difference-map-cohomology-Ab :
    (a : type-cohomology-Ab A' A n) →
    difference-map-cohomology-Ab f g A n a (zero-Ab (cohomology-Ab B' A n)) ＝
    neg-Ab (cohomology-Ab S A n) (map-precomp-cohomology-Ab f A n a)
  right-zero-law-difference-map-cohomology-Ab a =
    ( ap
      ( add-Ab (cohomology-Ab S A n) _)
      ( preserves-zero-hom-Ab
        ( cohomology-Ab B' A n)
        ( cohomology-Ab S A n)
        ( hom-precomp-cohomology-Ab g A n))) ∙
    ( right-unit-law-add-Ab (cohomology-Ab S A n) _)

  eq-add-zero-difference-map-cohomology-Ab :
    (a : type-cohomology-Ab A' A n) (b : type-cohomology-Ab B' A n) →
    difference-map-cohomology-Ab f g A n a b ＝
    add-Ab
      ( cohomology-Ab S A n)
      ( difference-map-cohomology-Ab f g A n a (zero-Ab (cohomology-Ab B' A n)))
      ( difference-map-cohomology-Ab f g A n (zero-Ab (cohomology-Ab A' A n)) b)
  eq-add-zero-difference-map-cohomology-Ab a b =
    inv
      ( ap-binary
        ( add-Ab (cohomology-Ab S A n))
        ( right-zero-law-difference-map-cohomology-Ab a)
        ( left-zero-law-difference-map-cohomology-Ab b))
```

### The restriction of the difference map along a map into the spanning type

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {S' : UU l4}
  (f : S → A') (g : S → B') (h : S' → S) (A : Ab l5) (n : ℕ)
  where

  abstract
    compute-map-precomp-difference-map-cohomology-Ab :
      (a : type-cohomology-Ab A' A n) (b : type-cohomology-Ab B' A n) →
      map-precomp-cohomology-Ab h A n
        ( difference-map-cohomology-Ab f g A n a b) ＝
      difference-map-cohomology-Ab (f ∘ h) (g ∘ h) A n a b
    compute-map-precomp-difference-map-cohomology-Ab a b =
      ( preserves-add-hom-Ab
        ( cohomology-Ab S A n)
        ( cohomology-Ab S' A n)
        ( hom-precomp-cohomology-Ab h A n)) ∙
      ( ap-add-Ab
        ( cohomology-Ab S' A n)
        ( ( preserves-negatives-hom-Ab
            ( cohomology-Ab S A n)
            ( cohomology-Ab S' A n)
            ( hom-precomp-cohomology-Ab h A n)) ∙
          ( ap
            ( neg-Ab (cohomology-Ab S' A n))
            ( inv (preserves-comp-map-precomp-cohomology-Ab f h A n a))))
        ( inv (preserves-comp-map-precomp-cohomology-Ab g h A n b)))

    eq-map-precomp-difference-map-cohomology-Ab :
      (a : type-cohomology-Ab A' A n) (b : type-cohomology-Ab B' A n)
      {x y : type-cohomology-Ab S' A n} →
      map-precomp-cohomology-Ab (f ∘ h) A n a ＝ x →
      map-precomp-cohomology-Ab (g ∘ h) A n b ＝ y →
      map-precomp-cohomology-Ab h A n
        ( difference-map-cohomology-Ab f g A n a b) ＝
      add-Ab (cohomology-Ab S' A n) (neg-Ab (cohomology-Ab S' A n) x) y
    eq-map-precomp-difference-map-cohomology-Ab a b α β =
      ( compute-map-precomp-difference-map-cohomology-Ab a b) ∙
      ( ap-add-Ab
        ( cohomology-Ab S' A n)
        ( ap (neg-Ab (cohomology-Ab S' A n)) α)
        ( β))
```

### The action of maps on cohomology preserves identity maps

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  preserves-id-map-precomp-cohomology-Ab :
    map-precomp-cohomology-Ab (id {A = X}) A n ~ id
  preserves-id-map-precomp-cohomology-Ab =
    htpy-trunc-Set ap-id ∙h id-map-trunc-Set
```

### The action of maps on cohomology is invariant under homotopies

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} {h h' : X' → X}
  (A : Ab l3) (n : ℕ)
  where

  htpy-map-precomp-cohomology-Ab :
    h ~ h' →
    map-precomp-cohomology-Ab h A n ~ map-precomp-cohomology-Ab h' A n
  htpy-map-precomp-cohomology-Ab H =
    htpy-eq (ap (λ k → map-precomp-cohomology-Ab k A n) (eq-htpy H))
```

### The action of an equivalence on cohomology is an equivalence

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  (H : is-equiv h)
  where

  abstract
    is-equiv-map-precomp-cohomology-Ab-is-equiv :
      is-equiv (map-precomp-cohomology-Ab h A n)
    is-equiv-map-precomp-cohomology-Ab-is-equiv =
      is-equiv-is-invertible
        ( map-precomp-cohomology-Ab (map-inv-is-equiv H) A n)
        ( ( inv-htpy
            ( preserves-comp-map-precomp-cohomology-Ab
              ( map-inv-is-equiv H)
              ( h)
              ( A)
              ( n))) ∙h
          ( htpy-map-precomp-cohomology-Ab A n
            ( is-retraction-map-inv-is-equiv H)) ∙h
          ( preserves-id-map-precomp-cohomology-Ab X' A n))
        ( ( inv-htpy
            ( preserves-comp-map-precomp-cohomology-Ab
              ( h)
              ( map-inv-is-equiv H)
              ( A)
              ( n))) ∙h
          ( htpy-map-precomp-cohomology-Ab A n
            ( is-section-map-inv-is-equiv H)) ∙h
          ( preserves-id-map-precomp-cohomology-Ab X A n))
```

### The actions of maps and of homomorphisms of abelian groups on cohomology commute

```agda
module _
  {l1 l2 l3 l4 : Level} {X : UU l1} {X' : UU l2} (h : X' → X)
  (A : Ab l3) (B : Ab l4) (φ : hom-Ab A B) (n : ℕ)
  where

  coherence-square-map-hom-map-precomp-cohomology-Ab :
    coherence-square-maps
      ( map-precomp-cohomology-Ab h A n)
      ( map-hom-cohomology-Ab X A B φ n)
      ( map-hom-cohomology-Ab X' A B φ n)
      ( map-precomp-cohomology-Ab h B n)
  coherence-square-map-hom-map-precomp-cohomology-Ab =
    coherence-square-map-trunc-Set
      ( map-precomp-cocycle-Ab h A n)
      ( map-hom-cocycle-Ab X A B φ n)
      ( map-hom-cocycle-Ab X' A B φ n)
      ( map-precomp-cocycle-Ab h B n)
      ( inv-htpy
        ( coherence-square-map-Ω-precomp-postcomp-function-Pointed-Type h
          ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ n)))
```

### The difference map is natural in the abelian group

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3}
  (f : S → A') (g : S → B') (A : Ab l4) (B : Ab l5) (φ : hom-Ab A B) (n : ℕ)
  where

  abstract
    naturality-hom-difference-map-cohomology-Ab :
      (a : type-cohomology-Ab A' A n) (b : type-cohomology-Ab B' A n) →
      map-hom-cohomology-Ab S A B φ n
        ( difference-map-cohomology-Ab f g A n a b) ＝
      difference-map-cohomology-Ab f g B n
        ( map-hom-cohomology-Ab A' A B φ n a)
        ( map-hom-cohomology-Ab B' A B φ n b)
    naturality-hom-difference-map-cohomology-Ab a b =
      ( preserves-add-hom-Ab
        ( cohomology-Ab S A n)
        ( cohomology-Ab S B n)
        ( hom-hom-cohomology-Ab S A B φ n)) ∙
      ( ap-binary
        ( add-Ab (cohomology-Ab S B n))
        ( ( preserves-negatives-hom-Ab
            ( cohomology-Ab S A n)
            ( cohomology-Ab S B n)
            ( hom-hom-cohomology-Ab S A B φ n)) ∙
          ( ap
            ( neg-Ab (cohomology-Ab S B n))
            ( inv
              ( coherence-square-map-hom-map-precomp-cohomology-Ab
                f A B φ n a))))
        ( inv
          ( coherence-square-map-hom-map-precomp-cohomology-Ab g A B φ n b)))
```

### Restriction of cohomology classes along tuples of maps

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (A : Ab l3) (n : ℕ)
  where

  map-tuple-precomp-cohomology-Ab :
    {k : ℕ} → tuple (X' → X) k → type-cohomology-Ab X A n →
    tuple (type-cohomology-Ab X' A n) k
  map-tuple-precomp-cohomology-Ab hs c =
    map-tuple (λ h → map-precomp-cohomology-Ab h A n c) hs

  abstract
    preserves-zero-map-tuple-precomp-cohomology-Ab :
      {k : ℕ} (hs : tuple (X' → X) k) →
      map-tuple-precomp-cohomology-Ab hs (zero-Ab (cohomology-Ab X A n)) ＝
      constant-tuple (zero-Ab (cohomology-Ab X' A n))
    preserves-zero-map-tuple-precomp-cohomology-Ab empty-tuple = refl
    preserves-zero-map-tuple-precomp-cohomology-Ab (h ∷ hs) =
      ap-binary _∷_
        ( preserves-zero-hom-Ab
          ( cohomology-Ab X A n)
          ( cohomology-Ab X' A n)
          ( hom-precomp-cohomology-Ab h A n))
        ( preserves-zero-map-tuple-precomp-cohomology-Ab hs)

    preserves-add-map-tuple-precomp-cohomology-Ab :
      {k : ℕ} (hs : tuple (X' → X) k) (c c' : type-cohomology-Ab X A n) →
      map-tuple-precomp-cohomology-Ab hs
        ( add-Ab (cohomology-Ab X A n) c c') ＝
      binary-map-tuple
        ( add-Ab (cohomology-Ab X' A n))
        ( map-tuple-precomp-cohomology-Ab hs c)
        ( map-tuple-precomp-cohomology-Ab hs c')
    preserves-add-map-tuple-precomp-cohomology-Ab empty-tuple c c' = refl
    preserves-add-map-tuple-precomp-cohomology-Ab (h ∷ hs) c c' =
      ap-binary _∷_
        ( preserves-add-hom-Ab
          ( cohomology-Ab X A n)
          ( cohomology-Ab X' A n)
          ( hom-precomp-cohomology-Ab h A n))
        ( preserves-add-map-tuple-precomp-cohomology-Ab hs c c')

module _
  {l1 l2 l3 l4 : Level} {X : UU l1} {X' : UU l2}
  (A : Ab l3) (B : Ab l4) (φ : hom-Ab A B) (n : ℕ)
  where

  abstract
    naturality-hom-map-tuple-precomp-cohomology-Ab :
      {k : ℕ} (hs : tuple (X' → X) k) (c : type-cohomology-Ab X A n) →
      map-tuple
        ( map-hom-cohomology-Ab X' A B φ n)
        ( map-tuple-precomp-cohomology-Ab A n hs c) ＝
      map-tuple-precomp-cohomology-Ab B n hs
        ( map-hom-cohomology-Ab X A B φ n c)
    naturality-hom-map-tuple-precomp-cohomology-Ab empty-tuple c = refl
    naturality-hom-map-tuple-precomp-cohomology-Ab (h ∷ hs) c =
      ap-binary _∷_
        ( inv (coherence-square-map-hom-map-precomp-cohomology-Ab h A B φ n c))
        ( naturality-hom-map-tuple-precomp-cohomology-Ab hs c)
```

### The Mayer–Vietoris sequence is exact at `Hⁿ(A' ; A) × Hⁿ(B' ; A)`

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c) (A : Ab l5) (n : ℕ)
  (let i = horizontal-map-cocone f g c)
  (let j = vertical-map-cocone f g c)
  where

  abstract
    is-zero-difference-map-restriction-cohomology-Ab :
      (e : type-cohomology-Ab X A n) →
      difference-map-cohomology-Ab f g A n
        ( map-precomp-cohomology-Ab i A n e)
        ( map-precomp-cohomology-Ab j A n e) ＝
      zero-Ab (cohomology-Ab S A n)
    is-zero-difference-map-restriction-cohomology-Ab =
      apply-dependent-universal-property-trunc-Set'
        ( λ e →
          set-Prop
            ( Id-Prop
              ( set-cohomology-Ab S A n)
              ( difference-map-cohomology-Ab f g A n
                ( map-precomp-cohomology-Ab i A n e)
                ( map-precomp-cohomology-Ab j A n e))
              ( zero-Ab (cohomology-Ab S A n))))
        ( λ e →
          ( ap-binary
            ( difference-map-cohomology-Ab f g A n)
            ( compute-class-map-precomp-cohomology-Ab i A n e)
            ( compute-class-map-precomp-cohomology-Ab j A n e)) ∙
          ( compute-class-difference-map-cohomology-Ab f g A n
            ( map-precomp-cocycle-Ab i A n e)
            ( map-precomp-cocycle-Ab j A n e)) ∙
          ( ap
            ( class-cocycle-Ab S A n)
            ( is-refl-difference-map-restriction-Ω-mayer-vietoris f g c
              ( eilenberg-mac-lane-space-Ab A n)
              ( up-c)
              ( e))))

    exists-class-is-zero-difference-map-cohomology-Ab :
      (a : type-cohomology-Ab A' A n) (b : type-cohomology-Ab B' A n) →
      difference-map-cohomology-Ab f g A n a b ＝
      zero-Ab (cohomology-Ab S A n) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab X A n)
            ( λ e →
              ( map-precomp-cohomology-Ab i A n e ＝ a) ×
              ( map-precomp-cohomology-Ab j A n e ＝ b)))
    exists-class-is-zero-difference-map-cohomology-Ab =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → cocycle-Ab B' A n}
        ( λ a b →
          set-Prop
            ( function-Prop
              ( difference-map-cohomology-Ab f g A n a b ＝
                zero-Ab (cohomology-Ab S A n))
              ( trunc-Prop
                ( Σ ( type-cohomology-Ab X A n)
                    ( λ e →
                      ( map-precomp-cohomology-Ab i A n e ＝ a) ×
                      ( map-precomp-cohomology-Ab j A n e ＝ b))))))
        ( λ α β r →
          apply-universal-property-trunc-Prop
            ( apply-effectiveness-unit-trunc-Set
              ( ( inv
                  ( compute-class-difference-map-cohomology-Ab f g A n α β)) ∙
                ( r)))
            ( trunc-Prop _)
            ( λ r' →
              unit-trunc-Prop
                ( ( class-cocycle-Ab X A n
                    ( loop-is-refl-difference-map-Ω-mayer-vietoris f g c
                      ( eilenberg-mac-lane-space-Ab A n)
                      ( up-c)
                      ( α)
                      ( β)
                      ( r'))) ,
                  ( ( compute-class-map-precomp-cohomology-Ab i A n _) ∙
                    ( ap
                      ( class-cocycle-Ab A' A n)
                      ( compute-left-restriction-loop-is-refl-difference-map-Ω-mayer-vietoris
                        f g c
                        ( eilenberg-mac-lane-space-Ab A n)
                        ( up-c)
                        ( α)
                        ( β)
                        ( r')))) ,
                  ( ( compute-class-map-precomp-cohomology-Ab j A n _) ∙
                    ( ap
                      ( class-cocycle-Ab B' A n)
                      ( compute-right-restriction-loop-is-refl-difference-map-Ω-mayer-vietoris
                        f g c
                        ( eilenberg-mac-lane-space-Ab A n)
                        ( up-c)
                        ( α)
                        ( β)
                        ( r')))))))
```

### The Mayer–Vietoris sequence is exact at `Hⁿ(S ; A)`

```agda
  abstract
    is-zero-connecting-map-difference-map-cohomology-Ab :
      (a : type-cohomology-Ab A' A n) (b : type-cohomology-Ab B' A n) →
      connecting-map-cohomology-Ab f g c up-c A n
        ( difference-map-cohomology-Ab f g A n a b) ＝
      zero-Ab (cohomology-Ab X A (succ-ℕ n))
    is-zero-connecting-map-difference-map-cohomology-Ab =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → cocycle-Ab B' A n}
        ( λ a b →
          set-Prop
            ( Id-Prop
              ( set-cohomology-Ab X A (succ-ℕ n))
              ( connecting-map-cohomology-Ab f g c up-c A n
                ( difference-map-cohomology-Ab f g A n a b))
              ( zero-Ab (cohomology-Ab X A (succ-ℕ n)))))
        ( λ α β →
          ( ap
            ( connecting-map-cohomology-Ab f g c up-c A n)
            ( compute-class-difference-map-cohomology-Ab f g A n α β)) ∙
          ( compute-class-connecting-map-cohomology-Ab f g c up-c A n
            ( difference-map-cocycle-Ab f g A n α β)) ∙
          ( ap
            ( class-cocycle-Ab X A (succ-ℕ n))
            ( is-refl-connecting-map-difference-map-cocycle-Ab
              f g c up-c A n α β)))

    difference-is-refl-connecting-map-cohomology-Ab :
      (w : cocycle-Ab S A n) →
      connecting-map-cocycle-Ab f g c up-c A n w ＝ refl →
      Σ ( type-cohomology-Ab A' A n)
        ( λ a →
          Σ ( type-cohomology-Ab B' A n)
            ( λ b →
              difference-map-cohomology-Ab f g A n a b ＝
              class-cocycle-Ab S A n w))
    difference-is-refl-connecting-map-cohomology-Ab w r =
      ( class-cocycle-Ab A' A n
        ( left-cocycle-is-refl-connecting-map-cocycle-Ab f g c up-c A n w r)) ,
      ( class-cocycle-Ab B' A n
        ( right-cocycle-is-refl-connecting-map-cocycle-Ab f g c up-c A n w r)) ,
      ( ( compute-class-difference-map-cohomology-Ab f g A n
          ( left-cocycle-is-refl-connecting-map-cocycle-Ab f g c up-c A n w r)
          ( right-cocycle-is-refl-connecting-map-cocycle-Ab
            f g c up-c A n w r)) ∙
        ( ap
          ( class-cocycle-Ab S A n)
          ( compute-difference-map-is-refl-connecting-map-cocycle-Ab
            f g c up-c A n w r)))

    exists-difference-is-zero-connecting-map-cohomology-Ab :
      (w : type-cohomology-Ab S A n) →
      connecting-map-cohomology-Ab f g c up-c A n w ＝
      zero-Ab (cohomology-Ab X A (succ-ℕ n)) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab A' A n)
            ( λ a →
              Σ ( type-cohomology-Ab B' A n)
                ( λ b → difference-map-cohomology-Ab f g A n a b ＝ w)))
    exists-difference-is-zero-connecting-map-cohomology-Ab =
      apply-dependent-universal-property-trunc-Set'
        ( λ w →
          set-Prop
            ( function-Prop
              ( connecting-map-cohomology-Ab f g c up-c A n w ＝
                zero-Ab (cohomology-Ab X A (succ-ℕ n)))
              ( trunc-Prop
                ( Σ ( type-cohomology-Ab A' A n)
                    ( λ a →
                      Σ ( type-cohomology-Ab B' A n)
                        ( λ b →
                          difference-map-cohomology-Ab f g A n a b ＝ w))))))
        ( λ w r →
          map-trunc-Prop
            ( difference-is-refl-connecting-map-cohomology-Ab w)
            ( apply-effectiveness-unit-trunc-Set
              ( ( inv
                  ( compute-class-connecting-map-cohomology-Ab
                    f g c up-c A n w)) ∙
                ( r))))
```

### Classes in `Hⁿ⁺¹(X ; A)` with trivial restrictions are in the image of the connecting homomorphism

```agda
  abstract
    class-is-refl-restriction-cohomology-Ab :
      (e : cocycle-Ab X A (succ-ℕ n)) →
      map-precomp-cocycle-Ab i A (succ-ℕ n) e ＝ refl →
      map-precomp-cocycle-Ab j A (succ-ℕ n) e ＝ refl →
      Σ ( type-cohomology-Ab S A n)
        ( λ w →
          connecting-map-cohomology-Ab f g c up-c A n w ＝
          class-cocycle-Ab X A (succ-ℕ n) e)
    class-is-refl-restriction-cohomology-Ab e r s =
      ( class-cocycle-Ab S A n
        ( cocycle-is-refl-restriction-cocycle-Ab f g c up-c A n e r s)) ,
      ( ( compute-class-connecting-map-cohomology-Ab f g c up-c A n
          ( cocycle-is-refl-restriction-cocycle-Ab f g c up-c A n e r s)) ∙
        ( ap
          ( class-cocycle-Ab X A (succ-ℕ n))
          ( compute-connecting-map-cocycle-is-refl-restriction-cocycle-Ab
            f g c up-c A n e r s)))

    exists-class-is-zero-restriction-cohomology-Ab :
      (e : type-cohomology-Ab X A (succ-ℕ n)) →
      map-precomp-cohomology-Ab i A (succ-ℕ n) e ＝
      zero-Ab (cohomology-Ab A' A (succ-ℕ n)) →
      map-precomp-cohomology-Ab j A (succ-ℕ n) e ＝
      zero-Ab (cohomology-Ab B' A (succ-ℕ n)) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab S A n)
            ( λ w → connecting-map-cohomology-Ab f g c up-c A n w ＝ e))
    exists-class-is-zero-restriction-cohomology-Ab =
      apply-dependent-universal-property-trunc-Set'
        ( λ e →
          set-Prop
            ( function-Prop
              ( map-precomp-cohomology-Ab i A (succ-ℕ n) e ＝
                zero-Ab (cohomology-Ab A' A (succ-ℕ n)))
              ( function-Prop
                ( map-precomp-cohomology-Ab j A (succ-ℕ n) e ＝
                  zero-Ab (cohomology-Ab B' A (succ-ℕ n)))
                ( trunc-Prop
                  ( Σ ( type-cohomology-Ab S A n)
                      ( λ w →
                        connecting-map-cohomology-Ab f g c up-c A n w ＝
                        e))))))
        ( λ e r s →
          apply-universal-property-trunc-Prop
            ( apply-effectiveness-unit-trunc-Set
              ( ( inv
                  ( compute-class-map-precomp-cohomology-Ab i A (succ-ℕ n) e)) ∙
                ( r)))
            ( trunc-Prop
              ( Σ ( type-cohomology-Ab S A n)
                  ( λ w →
                    connecting-map-cohomology-Ab f g c up-c A n w ＝
                    class-cocycle-Ab X A (succ-ℕ n) e)))
            ( λ r' →
              map-trunc-Prop
                ( class-is-refl-restriction-cohomology-Ab e r')
                ( apply-effectiveness-unit-trunc-Set
                  ( ( inv
                      ( compute-class-map-precomp-cohomology-Ab
                        j A (succ-ℕ n) e)) ∙
                    ( s)))))
```

### Restriction to the two sides of a pushout is injective if the difference map is surjective in the previous degree

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c) (A : Ab l5) (n : ℕ)
  (let i = horizontal-map-cocone f g c)
  (let j = vertical-map-cocone f g c)
  (H :
    (w : type-cohomology-Ab S A n) →
    type-trunc-Prop
      ( Σ ( type-cohomology-Ab A' A n)
          ( λ a →
            Σ ( type-cohomology-Ab B' A n)
              ( λ b → difference-map-cohomology-Ab f g A n a b ＝ w))))
  where

  abstract
    is-zero-is-zero-restriction-cohomology-Ab :
      (e : type-cohomology-Ab X A (succ-ℕ n)) →
      map-precomp-cohomology-Ab i A (succ-ℕ n) e ＝
      zero-Ab (cohomology-Ab A' A (succ-ℕ n)) →
      map-precomp-cohomology-Ab j A (succ-ℕ n) e ＝
      zero-Ab (cohomology-Ab B' A (succ-ℕ n)) →
      e ＝ zero-Ab (cohomology-Ab X A (succ-ℕ n))
    is-zero-is-zero-restriction-cohomology-Ab e p q =
      apply-universal-property-trunc-Prop
        ( exists-class-is-zero-restriction-cohomology-Ab f g c up-c A n e p q)
        ( Id-Prop
          ( set-cohomology-Ab X A (succ-ℕ n))
          ( e)
          ( zero-Ab (cohomology-Ab X A (succ-ℕ n))))
        ( λ (w , r) →
          apply-universal-property-trunc-Prop
            ( H w)
            ( Id-Prop
              ( set-cohomology-Ab X A (succ-ℕ n))
              ( e)
              ( zero-Ab (cohomology-Ab X A (succ-ℕ n))))
            ( λ (a , b , s) →
              ( inv r) ∙
              ( ap (connecting-map-cohomology-Ab f g c up-c A n) (inv s)) ∙
              ( is-zero-connecting-map-difference-map-cohomology-Ab
                f g c up-c A n a b)))

    eq-eq-restriction-cohomology-Ab :
      (e e' : type-cohomology-Ab X A (succ-ℕ n)) →
      map-precomp-cohomology-Ab i A (succ-ℕ n) e ＝
      map-precomp-cohomology-Ab i A (succ-ℕ n) e' →
      map-precomp-cohomology-Ab j A (succ-ℕ n) e ＝
      map-precomp-cohomology-Ab j A (succ-ℕ n) e' →
      e ＝ e'
    eq-eq-restriction-cohomology-Ab e e' p q =
      eq-is-zero-right-subtraction-Ab
        ( cohomology-Ab X A (succ-ℕ n))
        ( is-zero-is-zero-restriction-cohomology-Ab
          ( right-subtraction-Ab (cohomology-Ab X A (succ-ℕ n)) e e')
          ( ( preserves-right-div-hom-Group
              ( group-Ab (cohomology-Ab X A (succ-ℕ n)))
              ( group-Ab (cohomology-Ab A' A (succ-ℕ n)))
              ( hom-precomp-cohomology-Ab i A (succ-ℕ n))) ∙
            ( is-zero-right-subtraction-eq-Ab
              ( cohomology-Ab A' A (succ-ℕ n))
              ( p)))
          ( ( preserves-right-div-hom-Group
              ( group-Ab (cohomology-Ab X A (succ-ℕ n)))
              ( group-Ab (cohomology-Ab B' A (succ-ℕ n)))
              ( hom-precomp-cohomology-Ab j A (succ-ℕ n))) ∙
            ( is-zero-right-subtraction-eq-Ab
              ( cohomology-Ab B' A (succ-ℕ n))
              ( q))))
```

### The cohomology of a pushout is trivial in degree `n + 1` if the difference map is surjective in degree `n` and has trivial kernel in degree `n + 1`

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c) (A : Ab l5) (n : ℕ)
  (let i = horizontal-map-cocone f g c)
  (let j = vertical-map-cocone f g c)
  where

  abstract
    is-zero-is-zero-difference-map-cohomology-Ab-is-contr :
      is-contr (type-cohomology-Ab X A n) →
      (a : type-cohomology-Ab A' A n) (b : type-cohomology-Ab B' A n) →
      difference-map-cohomology-Ab f g A n a b ＝
      zero-Ab (cohomology-Ab S A n) →
      ( a ＝ zero-Ab (cohomology-Ab A' A n)) ×
      ( b ＝ zero-Ab (cohomology-Ab B' A n))
    is-zero-is-zero-difference-map-cohomology-Ab-is-contr H a b r =
      apply-universal-property-trunc-Prop
        ( exists-class-is-zero-difference-map-cohomology-Ab
          ( f)
          ( g)
          ( c)
          ( up-c)
          ( A)
          ( n)
          ( a)
          ( b)
          ( r))
        ( product-Prop
          ( Id-Prop
            ( set-cohomology-Ab A' A n)
            ( a)
            ( zero-Ab (cohomology-Ab A' A n)))
          ( Id-Prop
            ( set-cohomology-Ab B' A n)
            ( b)
            ( zero-Ab (cohomology-Ab B' A n))))
        ( λ (e , s , t) →
          ( ( inv s) ∙
            ( ap (map-precomp-cohomology-Ab i A n) (eq-is-contr H)) ∙
            ( preserves-zero-hom-Ab
              ( cohomology-Ab X A n)
              ( cohomology-Ab A' A n)
              ( hom-precomp-cohomology-Ab i A n))) ,
          ( ( inv t) ∙
            ( ap (map-precomp-cohomology-Ab j A n) (eq-is-contr H)) ∙
            ( preserves-zero-hom-Ab
              ( cohomology-Ab X A n)
              ( cohomology-Ab B' A n)
              ( hom-precomp-cohomology-Ab j A n))))

    is-contr-cohomology-Ab-succ-is-surjective-is-injective-difference-map :
      ( (w : type-cohomology-Ab S A n) →
        type-trunc-Prop
          ( Σ ( type-cohomology-Ab A' A n)
              ( λ a →
                Σ ( type-cohomology-Ab B' A n)
                  ( λ b → difference-map-cohomology-Ab f g A n a b ＝ w)))) →
      ( (a : type-cohomology-Ab A' A (succ-ℕ n))
        (b : type-cohomology-Ab B' A (succ-ℕ n)) →
        difference-map-cohomology-Ab f g A (succ-ℕ n) a b ＝
        zero-Ab (cohomology-Ab S A (succ-ℕ n)) →
        ( a ＝ zero-Ab (cohomology-Ab A' A (succ-ℕ n))) ×
        ( b ＝ zero-Ab (cohomology-Ab B' A (succ-ℕ n)))) →
      is-contr (type-cohomology-Ab X A (succ-ℕ n))
    pr1
      ( is-contr-cohomology-Ab-succ-is-surjective-is-injective-difference-map
        H K) =
      zero-Ab (cohomology-Ab X A (succ-ℕ n))
    pr2
      ( is-contr-cohomology-Ab-succ-is-surjective-is-injective-difference-map
        H K)
      e =
      inv
        ( is-zero-is-zero-restriction-cohomology-Ab f g c up-c A n H e
          ( pr1
            ( K _ _
              ( is-zero-difference-map-restriction-cohomology-Ab
                f g c up-c A (succ-ℕ n) e)))
          ( pr2
            ( K _ _
              ( is-zero-difference-map-restriction-cohomology-Ab
                f g c up-c A (succ-ℕ n) e))))
```

### The cohomology of a pushout is trivial if the cohomology of the two sides is trivial and the cohomology of the spanning type is trivial in the previous degree

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c) (A : Ab l5) (n : ℕ)
  where

  abstract
    is-contr-cohomology-Ab-succ-universal-property-pushout :
      is-contr (type-cohomology-Ab S A n) →
      is-contr (type-cohomology-Ab A' A (succ-ℕ n)) →
      is-contr (type-cohomology-Ab B' A (succ-ℕ n)) →
      is-contr (type-cohomology-Ab X A (succ-ℕ n))
    pr1 (is-contr-cohomology-Ab-succ-universal-property-pushout K L M) =
      zero-Ab (cohomology-Ab X A (succ-ℕ n))
    pr2 (is-contr-cohomology-Ab-succ-universal-property-pushout K L M) e =
      inv
        ( is-zero-is-zero-restriction-cohomology-Ab f g c up-c A n
          ( λ w →
            unit-trunc-Prop
              ( zero-Ab (cohomology-Ab A' A n) ,
                zero-Ab (cohomology-Ab B' A n) ,
                eq-is-contr K))
          ( e)
          ( eq-is-contr L)
          ( eq-is-contr M))
```

### The connecting homomorphism is natural in the abelian group

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  (A : Ab l5) (B : Ab l6) (φ : hom-Ab A B) (n : ℕ)
  where

  naturality-hom-connecting-map-cohomology-Ab :
    coherence-square-maps
      ( map-hom-cohomology-Ab S A B φ n)
      ( connecting-map-cohomology-Ab f g c up-c A n)
      ( connecting-map-cohomology-Ab f g c up-c B n)
      ( map-hom-cohomology-Ab X A B φ (succ-ℕ n))
  naturality-hom-connecting-map-cohomology-Ab =
    coherence-square-map-trunc-Set
      ( map-hom-cocycle-Ab S A B φ n)
      ( connecting-map-cocycle-Ab f g c up-c A n)
      ( connecting-map-cocycle-Ab f g c up-c B n)
      ( map-hom-cocycle-Ab X A B φ (succ-ℕ n))
      ( naturality-hom-connecting-map-cocycle-Ab f g c up-c A B φ n)
```

### The connecting homomorphism is natural in morphisms of spans

```agda
module _
  {l1 l2 l3 l4 l5 l6 l7 l8 l9 : Level}
  {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  {T : UU l5} {A'' : UU l6} {B'' : UU l7} {X' : UU l8}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  (f' : T → A'') (g' : T → B'') (c' : cocone f' g' X')
  (up-c' : universal-property-pushout f' g' c')
  (i : A'' → A') (j : B'' → B') (k : T → S)
  (coh-l : coherence-square-maps k f' f i)
  (coh-r : coherence-square-maps g' k j g)
  (m : X' → X)
  (H :
    htpy-cocone f' g'
      ( cocone-map f' g' c' m)
      ( comp-cocone-hom-span f g f' g' i j k c coh-l coh-r))
  (A : Ab l9) (n : ℕ)
  where

  naturality-precomp-connecting-map-cohomology-Ab :
    coherence-square-maps
      ( map-precomp-cohomology-Ab k A n)
      ( connecting-map-cohomology-Ab f g c up-c A n)
      ( connecting-map-cohomology-Ab f' g' c' up-c' A n)
      ( map-precomp-cohomology-Ab m A (succ-ℕ n))
  naturality-precomp-connecting-map-cohomology-Ab =
    coherence-square-map-trunc-Set
      ( map-precomp-cocycle-Ab k A n)
      ( connecting-map-cocycle-Ab f g c up-c A n)
      ( connecting-map-cocycle-Ab f' g' c' up-c' A n)
      ( map-precomp-cocycle-Ab m A (succ-ℕ n))
      ( naturality-precomp-connecting-map-cocycle-Ab
        f g c up-c f' g' c' up-c' i j k coh-l coh-r m H A n)
```

### The splitting map of a product with the circle preserves addition

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  abstract
    preserves-add-map-cohomology-Ab-product-𝕊¹ :
      (a a' : type-cohomology-Ab X A (succ-ℕ n))
      (b b' : type-cohomology-Ab X A n) →
      map-cohomology-Ab-product-𝕊¹ X A n
        ( add-Ab (cohomology-Ab X A (succ-ℕ n)) a a' ,
          add-Ab (cohomology-Ab X A n) b b') ＝
      add-Ab
        ( cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
        ( map-cohomology-Ab-product-𝕊¹ X A n (a , b))
        ( map-cohomology-Ab-product-𝕊¹ X A n (a' , b'))
    preserves-add-map-cohomology-Ab-product-𝕊¹ =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → cocycle-Ab X A (succ-ℕ n)}
        ( λ a a' →
          Π-Set
            ( set-cohomology-Ab X A n)
            ( λ b →
              Π-Set
                ( set-cohomology-Ab X A n)
                ( λ b' →
                  set-Prop
                    ( Id-Prop
                      ( set-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
                      ( map-cohomology-Ab-product-𝕊¹ X A n
                        ( add-Ab (cohomology-Ab X A (succ-ℕ n)) a a' ,
                          add-Ab (cohomology-Ab X A n) b b'))
                      ( add-Ab
                        ( cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
                        ( map-cohomology-Ab-product-𝕊¹ X A n (a , b))
                        ( map-cohomology-Ab-product-𝕊¹ X A n (a' , b')))))))
        ( λ β β' →
          apply-twice-dependent-universal-property-trunc-Set'
            { B = λ _ → cocycle-Ab X A n}
            ( λ b b' →
              set-Prop
                ( Id-Prop
                  ( set-cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
                  ( map-cohomology-Ab-product-𝕊¹ X A n
                    ( add-Ab
                        ( cohomology-Ab X A (succ-ℕ n))
                        ( class-cocycle-Ab X A (succ-ℕ n) β)
                        ( class-cocycle-Ab X A (succ-ℕ n) β') ,
                      add-Ab (cohomology-Ab X A n) b b'))
                  ( add-Ab
                    ( cohomology-Ab (X × 𝕊¹) A (succ-ℕ n))
                    ( map-cohomology-Ab-product-𝕊¹ X A n
                      ( class-cocycle-Ab X A (succ-ℕ n) β , b))
                    ( map-cohomology-Ab-product-𝕊¹ X A n
                      ( class-cocycle-Ab X A (succ-ℕ n) β' , b')))))
            ( λ w w' →
              ( ap
                ( map-cohomology-Ab-product-𝕊¹ X A n)
                ( eq-pair
                  ( compute-mul-trunc-Ω
                    ( function-Pointed-Type X
                      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
                    ( β)
                    ( β'))
                  ( compute-mul-trunc-Ω
                    ( function-Pointed-Type X
                      ( eilenberg-mac-lane-space-Ab A n))
                    ( w)
                    ( w')))) ∙
              ( compute-class-map-cohomology-Ab-product-𝕊¹ X A n
                ( β ∙ β')
                ( w ∙ w')) ∙
              ( ap
                ( class-cocycle-Ab (X × 𝕊¹) A (succ-ℕ n))
                ( preserves-mul-map-cocycle-Ab-product-𝕊¹ X A n β β' w w')) ∙
              ( inv
                ( compute-mul-trunc-Ω
                  ( function-Pointed-Type (X × 𝕊¹)
                    ( eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
                  ( map-cocycle-Ab-product-𝕊¹ X A n (β , w))
                  ( map-cocycle-Ab-product-𝕊¹ X A n (β' , w')))) ∙
              ( inv
                ( ap-binary
                  ( add-Ab (cohomology-Ab (X × 𝕊¹) A (succ-ℕ n)))
                  ( compute-class-map-cohomology-Ab-product-𝕊¹ X A n β w)
                  ( compute-class-map-cohomology-Ab-product-𝕊¹ X A n β' w')))))
```

### The splitting map of a product with the circle is natural in the type

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  abstract
    naturality-precomp-map-cohomology-Ab-product-𝕊¹ :
      (a : type-cohomology-Ab X A (succ-ℕ n)) (b : type-cohomology-Ab X A n) →
      map-precomp-cohomology-Ab (map-product h (id {A = 𝕊¹})) A (succ-ℕ n)
        ( map-cohomology-Ab-product-𝕊¹ X A n (a , b)) ＝
      map-cohomology-Ab-product-𝕊¹ X' A n
        ( map-precomp-cohomology-Ab h A (succ-ℕ n) a ,
          map-precomp-cohomology-Ab h A n b)
    naturality-precomp-map-cohomology-Ab-product-𝕊¹ =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → cocycle-Ab X A n}
        ( λ a b →
          set-Prop
            ( Id-Prop
              ( set-cohomology-Ab (X' × 𝕊¹) A (succ-ℕ n))
              ( map-precomp-cohomology-Ab
                ( map-product h (id {A = 𝕊¹}))
                ( A)
                ( succ-ℕ n)
                ( map-cohomology-Ab-product-𝕊¹ X A n (a , b)))
              ( map-cohomology-Ab-product-𝕊¹ X' A n
                ( map-precomp-cohomology-Ab h A (succ-ℕ n) a ,
                  map-precomp-cohomology-Ab h A n b))))
        ( λ β w →
          ( ap
            ( map-precomp-cohomology-Ab
              ( map-product h (id {A = 𝕊¹}))
              ( A)
              ( succ-ℕ n))
            ( compute-class-map-cohomology-Ab-product-𝕊¹ X A n β w)) ∙
          ( compute-class-map-precomp-cohomology-Ab
            ( map-product h (id {A = 𝕊¹}))
            ( A)
            ( succ-ℕ n)
            ( map-cocycle-Ab-product-𝕊¹ X A n (β , w))) ∙
          ( ap
            ( class-cocycle-Ab (X' × 𝕊¹) A (succ-ℕ n))
            ( naturality-precomp-map-cocycle-Ab-product-𝕊¹ h A n β w)) ∙
          ( inv
            ( compute-class-map-cohomology-Ab-product-𝕊¹ X' A n
              ( map-precomp-cocycle-Ab h A (succ-ℕ n) β)
              ( map-precomp-cocycle-Ab h A n w))) ∙
          ( inv
            ( ap
              ( map-cohomology-Ab-product-𝕊¹ X' A n)
              ( eq-pair
                ( compute-class-map-precomp-cohomology-Ab h A (succ-ℕ n) β)
                ( compute-class-map-precomp-cohomology-Ab h A n w)))))
```

### The splitting map of a product with the circle is natural in the abelian group

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  abstract
    naturality-hom-map-cohomology-Ab-product-𝕊¹ :
      (a : type-cohomology-Ab X A (succ-ℕ n)) (b : type-cohomology-Ab X A n) →
      map-hom-cohomology-Ab (X × 𝕊¹) A B φ (succ-ℕ n)
        ( map-cohomology-Ab-product-𝕊¹ X A n (a , b)) ＝
      map-cohomology-Ab-product-𝕊¹ X B n
        ( map-hom-cohomology-Ab X A B φ (succ-ℕ n) a ,
          map-hom-cohomology-Ab X A B φ n b)
    naturality-hom-map-cohomology-Ab-product-𝕊¹ =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → cocycle-Ab X A n}
        ( λ a b →
          set-Prop
            ( Id-Prop
              ( set-cohomology-Ab (X × 𝕊¹) B (succ-ℕ n))
              ( map-hom-cohomology-Ab (X × 𝕊¹) A B φ (succ-ℕ n)
                ( map-cohomology-Ab-product-𝕊¹ X A n (a , b)))
              ( map-cohomology-Ab-product-𝕊¹ X B n
                ( map-hom-cohomology-Ab X A B φ (succ-ℕ n) a ,
                  map-hom-cohomology-Ab X A B φ n b))))
        ( λ β w →
          ( ap
            ( map-hom-cohomology-Ab (X × 𝕊¹) A B φ (succ-ℕ n))
            ( compute-class-map-cohomology-Ab-product-𝕊¹ X A n β w)) ∙
          ( compute-class-map-hom-cohomology-Ab (X × 𝕊¹) A B φ (succ-ℕ n)
            ( map-cocycle-Ab-product-𝕊¹ X A n (β , w))) ∙
          ( ap
            ( class-cocycle-Ab (X × 𝕊¹) B (succ-ℕ n))
            ( naturality-hom-map-cocycle-Ab-product-𝕊¹ X A B φ n β w)) ∙
          ( inv
            ( compute-class-map-cohomology-Ab-product-𝕊¹ X B n
              ( map-hom-cocycle-Ab X A B φ (succ-ℕ n) β)
              ( map-hom-cocycle-Ab X A B φ n w))) ∙
          ( inv
            ( ap
              ( map-cohomology-Ab-product-𝕊¹ X B n)
              ( eq-pair
                ( compute-class-map-hom-cohomology-Ab X A B φ (succ-ℕ n) β)
                ( compute-class-map-hom-cohomology-Ab X A B φ n w)))))
```

### The equivalence `Hⁿ⁺¹(X ; A) ≃ ║X → K(A , n+1)║₀` is natural in the type

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  abstract
    naturality-precomp-map-equiv-trunc-map-cohomology-Ab-succ :
      (e : type-cohomology-Ab X A (succ-ℕ n)) →
      map-equiv
        ( equiv-trunc-map-cohomology-Ab-succ X' A n)
        ( map-precomp-cohomology-Ab h A (succ-ℕ n) e) ＝
      map-trunc-Set
        ( precomp h (type-eilenberg-mac-lane-space-Ab A n))
        ( map-equiv (equiv-trunc-map-cohomology-Ab-succ X A n) e)
    naturality-precomp-map-equiv-trunc-map-cohomology-Ab-succ =
      apply-dependent-universal-property-trunc-Set'
        ( λ e →
          set-Prop
            ( Id-Prop
              ( trunc-Set (X' → type-eilenberg-mac-lane-space-Ab A n))
              ( map-equiv
                ( equiv-trunc-map-cohomology-Ab-succ X' A n)
                ( map-precomp-cohomology-Ab h A (succ-ℕ n) e))
              ( map-trunc-Set
                ( precomp h (type-eilenberg-mac-lane-space-Ab A n))
                ( map-equiv (equiv-trunc-map-cohomology-Ab-succ X A n) e))))
        ( λ w →
          ( ap
            ( map-equiv (equiv-trunc-map-cohomology-Ab-succ X' A n))
            ( compute-class-map-precomp-cohomology-Ab h A (succ-ℕ n) w)) ∙
          ( naturality-unit-trunc-Set
            ( map-equiv (equiv-map-cocycle-Ab-succ X' A n))
            ( map-precomp-cocycle-Ab h A (succ-ℕ n) w)) ∙
          ( ap
            ( unit-trunc-Set)
            ( naturality-precomp-map-equiv-map-cocycle-Ab-succ h A n w)) ∙
          ( inv
            ( naturality-unit-trunc-Set
              ( precomp h (type-eilenberg-mac-lane-space-Ab A n))
              ( map-equiv (equiv-map-cocycle-Ab-succ X A n) w))) ∙
          ( ap
            ( map-trunc-Set
              ( precomp h (type-eilenberg-mac-lane-space-Ab A n)))
            ( inv
              ( naturality-unit-trunc-Set
                ( map-equiv (equiv-map-cocycle-Ab-succ X A n))
                ( w)))))
```

### The equivalence `Hⁿ⁺¹(X ; A) ≃ ║X → K(A , n+1)║₀` is natural in the abelian group

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  abstract
    naturality-hom-map-equiv-trunc-map-cohomology-Ab-succ :
      (e : type-cohomology-Ab X A (succ-ℕ n)) →
      map-equiv
        ( equiv-trunc-map-cohomology-Ab-succ X B n)
        ( map-hom-cohomology-Ab X A B φ (succ-ℕ n) e) ＝
      map-trunc-Set
        ( postcomp X (map-hom-eilenberg-mac-lane-space-Ab A B φ n))
        ( map-equiv (equiv-trunc-map-cohomology-Ab-succ X A n) e)
    naturality-hom-map-equiv-trunc-map-cohomology-Ab-succ =
      apply-dependent-universal-property-trunc-Set'
        ( λ e →
          set-Prop
            ( Id-Prop
              ( trunc-Set (X → type-eilenberg-mac-lane-space-Ab B n))
              ( map-equiv
                ( equiv-trunc-map-cohomology-Ab-succ X B n)
                ( map-hom-cohomology-Ab X A B φ (succ-ℕ n) e))
              ( map-trunc-Set
                ( postcomp X (map-hom-eilenberg-mac-lane-space-Ab A B φ n))
                ( map-equiv (equiv-trunc-map-cohomology-Ab-succ X A n) e))))
        ( λ w →
          ( ap
            ( map-equiv (equiv-trunc-map-cohomology-Ab-succ X B n))
            ( compute-class-map-hom-cohomology-Ab X A B φ (succ-ℕ n) w)) ∙
          ( naturality-unit-trunc-Set
            ( map-equiv (equiv-map-cocycle-Ab-succ X B n))
            ( map-hom-cocycle-Ab X A B φ (succ-ℕ n) w)) ∙
          ( ap
            ( unit-trunc-Set)
            ( naturality-hom-map-equiv-map-cocycle-Ab-succ X A B φ n w)) ∙
          ( inv
            ( naturality-unit-trunc-Set
              ( postcomp X (map-hom-eilenberg-mac-lane-space-Ab A B φ n))
              ( map-equiv (equiv-map-cocycle-Ab-succ X A n) w))) ∙
          ( ap
            ( map-trunc-Set
              ( postcomp X (map-hom-eilenberg-mac-lane-space-Ab A B φ n)))
            ( inv
              ( naturality-unit-trunc-Set
                ( map-equiv (equiv-map-cocycle-Ab-succ X A n))
                ( w)))))
```

### The equivalence `Hⁿ⁺¹(X ; A) ≃ ║X → K(A , n+1)║₀` at zero

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  abstract
    compute-zero-map-equiv-trunc-map-cohomology-Ab-succ :
      map-equiv
        ( equiv-trunc-map-cohomology-Ab-succ X A n)
        ( zero-Ab (cohomology-Ab X A (succ-ℕ n))) ＝
      unit-trunc-Set (map-equiv (equiv-map-cocycle-Ab-succ X A n) refl)
    compute-zero-map-equiv-trunc-map-cohomology-Ab-succ =
      naturality-unit-trunc-Set
        ( map-equiv (equiv-map-cocycle-Ab-succ X A n))
        ( refl)
```
