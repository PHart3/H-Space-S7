# Cocycles with coefficients in abelian groups

```agda
module synthetic-homotopy-theory.cocycles-with-coefficients-in-abelian-groups where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-squares-of-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-cartesian-product-types
open import foundation.identity-types
open import foundation.postcomposition-functions
open import foundation.transposition-identifications-along-equivalences
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups

open import structured-types.dependent-products-pointed-types
open import structured-types.pointed-equivalences

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.functoriality-loop-spaces
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-function-types
open import synthetic-homotopy-theory.loop-spaces-function-types-products-with-circle
open import synthetic-homotopy-theory.mayer-vietoris-sequences
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

Consider a type `X`, an [abelian group](group-theory.abelian-groups.md) `A` and
a [natural number](elementary-number-theory.natural-numbers.md) `n`. The type
of
{{#concept "`n`-cocycles" Disambiguation="on a type with coefficients in an abelian group" Agda=cocycle-Ab}}
on `X` with coefficients in `A` is the
[loop space of the function type](synthetic-homotopy-theory.loop-spaces-function-types.md)

```text
  Zⁿ(X ; A) := Ω (X → K(A , n+1))
```

into the
[Eilenberg–Mac Lane space](synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups.md)
`K(A , n+1)`, pointed at the constant map. Its operation is concatenation of
loops, which is commutative. The type `Zⁿ⁺¹(X ; A)` is
[equivalent](foundation-core.equivalences.md) to the type of maps
`X → K(A , n+1)` and `Z⁰(X ; A)` is equivalent to the type of maps `X → A`.
The
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
of `X` are the [set truncations](foundation.set-truncations.md) of the types
`Zⁿ(X ; A)`. In this file we construct the maps of the Mayer–Vietoris sequence
on cocycles, before truncating.

For a [pushout](synthetic-homotopy-theory.universal-property-pushouts.md) `X`
of a span `A' <- S -> B'`, the
[Mayer–Vietoris sequence](synthetic-homotopy-theory.mayer-vietoris-sequences.md)
gives a connecting map `δ : Zⁿ(S ; A) → Zⁿ⁺¹(X ; A)`. Furthermore, there is an
equivalence

```text
  Zⁿ⁺¹(X ; A) × Zⁿ(X ; A) ≃ Zⁿ⁺¹(X × 𝕊¹ ; A).
```

Both constructions preserve concatenation and are natural in `A` and in the
spaces involved.

## Definitions

### Cocycles with coefficients in an abelian group

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  cocycle-Ab : UU (l1 ⊔ lsuc l2)
  cocycle-Ab =
    type-Ω (function-Pointed-Type X (eilenberg-mac-lane-space-Ab A n))

  commutative-concat-cocycle-Ab :
    (p q : cocycle-Ab) → p ∙ q ＝ q ∙ p
  commutative-concat-cocycle-Ab =
    commutative-concat-Ω-function-Pointed-Type X
      ( eilenberg-mac-lane-space-Ab A n)
      ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab A n)
```

### The action of maps on cocycles

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  map-precomp-cocycle-Ab : cocycle-Ab X A n → cocycle-Ab X' A n
  map-precomp-cocycle-Ab =
    map-Ω-precomp-function-Pointed-Type h (eilenberg-mac-lane-space-Ab A n)
```

### The action of homomorphisms of abelian groups on cocycles

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  map-hom-cocycle-Ab : cocycle-Ab X A n → cocycle-Ab X B n
  map-hom-cocycle-Ab =
    map-Ω-postcomp-function-Pointed-Type X
      ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ n)
```

### The difference map

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3}
  (f : S → A') (g : S → B') (A : Ab l4) (n : ℕ)
  where

  difference-map-cocycle-Ab :
    cocycle-Ab A' A n → cocycle-Ab B' A n → cocycle-Ab S A n
  difference-map-cocycle-Ab =
    difference-map-Ω-mayer-vietoris f g (eilenberg-mac-lane-space-Ab A n)
```

### The equivalence `Ω (X → Ω K(A , n+2)) ≃ Zⁿ(X ; A)`

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  map-Ω-cocycle-Ab :
    type-Ω
      ( function-Pointed-Type X
        ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))) →
    cocycle-Ab X A n
  map-Ω-cocycle-Ab =
    map-Ω-postcomp-function-Pointed-Type X
      ( pointed-map-pointed-equiv
        ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))

  is-equiv-map-Ω-cocycle-Ab : is-equiv map-Ω-cocycle-Ab
  is-equiv-map-Ω-cocycle-Ab =
    is-equiv-map-equiv
      ( equiv-Ω-postcomp-function-Pointed-Type X
        ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))

  equiv-Ω-cocycle-Ab :
    type-Ω
      ( function-Pointed-Type X
        ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))) ≃
    cocycle-Ab X A n
  pr1 equiv-Ω-cocycle-Ab = map-Ω-cocycle-Ab
  pr2 equiv-Ω-cocycle-Ab = is-equiv-map-Ω-cocycle-Ab

  map-inv-Ω-cocycle-Ab :
    cocycle-Ab X A n →
    type-Ω
      ( function-Pointed-Type X (Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n))))
  map-inv-Ω-cocycle-Ab = map-inv-equiv equiv-Ω-cocycle-Ab
```

### The connecting map of a pushout

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c) (A : Ab l5) (n : ℕ)
  where

  connecting-map-cocycle-Ab :
    cocycle-Ab S A n → cocycle-Ab X A (succ-ℕ n)
  connecting-map-cocycle-Ab w =
    connecting-map-Ω-mayer-vietoris f g c
      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( up-c)
      ( map-inv-Ω-cocycle-Ab S A n w)
```

### The splitting map of a product with the circle

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  map-cocycle-Ab-product-𝕊¹ :
    cocycle-Ab X A (succ-ℕ n) × cocycle-Ab X A n →
    cocycle-Ab (X × 𝕊¹) A (succ-ℕ n)
  map-cocycle-Ab-product-𝕊¹ =
    map-Ω-function-product-𝕊¹ X (eilenberg-mac-lane-space-Ab A (succ-ℕ n)) ∘
    map-product id (map-inv-Ω-cocycle-Ab X A n)
```

## Properties

### Cocycles are maps into Eilenberg–Mac Lane spaces

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2)
  where

  equiv-map-cocycle-Ab-zero : cocycle-Ab X A 0 ≃ (X → type-Ab A)
  equiv-map-cocycle-Ab-zero =
    ( equiv-postcomp X
      ( equiv-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A 0)) ∘e
    ( equiv-htpy-eq-Ω-function-Pointed-Type X
      ( eilenberg-mac-lane-space-Ab A 0))

  equiv-map-cocycle-Ab-succ :
    (n : ℕ) →
    cocycle-Ab X A (succ-ℕ n) ≃ (X → type-eilenberg-mac-lane-space-Ab A n)
  equiv-map-cocycle-Ab-succ n =
    ( equiv-postcomp X
      ( equiv-pointed-equiv
        ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))) ∘e
    ( equiv-htpy-eq-Ω-function-Pointed-Type X
      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
```

### The equivalence `Ω (X → Ω K(A , n+2)) ≃ Zⁿ(X ; A)` preserves concatenation

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  preserves-mul-map-inv-Ω-cocycle-Ab :
    (w w' : cocycle-Ab X A n) →
    map-inv-Ω-cocycle-Ab X A n (w ∙ w') ＝
    map-inv-Ω-cocycle-Ab X A n w ∙ map-inv-Ω-cocycle-Ab X A n w'
  preserves-mul-map-inv-Ω-cocycle-Ab w w' =
    map-eq-transpose-equiv-inv
      ( equiv-Ω-cocycle-Ab X A n)
      ( inv
        ( ( preserves-mul-map-Ω
            ( pointed-map-postcomp-function-Pointed-Type X
              ( pointed-map-pointed-equiv
                ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n)))
            { map-inv-Ω-cocycle-Ab X A n w}
            { map-inv-Ω-cocycle-Ab X A n w'}) ∙
          ( ap-binary
            ( _∙_)
            ( is-section-map-inv-equiv (equiv-Ω-cocycle-Ab X A n) w)
            ( is-section-map-inv-equiv (equiv-Ω-cocycle-Ab X A n) w'))))
```

### The equivalence `Ω (X → Ω K(A , n+2)) ≃ Zⁿ(X ; A)` is natural in `X`

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  naturality-precomp-map-inv-Ω-cocycle-Ab :
    (w : cocycle-Ab X A n) →
    map-Ω-precomp-function-Pointed-Type h
      ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
      ( map-inv-Ω-cocycle-Ab X A n w) ＝
    map-inv-Ω-cocycle-Ab X' A n (map-precomp-cocycle-Ab h A n w)
  naturality-precomp-map-inv-Ω-cocycle-Ab w =
    map-eq-transpose-equiv
      ( equiv-Ω-cocycle-Ab X' A n)
      ( ( coherence-square-map-Ω-precomp-postcomp-function-Pointed-Type h
          ( pointed-map-pointed-equiv
            ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
          ( map-inv-Ω-cocycle-Ab X A n w)) ∙
        ( ap
          ( map-precomp-cocycle-Ab h A n)
          ( is-section-map-inv-equiv (equiv-Ω-cocycle-Ab X A n) w)))
```

### The equivalence `Ω (X → Ω K(A , n+2)) ≃ Zⁿ(X ; A)` is natural in `A`

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  naturality-hom-map-Ω-cocycle-Ab :
    ( w :
      type-Ω
        ( function-Pointed-Type X
          ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n))))) →
    map-Ω-cocycle-Ab X B n
      ( map-Ω-postcomp-function-Pointed-Type X
        ( pointed-map-Ω
          ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ (succ-ℕ n)))
        ( w)) ＝
    map-hom-cocycle-Ab X A B φ n (map-Ω-cocycle-Ab X A n w)
  naturality-hom-map-Ω-cocycle-Ab w =
    ( inv
      ( preserves-comp-map-Ω-postcomp-function-Pointed-Type X
        ( pointed-map-pointed-equiv
          ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab B n))
        ( pointed-map-Ω
          ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ (succ-ℕ n)))
        ( w))) ∙
    ( ap
      ( λ t → map-Ω-postcomp-function-Pointed-Type X t w)
      ( naturality-pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A B φ n)) ∙
    ( preserves-comp-map-Ω-postcomp-function-Pointed-Type X
      ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ n)
      ( pointed-map-pointed-equiv
        ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
      ( w))

  naturality-hom-map-inv-Ω-cocycle-Ab :
    (w : cocycle-Ab X A n) →
    map-Ω-postcomp-function-Pointed-Type X
      ( pointed-map-Ω
        ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ (succ-ℕ n)))
      ( map-inv-Ω-cocycle-Ab X A n w) ＝
    map-inv-Ω-cocycle-Ab X B n (map-hom-cocycle-Ab X A B φ n w)
  naturality-hom-map-inv-Ω-cocycle-Ab w =
    map-eq-transpose-equiv
      ( equiv-Ω-cocycle-Ab X B n)
      ( ( naturality-hom-map-Ω-cocycle-Ab
          ( map-inv-Ω-cocycle-Ab X A n w)) ∙
        ( ap
          ( map-hom-cocycle-Ab X A B φ n)
          ( is-section-map-inv-equiv (equiv-Ω-cocycle-Ab X A n) w)))
```

### The equivalence `Ω (X → Ω K(A , n+2)) ≃ Zⁿ(X ; A)` is compatible with difference maps

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3}
  (f : S → A') (g : S → B') (A : Ab l4) (n : ℕ)
  where

  compute-map-Ω-cocycle-Ab-difference-map :
    ( α :
      type-Ω
        ( function-Pointed-Type A'
          ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))))
    ( β :
      type-Ω
        ( function-Pointed-Type B'
          ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n))))) →
    map-Ω-cocycle-Ab S A n
      ( difference-map-Ω-mayer-vietoris f g
        ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
        ( α)
        ( β)) ＝
    difference-map-cocycle-Ab f g A n
      ( map-Ω-cocycle-Ab A' A n α)
      ( map-Ω-cocycle-Ab B' A n β)
  compute-map-Ω-cocycle-Ab-difference-map α β =
    ( preserves-mul-map-Ω
      ( pointed-map-postcomp-function-Pointed-Type S
        ( pointed-map-pointed-equiv
          ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n)))
      { inv
        ( map-Ω-precomp-function-Pointed-Type f
          ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
          ( α))}
      { map-Ω-precomp-function-Pointed-Type g
        ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
        ( β)}) ∙
    ( ap-binary
      ( _∙_)
      ( ( preserves-inv-map-Ω
          ( pointed-map-postcomp-function-Pointed-Type S
            ( pointed-map-pointed-equiv
              ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n)))
          ( map-Ω-precomp-function-Pointed-Type f
            ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
            ( α))) ∙
        ( ap
          ( inv)
          ( coherence-square-map-Ω-precomp-postcomp-function-Pointed-Type f
            ( pointed-map-pointed-equiv
              ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
            ( α))))
      ( coherence-square-map-Ω-precomp-postcomp-function-Pointed-Type g
        ( pointed-map-pointed-equiv
          ( pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
        ( β)))

  compute-map-inv-Ω-cocycle-Ab-difference-map :
    (α : cocycle-Ab A' A n) (β : cocycle-Ab B' A n) →
    map-inv-Ω-cocycle-Ab S A n (difference-map-cocycle-Ab f g A n α β) ＝
    difference-map-Ω-mayer-vietoris f g
      ( Ω (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
      ( map-inv-Ω-cocycle-Ab A' A n α)
      ( map-inv-Ω-cocycle-Ab B' A n β)
  compute-map-inv-Ω-cocycle-Ab-difference-map α β =
    map-eq-transpose-equiv-inv
      ( equiv-Ω-cocycle-Ab S A n)
      ( inv
        ( ( compute-map-Ω-cocycle-Ab-difference-map
            ( map-inv-Ω-cocycle-Ab A' A n α)
            ( map-inv-Ω-cocycle-Ab B' A n β)) ∙
          ( ap-binary
            ( difference-map-cocycle-Ab f g A n)
            ( is-section-map-inv-equiv (equiv-Ω-cocycle-Ab A' A n) α)
            ( is-section-map-inv-equiv (equiv-Ω-cocycle-Ab B' A n) β))))
```

### The connecting map preserves concatenation

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c) (A : Ab l5) (n : ℕ)
  where

  preserves-mul-connecting-map-cocycle-Ab :
    (w w' : cocycle-Ab S A n) →
    connecting-map-cocycle-Ab f g c up-c A n (w ∙ w') ＝
    connecting-map-cocycle-Ab f g c up-c A n w ∙
    connecting-map-cocycle-Ab f g c up-c A n w'
  preserves-mul-connecting-map-cocycle-Ab w w' =
    ( ap
      ( connecting-map-Ω-mayer-vietoris f g c
        ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
        ( up-c))
      ( preserves-mul-map-inv-Ω-cocycle-Ab S A n w w')) ∙
    ( preserves-mul-connecting-map-Ω-mayer-vietoris f g c
      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( up-c)
      ( map-inv-Ω-cocycle-Ab S A n w)
      ( map-inv-Ω-cocycle-Ab S A n w'))
```

### The Mayer–Vietoris sequence is exact at `Zⁿ(S ; A)`

```agda
  is-refl-connecting-map-difference-map-cocycle-Ab :
    (α : cocycle-Ab A' A n) (β : cocycle-Ab B' A n) →
    connecting-map-cocycle-Ab f g c up-c A n
      ( difference-map-cocycle-Ab f g A n α β) ＝
    refl
  is-refl-connecting-map-difference-map-cocycle-Ab α β =
    ( ap
      ( connecting-map-Ω-mayer-vietoris f g c
        ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
        ( up-c))
      ( compute-map-inv-Ω-cocycle-Ab-difference-map f g A n α β)) ∙
    ( is-refl-connecting-map-difference-map-Ω-mayer-vietoris f g c
      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( up-c)
      ( map-inv-Ω-cocycle-Ab A' A n α)
      ( map-inv-Ω-cocycle-Ab B' A n β))

  module _
    (w : cocycle-Ab S A n)
    (r : connecting-map-cocycle-Ab f g c up-c A n w ＝ refl)
    where

    left-cocycle-is-refl-connecting-map-cocycle-Ab : cocycle-Ab A' A n
    left-cocycle-is-refl-connecting-map-cocycle-Ab =
      map-Ω-cocycle-Ab A' A n
        ( left-loop-is-refl-connecting-map-Ω-mayer-vietoris f g c
          ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
          ( up-c)
          ( map-inv-Ω-cocycle-Ab S A n w)
          ( r))

    right-cocycle-is-refl-connecting-map-cocycle-Ab : cocycle-Ab B' A n
    right-cocycle-is-refl-connecting-map-cocycle-Ab =
      map-Ω-cocycle-Ab B' A n
        ( right-loop-is-refl-connecting-map-Ω-mayer-vietoris f g c
          ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
          ( up-c)
          ( map-inv-Ω-cocycle-Ab S A n w)
          ( r))

    compute-difference-map-is-refl-connecting-map-cocycle-Ab :
      difference-map-cocycle-Ab f g A n
        ( left-cocycle-is-refl-connecting-map-cocycle-Ab)
        ( right-cocycle-is-refl-connecting-map-cocycle-Ab) ＝
      w
    compute-difference-map-is-refl-connecting-map-cocycle-Ab =
      ( inv
        ( compute-map-Ω-cocycle-Ab-difference-map f g A n
          ( left-loop-is-refl-connecting-map-Ω-mayer-vietoris f g c
            ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
            ( up-c)
            ( map-inv-Ω-cocycle-Ab S A n w)
            ( r))
          ( right-loop-is-refl-connecting-map-Ω-mayer-vietoris f g c
            ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
            ( up-c)
            ( map-inv-Ω-cocycle-Ab S A n w)
            ( r)))) ∙
      ( ap
        ( map-Ω-cocycle-Ab S A n)
        ( compute-difference-map-is-refl-connecting-map-Ω-mayer-vietoris f g c
          ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
          ( up-c)
          ( map-inv-Ω-cocycle-Ab S A n w)
          ( r))) ∙
      ( is-section-map-inv-equiv (equiv-Ω-cocycle-Ab S A n) w)
```

### Cocycles in `Zⁿ⁺¹(X ; A)` with trivial restrictions are in the image of the connecting map

```agda
  module _
    (let i = horizontal-map-cocone f g c)
    (let j = vertical-map-cocone f g c)
    (e : cocycle-Ab X A (succ-ℕ n))
    (r : map-precomp-cocycle-Ab i A (succ-ℕ n) e ＝ refl)
    (r' : map-precomp-cocycle-Ab j A (succ-ℕ n) e ＝ refl)
    where

    cocycle-is-refl-restriction-cocycle-Ab : cocycle-Ab S A n
    cocycle-is-refl-restriction-cocycle-Ab =
      map-Ω-cocycle-Ab S A n
        ( loop-fiber-is-refl-restriction-mayer-vietoris f g c
          ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
          ( up-c)
          ( e)
          ( r)
          ( r'))

    compute-connecting-map-cocycle-is-refl-restriction-cocycle-Ab :
      connecting-map-cocycle-Ab f g c up-c A n
        ( cocycle-is-refl-restriction-cocycle-Ab) ＝
      e
    compute-connecting-map-cocycle-is-refl-restriction-cocycle-Ab =
      ( ap
        ( connecting-map-Ω-mayer-vietoris f g c
          ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
          ( up-c))
        ( is-retraction-map-inv-equiv (equiv-Ω-cocycle-Ab S A n) _)) ∙
      ( compute-connecting-map-loop-fiber-is-refl-restriction-mayer-vietoris
        f g c
        ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
        ( up-c)
        ( e)
        ( r)
        ( r'))
```

### The connecting map is natural in the abelian group

```agda
module _
  {l1 l2 l3 l4 l5 l6 : Level} {S : UU l1} {A' : UU l2} {B' : UU l3} {X : UU l4}
  (f : S → A') (g : S → B') (c : cocone f g X)
  (up-c : universal-property-pushout f g c)
  (A : Ab l5) (B : Ab l6) (φ : hom-Ab A B) (n : ℕ)
  where

  naturality-hom-connecting-map-cocycle-Ab :
    (w : cocycle-Ab S A n) →
    map-hom-cocycle-Ab X A B φ (succ-ℕ n)
      ( connecting-map-cocycle-Ab f g c up-c A n w) ＝
    connecting-map-cocycle-Ab f g c up-c B n
      ( map-hom-cocycle-Ab S A B φ n w)
  naturality-hom-connecting-map-cocycle-Ab w =
    ( naturality-postcomp-connecting-map-Ω-mayer-vietoris f g c up-c
      ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ (succ-ℕ n))
      ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab B (succ-ℕ n))
      ( map-inv-Ω-cocycle-Ab S A n w)) ∙
    ( ap
      ( connecting-map-Ω-mayer-vietoris f g c
        ( eilenberg-mac-lane-space-Ab B (succ-ℕ n))
        ( up-c))
      ( naturality-hom-map-inv-Ω-cocycle-Ab S A B φ n w))
```

### The connecting map is natural in morphisms of spans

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

  naturality-precomp-connecting-map-cocycle-Ab :
    (w : cocycle-Ab S A n) →
    map-precomp-cocycle-Ab m A (succ-ℕ n)
      ( connecting-map-cocycle-Ab f g c up-c A n w) ＝
    connecting-map-cocycle-Ab f' g' c' up-c' A n
      ( map-precomp-cocycle-Ab k A n w)
  naturality-precomp-connecting-map-cocycle-Ab w =
    ( naturality-precomp-connecting-map-Ω-mayer-vietoris
      f g c up-c f' g' c' up-c' i j k coh-l coh-r m H
      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( map-inv-Ω-cocycle-Ab S A n w)) ∙
    ( ap
      ( connecting-map-Ω-mayer-vietoris f' g' c'
        ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
        ( up-c'))
      ( naturality-precomp-map-inv-Ω-cocycle-Ab k A n w))
```

### The splitting map of a product with the circle is an equivalence

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  is-equiv-map-cocycle-Ab-product-𝕊¹ :
    is-equiv (map-cocycle-Ab-product-𝕊¹ X A n)
  is-equiv-map-cocycle-Ab-product-𝕊¹ =
    is-equiv-comp
      ( map-Ω-function-product-𝕊¹ X (eilenberg-mac-lane-space-Ab A (succ-ℕ n)))
      ( map-product id (map-inv-Ω-cocycle-Ab X A n))
      ( is-equiv-map-product id
        ( map-inv-Ω-cocycle-Ab X A n)
        ( is-equiv-id)
        ( is-equiv-map-inv-equiv (equiv-Ω-cocycle-Ab X A n)))
      ( is-equiv-map-Ω-function-product-𝕊¹ X
        ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
        ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n)))

  equiv-cocycle-Ab-product-𝕊¹ :
    cocycle-Ab X A (succ-ℕ n) × cocycle-Ab X A n ≃
    cocycle-Ab (X × 𝕊¹) A (succ-ℕ n)
  pr1 equiv-cocycle-Ab-product-𝕊¹ = map-cocycle-Ab-product-𝕊¹ X A n
  pr2 equiv-cocycle-Ab-product-𝕊¹ = is-equiv-map-cocycle-Ab-product-𝕊¹
```

### The splitting map of a product with the circle preserves concatenation

```agda
  preserves-mul-map-cocycle-Ab-product-𝕊¹ :
    (β β' : cocycle-Ab X A (succ-ℕ n)) (w w' : cocycle-Ab X A n) →
    map-cocycle-Ab-product-𝕊¹ X A n (β ∙ β' , w ∙ w') ＝
    map-cocycle-Ab-product-𝕊¹ X A n (β , w) ∙
    map-cocycle-Ab-product-𝕊¹ X A n (β' , w')
  preserves-mul-map-cocycle-Ab-product-𝕊¹ β β' w w' =
    ( ap
      ( λ t →
        map-Ω-function-product-𝕊¹ X
          ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
          ( β ∙ β' , t))
      ( preserves-mul-map-inv-Ω-cocycle-Ab X A n w w')) ∙
    ( preserves-mul-map-Ω-function-product-𝕊¹ X
      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( β)
      ( β')
      ( map-inv-Ω-cocycle-Ab X A n w)
      ( map-inv-Ω-cocycle-Ab X A n w'))
```

### The splitting map of a product with the circle is natural in the type

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  naturality-precomp-map-cocycle-Ab-product-𝕊¹ :
    (β : cocycle-Ab X A (succ-ℕ n)) (w : cocycle-Ab X A n) →
    map-precomp-cocycle-Ab (map-product h (id {A = 𝕊¹})) A (succ-ℕ n)
      ( map-cocycle-Ab-product-𝕊¹ X A n (β , w)) ＝
    map-cocycle-Ab-product-𝕊¹ X' A n
      ( map-precomp-cocycle-Ab h A (succ-ℕ n) β ,
        map-precomp-cocycle-Ab h A n w)
  naturality-precomp-map-cocycle-Ab-product-𝕊¹ β w =
    ( naturality-precomp-map-Ω-function-product-𝕊¹ h
      ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab A (succ-ℕ n))
      ( β)
      ( map-inv-Ω-cocycle-Ab X A n w)) ∙
    ( ap
      ( λ t →
        map-Ω-function-product-𝕊¹ X'
          ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
          ( map-precomp-cocycle-Ab h A (succ-ℕ n) β , t))
      ( naturality-precomp-map-inv-Ω-cocycle-Ab h A n w))
```

### The splitting map of a product with the circle is natural in the abelian group

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  naturality-hom-map-cocycle-Ab-product-𝕊¹ :
    (β : cocycle-Ab X A (succ-ℕ n)) (w : cocycle-Ab X A n) →
    map-hom-cocycle-Ab (X × 𝕊¹) A B φ (succ-ℕ n)
      ( map-cocycle-Ab-product-𝕊¹ X A n (β , w)) ＝
    map-cocycle-Ab-product-𝕊¹ X B n
      ( map-hom-cocycle-Ab X A B φ (succ-ℕ n) β ,
        map-hom-cocycle-Ab X A B φ n w)
  naturality-hom-map-cocycle-Ab-product-𝕊¹ β w =
    ( naturality-postcomp-map-Ω-function-product-𝕊¹ X
      ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ (succ-ℕ n))
      ( commutative-concat-Ω-eilenberg-mac-lane-space-Ab B (succ-ℕ n))
      ( β)
      ( map-inv-Ω-cocycle-Ab X A n w)) ∙
    ( ap
      ( λ t →
        map-Ω-function-product-𝕊¹ X
          ( eilenberg-mac-lane-space-Ab B (succ-ℕ n))
          ( map-hom-cocycle-Ab X A B φ (succ-ℕ n) β , t))
      ( naturality-hom-map-inv-Ω-cocycle-Ab X A B φ n w))
```

### The equivalence `Zⁿ⁺¹(X ; A) ≃ (X → K(A , n+1))` is natural in the type

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {X' : UU l2} (h : X' → X) (A : Ab l3) (n : ℕ)
  where

  naturality-precomp-map-equiv-map-cocycle-Ab-succ :
    (w : cocycle-Ab X A (succ-ℕ n)) →
    map-equiv
      ( equiv-map-cocycle-Ab-succ X' A n)
      ( map-precomp-cocycle-Ab h A (succ-ℕ n) w) ＝
    map-equiv (equiv-map-cocycle-Ab-succ X A n) w ∘ h
  naturality-precomp-map-equiv-map-cocycle-Ab-succ w =
    eq-htpy
      ( λ x' →
        ap
          ( map-pointed-equiv (pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n))
          ( compute-htpy-eq-map-Ω-precomp-function-Pointed-Type h
            ( eilenberg-mac-lane-space-Ab A (succ-ℕ n))
            ( w)
            ( x')))
```

### The equivalence `Zⁿ⁺¹(X ; A) ≃ (X → K(A , n+1))` is natural in the abelian group

```agda
module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (n : ℕ)
  where

  naturality-hom-map-equiv-map-cocycle-Ab-succ :
    (w : cocycle-Ab X A (succ-ℕ n)) →
    map-equiv
      ( equiv-map-cocycle-Ab-succ X B n)
      ( map-hom-cocycle-Ab X A B φ (succ-ℕ n) w) ＝
    ( map-hom-eilenberg-mac-lane-space-Ab A B φ n) ∘
    ( map-equiv (equiv-map-cocycle-Ab-succ X A n) w)
  naturality-hom-map-equiv-map-cocycle-Ab-succ w =
    eq-htpy
      ( λ x →
        ( ap
          ( map-pointed-equiv (pointed-equiv-Ω-eilenberg-mac-lane-space-Ab B n))
          ( compute-htpy-eq-map-Ω-postcomp-function-Pointed-Type X
            ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ (succ-ℕ n))
            ( w)
            ( x))) ∙
        ( htpy-naturality-pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A B φ n
          ( htpy-eq w x)))
```
