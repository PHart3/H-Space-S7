# Cohomology of connected types

```agda
module synthetic-homotopy-theory.cohomology-connected-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.0-connected-types
open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.contractible-types
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.fibers-of-maps
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-propositional-truncation
open import foundation.functoriality-set-truncation
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.mere-equality
open import foundation.null-homotopic-maps
open import foundation.postcomposition-functions
open import foundation.precomposition-dependent-functions
open import foundation.propositional-truncations
open import foundation.set-truncations
open import foundation.sets
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups

open import structured-types.dependent-products-pointed-types
open import structured-types.pointed-equivalences
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cocycles-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.eilenberg-mac-lane-spaces-abelian-groups
open import synthetic-homotopy-theory.loop-spaces
open import synthetic-homotopy-theory.loop-spaces-function-types
open import synthetic-homotopy-theory.set-truncations-loop-spaces
```

</details>

## Idea

We record how the
[cohomology groups](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
`Hⁿ(X ; A)` behave on [contractible](foundation-core.contractible-types.md) and
on [0-connected](foundation.0-connected-types.md) types.

- The cohomology groups `Hⁿ⁺¹(X ; A)` of a contractible type `X` are trivial,
  because the Eilenberg–Mac Lane space `K(A , n+1)` is 0-connected.
  Consequently, constant maps act trivially on cohomology in positive degrees.
- A constant map `X → X` on a 0-connected type `X` acts as the identity on
  `H⁰(X ; A)`, because a 0-cocycle is a map from `X` into the
  [set](foundation-core.sets.md) `Ω K(A , 1)`. Consequently,
  restriction along a point of `X` is a map `H⁰(X ; A) → H⁰(1 ; A)` that has a
  [retraction](foundation-core.retractions.md).

## Properties

### The cohomology groups of a contractible type are trivial in positive degrees

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ) (H : is-contr X)
  where

  abstract
    is-contr-cohomology-Ab-succ-is-contr :
      is-contr (type-cohomology-Ab X A (succ-ℕ n))
    is-contr-cohomology-Ab-succ-is-contr =
      is-contr-equiv
        ( type-trunc-Set (type-eilenberg-mac-lane-space-Ab A n))
        ( ( equiv-trunc-Set
            ( inv-equiv
              ( equiv-diagonal-exponential-is-contr
                ( type-eilenberg-mac-lane-space-Ab A n)
                ( H)))) ∘e
          ( equiv-trunc-map-cohomology-Ab-succ X A n))
        ( is-0-connected-eilenberg-mac-lane-space-Ab A n)
```

### Constant maps act trivially on cohomology in positive degrees

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} (X' : UU l2) (x : X) (A : Ab l3) (n : ℕ)
  where

  abstract
    is-zero-map-precomp-cohomology-Ab-succ-const :
      (e : type-cohomology-Ab X A (succ-ℕ n)) →
      map-precomp-cohomology-Ab (λ (_ : X') → x) A (succ-ℕ n) e ＝
      zero-Ab (cohomology-Ab X' A (succ-ℕ n))
    is-zero-map-precomp-cohomology-Ab-succ-const e =
      ( preserves-comp-map-precomp-cohomology-Ab
        ( point x)
        ( terminal-map X')
        ( A)
        ( succ-ℕ n)
        ( e)) ∙
      ( ap
        ( map-precomp-cohomology-Ab (terminal-map X') A (succ-ℕ n))
        ( eq-is-contr
          ( is-contr-cohomology-Ab-succ-is-contr unit A n is-contr-unit))) ∙
      ( preserves-zero-hom-Ab
        ( cohomology-Ab unit A (succ-ℕ n))
        ( cohomology-Ab X' A (succ-ℕ n))
        ( hom-precomp-cohomology-Ab (terminal-map X') A (succ-ℕ n)))
```

### Constant maps on 0-connected types act as the identity on cohomology in degree 0

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (H : is-0-connected X) (x : X)
  where

  abstract
    is-id-map-precomp-cocycle-Ab-zero-const-is-0-connected :
      (e : cocycle-Ab X A 0) →
      map-precomp-cocycle-Ab (λ (_ : X) → x) A 0 e ＝ e
    is-id-map-precomp-cocycle-Ab-zero-const-is-0-connected e =
      is-injective-is-equiv
        ( funext _ _)
        ( ( inv
            ( coherence-htpy-eq-ap-precomp-Π
              ( λ (_ : X) → x)
              { C = λ _ → type-eilenberg-mac-lane-space-Ab A 0}
              ( e))) ∙
          ( eq-htpy
            ( λ y →
              apply-universal-property-trunc-Prop
                ( mere-eq-is-0-connected H x y)
                ( Id-Prop
                  ( ( type-Ω (eilenberg-mac-lane-space-Ab A 0)) ,
                    ( is-trunc-eilenberg-mac-lane-space-Ab A 0 _ _))
                  ( htpy-eq e x)
                  ( htpy-eq e y))
                ( ap (htpy-eq e)))))

    is-id-map-precomp-cohomology-Ab-zero-const-is-0-connected :
      map-precomp-cohomology-Ab (λ (_ : X) → x) A 0 ~ id
    is-id-map-precomp-cohomology-Ab-zero-const-is-0-connected =
      ( htpy-trunc-Set
        ( is-id-map-precomp-cocycle-Ab-zero-const-is-0-connected)) ∙h
      ( id-map-trunc-Set)
```

### Restriction of cohomology classes of degree 0 along a point of a 0-connected type has a retraction

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (H : is-0-connected X) (x : X)
  where

  abstract
    is-retraction-map-precomp-cohomology-Ab-zero-terminal-map-is-0-connected :
      (c : type-cohomology-Ab X A 0) →
      map-precomp-cohomology-Ab (terminal-map X) A 0
        ( map-precomp-cohomology-Ab (point x) A 0 c) ＝
      c
    is-retraction-map-precomp-cohomology-Ab-zero-terminal-map-is-0-connected
      c =
      ( inv
        ( preserves-comp-map-precomp-cohomology-Ab
          ( point x)
          ( terminal-map X)
          ( A)
          ( 0)
          ( c))) ∙
      ( is-id-map-precomp-cohomology-Ab-zero-const-is-0-connected A H x c)
```

### The value of a cohomology class of degree 0 at a point

```agda
module _
  {l1 l2 : Level} {X : UU l1} (A : Ab l2) (x : X)
  where

  ev-point-cocycle-Ab-zero : cocycle-Ab X A 0 → type-Ab A
  ev-point-cocycle-Ab-zero e = map-equiv (equiv-map-cocycle-Ab-zero X A) e x

  ev-point-cohomology-Ab-zero : type-cohomology-Ab X A 0 → type-Ab A
  ev-point-cohomology-Ab-zero =
    map-universal-property-trunc-Set (set-Ab A) ev-point-cocycle-Ab-zero

  compute-class-ev-point-cohomology-Ab-zero :
    (e : cocycle-Ab X A 0) →
    ev-point-cohomology-Ab-zero (class-cocycle-Ab X A 0 e) ＝
    ev-point-cocycle-Ab-zero e
  compute-class-ev-point-cohomology-Ab-zero =
    triangle-universal-property-trunc-Set (set-Ab A) ev-point-cocycle-Ab-zero

  abstract
    preserves-add-ev-point-cohomology-Ab-zero :
      (c c' : type-cohomology-Ab X A 0) →
      ev-point-cohomology-Ab-zero (add-Ab (cohomology-Ab X A 0) c c') ＝
      add-Ab A (ev-point-cohomology-Ab-zero c) (ev-point-cohomology-Ab-zero c')
    preserves-add-ev-point-cohomology-Ab-zero =
      apply-twice-dependent-universal-property-trunc-Set'
        { B = λ _ → cocycle-Ab X A 0}
        ( λ c c' →
          set-Prop
            ( Id-Prop
              ( set-Ab A)
              ( ev-point-cohomology-Ab-zero
                ( add-Ab (cohomology-Ab X A 0) c c'))
              ( add-Ab A
                ( ev-point-cohomology-Ab-zero c)
                ( ev-point-cohomology-Ab-zero c'))))
        ( λ e e' →
          ( ap
            ( ev-point-cohomology-Ab-zero)
            ( compute-mul-trunc-Ω
              ( function-Pointed-Type X (eilenberg-mac-lane-space-Ab A 0))
              ( e)
              ( e'))) ∙
          ( compute-class-ev-point-cohomology-Ab-zero (e ∙ e')) ∙
          ( ap
            ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab A 0)
            ( htpy-eq (htpy-eq-concat e e') x)) ∙
          ( preserves-mul-map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab
            ( A)
            ( 0)
            ( htpy-eq e x)
            ( htpy-eq e' x)) ∙
          ( inv
            ( ap-add-Ab A
              ( compute-class-ev-point-cohomology-Ab-zero e)
              ( compute-class-ev-point-cohomology-Ab-zero e'))))
```

### The value of a cohomology class of degree 0 at a point is natural in the abelian group

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (x : X)
  where

  abstract
    naturality-hom-ev-point-cohomology-Ab-zero :
      (c : type-cohomology-Ab X A 0) →
      map-hom-Ab A B φ (ev-point-cohomology-Ab-zero A x c) ＝
      ev-point-cohomology-Ab-zero B x (map-hom-cohomology-Ab X A B φ 0 c)
    naturality-hom-ev-point-cohomology-Ab-zero =
      apply-dependent-universal-property-trunc-Set'
        ( λ c →
          set-Prop
            ( Id-Prop
              ( set-Ab B)
              ( map-hom-Ab A B φ (ev-point-cohomology-Ab-zero A x c))
              ( ev-point-cohomology-Ab-zero B x
                ( map-hom-cohomology-Ab X A B φ 0 c))))
        ( λ e →
          ( ap
            ( map-hom-Ab A B φ)
            ( compute-class-ev-point-cohomology-Ab-zero A x e)) ∙
          ( inv
            ( compute-map-Ω-pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ 0
              ( htpy-eq e x))) ∙
          ( ap
            ( map-Ω-iterated-loop-space-eilenberg-mac-lane-space-Ab B 0)
            ( inv
              ( compute-htpy-eq-map-Ω-postcomp-function-Pointed-Type X
                ( pointed-map-hom-eilenberg-mac-lane-space-Ab A B φ 0)
                ( e)
                ( x)))) ∙
          ( inv
            ( compute-class-ev-point-cohomology-Ab-zero B x
              ( map-hom-cocycle-Ab X A B φ 0 e))) ∙
          ( ap
            ( ev-point-cohomology-Ab-zero B x)
            ( inv (compute-class-map-hom-cohomology-Ab X A B φ 0 e))))
```

### The cohomology group of degree 0 of the unit type

```agda
module _
  {l : Level} (A : Ab l)
  where

  map-inv-ev-point-cohomology-Ab-zero-unit :
    type-Ab A → type-cohomology-Ab unit A 0
  map-inv-ev-point-cohomology-Ab-zero-unit a =
    class-cocycle-Ab unit A 0
      ( map-inv-equiv (equiv-map-cocycle-Ab-zero unit A) (λ _ → a))

  abstract
    is-section-map-inv-ev-point-cohomology-Ab-zero-unit :
      ( ev-point-cohomology-Ab-zero A star ∘
        map-inv-ev-point-cohomology-Ab-zero-unit) ~
      id
    is-section-map-inv-ev-point-cohomology-Ab-zero-unit a =
      ( compute-class-ev-point-cohomology-Ab-zero A star
        ( map-inv-equiv (equiv-map-cocycle-Ab-zero unit A) (λ _ → a))) ∙
      ( htpy-eq
        ( is-section-map-inv-equiv
          ( equiv-map-cocycle-Ab-zero unit A)
          ( λ _ → a))
        ( star))

    is-retraction-map-inv-ev-point-cohomology-Ab-zero-unit :
      ( map-inv-ev-point-cohomology-Ab-zero-unit ∘
        ev-point-cohomology-Ab-zero A star) ~
      id
    is-retraction-map-inv-ev-point-cohomology-Ab-zero-unit =
      apply-dependent-universal-property-trunc-Set'
        ( λ c →
          set-Prop
            ( Id-Prop
              ( set-cohomology-Ab unit A 0)
              ( map-inv-ev-point-cohomology-Ab-zero-unit
                ( ev-point-cohomology-Ab-zero A star c))
              ( c)))
        ( λ e →
          ( ap
            ( map-inv-ev-point-cohomology-Ab-zero-unit)
            ( compute-class-ev-point-cohomology-Ab-zero A star e)) ∙
          ( ap
            ( class-cocycle-Ab unit A 0)
            ( ( ap
                ( map-inv-equiv (equiv-map-cocycle-Ab-zero unit A))
                ( eq-htpy (λ _ → refl))) ∙
              ( is-retraction-map-inv-equiv
                ( equiv-map-cocycle-Ab-zero unit A)
                ( e)))))

    is-equiv-ev-point-cohomology-Ab-zero-unit :
      is-equiv (ev-point-cohomology-Ab-zero {X = unit} A star)
    is-equiv-ev-point-cohomology-Ab-zero-unit =
      is-equiv-is-invertible
        ( map-inv-ev-point-cohomology-Ab-zero-unit)
        ( is-section-map-inv-ev-point-cohomology-Ab-zero-unit)
        ( is-retraction-map-inv-ev-point-cohomology-Ab-zero-unit)
```

### The cohomology group `Hⁿ⁺¹(X ; A)` is trivial if every map `X → K(A , n+1)` is merely null-homotopic

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  (H :
    (f : X → type-eilenberg-mac-lane-space-Ab A n) →
    type-trunc-Prop (is-null-homotopic-map f))
  where

  abstract
    is-contr-cohomology-Ab-succ-is-merely-null-homotopic-map :
      is-contr (type-cohomology-Ab X A (succ-ℕ n))
    is-contr-cohomology-Ab-succ-is-merely-null-homotopic-map =
      is-contr-equiv
        ( type-trunc-Set (X → type-eilenberg-mac-lane-space-Ab A n))
        ( equiv-trunc-map-cohomology-Ab-succ X A n)
        ( is-0-connected-mere-eq
          ( λ _ → point-Pointed-Type (eilenberg-mac-lane-space-Ab A n))
          ( λ f →
            apply-universal-property-trunc-Prop
              ( H f)
              ( mere-eq-Prop _ f)
              ( λ (y , h) →
                map-trunc-Prop
                  ( λ p → eq-htpy (λ x → p ∙ inv (h x)))
                  ( mere-eq-is-0-connected
                    ( is-0-connected-eilenberg-mac-lane-space-Ab A n)
                    ( point-Pointed-Type (eilenberg-mac-lane-space-Ab A n))
                    ( y)))))
```

### Every map `X → K(A , n+1)` is merely null-homotopic if the cohomology group `Hⁿ⁺¹(X ; A)` is trivial

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  (H : is-contr (type-cohomology-Ab X A (succ-ℕ n)))
  where

  abstract
    is-merely-null-homotopic-map-is-contr-cohomology-Ab-succ :
      (f : X → type-eilenberg-mac-lane-space-Ab A n) →
      type-trunc-Prop (is-null-homotopic-map f)
    is-merely-null-homotopic-map-is-contr-cohomology-Ab-succ f =
      map-trunc-Prop
        ( λ p →
          ( point-Pointed-Type (eilenberg-mac-lane-space-Ab A n) , htpy-eq p))
        ( mere-eq-is-0-connected
          ( is-contr-equiv'
            ( type-cohomology-Ab X A (succ-ℕ n))
            ( equiv-trunc-map-cohomology-Ab-succ X A n)
            ( H))
          ( f)
          ( λ _ → point-Pointed-Type (eilenberg-mac-lane-space-Ab A n)))
```

### Classes of degree two that vanish along an injective homomorphism of coefficients

Consider an injective homomorphism `φ : A → B` of abelian groups. The induced
map `K(A , 2) → K(B , 2)` is 1-truncated. Hence, if every map from `X` into a
1-type is merely null-homotopic, then every class in `H²(X ; A)` that vanishes
in `H²(X ; B)` is zero.

```agda
module _
  {l1 l2 : Level} (X : UU l1) (A : Ab l2) (n : ℕ)
  where

  is-null-homotopic-map-equiv-map-cocycle-Ab-succ-refl :
    is-null-homotopic-map (map-equiv (equiv-map-cocycle-Ab-succ X A n) refl)
  is-null-homotopic-map-equiv-map-cocycle-Ab-succ-refl =
    ( map-pointed-equiv (pointed-equiv-Ω-eilenberg-mac-lane-space-Ab A n) refl ,
      refl-htpy)

module _
  {l1 l2 l3 : Level} (X : UU l1) (A : Ab l2) (B : Ab l3) (φ : hom-Ab A B)
  (H : is-injective (map-hom-Ab A B φ))
  ( K :
    (T : UU (lsuc l2 ⊔ lsuc l3)) → is-1-type T → (g : X → T) →
    type-trunc-Prop (is-null-homotopic-map g))
  where

  abstract
    eq-zero-unit-trunc-Set-map-eq-zero-postcomp-map-hom-eilenberg-mac-lane-space-Ab-one :
      (f : X → type-eilenberg-mac-lane-space-Ab A 1) →
      unit-trunc-Set (map-hom-eilenberg-mac-lane-space-Ab A B φ 1 ∘ f) ＝
      unit-trunc-Set (map-equiv (equiv-map-cocycle-Ab-succ X B 1) refl) →
      unit-trunc-Set f ＝
      unit-trunc-Set (map-equiv (equiv-map-cocycle-Ab-succ X A 1) refl)
    eq-zero-unit-trunc-Set-map-eq-zero-postcomp-map-hom-eilenberg-mac-lane-space-Ab-one
      f r =
      apply-universal-property-trunc-Prop
        ( apply-effectiveness-unit-trunc-Set r)
        ( Id-Prop
          ( trunc-Set (X → type-eilenberg-mac-lane-space-Ab A 1))
          ( unit-trunc-Set f)
          ( unit-trunc-Set (map-equiv (equiv-map-cocycle-Ab-succ X A 1) refl)))
        ( λ p →
          apply-universal-property-trunc-Prop
            ( K ( fiber
                  ( map-hom-eilenberg-mac-lane-space-Ab A B φ 1)
                  ( pr1
                    ( is-null-homotopic-map-equiv-map-cocycle-Ab-succ-refl
                      X B 1)))
                ( is-1-truncated-map-map-hom-eilenberg-mac-lane-space-Ab-one
                  A B φ H _)
                ( λ x → (f x , htpy-eq p x)))
            ( Id-Prop
              ( trunc-Set (X → type-eilenberg-mac-lane-space-Ab A 1))
              ( unit-trunc-Set f)
              ( unit-trunc-Set
                ( map-equiv (equiv-map-cocycle-Ab-succ X A 1) refl)))
            ( λ (c , h) →
              apply-effectiveness-unit-trunc-Set'
                ( map-trunc-Prop
                  ( λ s → eq-htpy (λ x → ap pr1 (h x) ∙ s))
                  ( mere-eq-is-0-connected
                    ( is-0-connected-eilenberg-mac-lane-space-Ab A 1)
                    ( pr1 c)
                    ( pr1
                      ( is-null-homotopic-map-equiv-map-cocycle-Ab-succ-refl
                        X A 1))))))

    is-zero-is-zero-map-hom-cohomology-Ab-two-is-injective :
      (e : type-cohomology-Ab X A 2) →
      map-hom-cohomology-Ab X A B φ 2 e ＝ zero-Ab (cohomology-Ab X B 2) →
      e ＝ zero-Ab (cohomology-Ab X A 2)
    is-zero-is-zero-map-hom-cohomology-Ab-two-is-injective e r =
      is-injective-equiv
        ( equiv-trunc-map-cohomology-Ab-succ X A 1)
        ( ( L ( map-equiv (equiv-trunc-map-cohomology-Ab-succ X A 1) e)
              ( ( inv
                  ( naturality-hom-map-equiv-trunc-map-cohomology-Ab-succ
                    X A B φ 1 e)) ∙
                ( ap (map-equiv (equiv-trunc-map-cohomology-Ab-succ X B 1)) r) ∙
                ( compute-zero-map-equiv-trunc-map-cohomology-Ab-succ X B 1))) ∙
          ( inv (compute-zero-map-equiv-trunc-map-cohomology-Ab-succ X A 1)))
      where
      L :
        (z : type-trunc-Set (X → type-eilenberg-mac-lane-space-Ab A 1)) →
        map-trunc-Set
          ( postcomp X (map-hom-eilenberg-mac-lane-space-Ab A B φ 1))
          ( z) ＝
        unit-trunc-Set (map-equiv (equiv-map-cocycle-Ab-succ X B 1) refl) →
        z ＝ unit-trunc-Set (map-equiv (equiv-map-cocycle-Ab-succ X A 1) refl)
      L =
        apply-dependent-universal-property-trunc-Set'
          ( λ z →
            set-Prop
              ( function-Prop
                ( map-trunc-Set
                  ( postcomp X (map-hom-eilenberg-mac-lane-space-Ab A B φ 1))
                  ( z) ＝
                  unit-trunc-Set
                    ( map-equiv (equiv-map-cocycle-Ab-succ X B 1) refl))
                ( Id-Prop
                  ( trunc-Set (X → type-eilenberg-mac-lane-space-Ab A 1))
                  ( z)
                  ( unit-trunc-Set
                    ( map-equiv (equiv-map-cocycle-Ab-succ X A 1) refl)))))
          ( λ f s →
            eq-zero-unit-trunc-Set-map-eq-zero-postcomp-map-hom-eilenberg-mac-lane-space-Ab-one
              ( f)
              ( ( inv
                  ( naturality-unit-trunc-Set
                    ( postcomp X (map-hom-eilenberg-mac-lane-space-Ab A B φ 1))
                    ( f))) ∙
                ( s)))
```
