# Reduced presentations of the cohomology of finite Seifert types

```agda
module synthetic-homotopy-theory.reduced-presentations-cohomology-finite-seifert-types where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.functoriality-propositional-truncation
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.propositional-truncations
open import foundation.surjective-maps
open import foundation.universe-levels

open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.integer-linear-expressions-abelian-groups

open import linear-algebra.constant-tuples

open import lists.functoriality-tuples
open import lists.tuples

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cohomology-finite-seifert-types
open import synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups
open import synthetic-homotopy-theory.finite-seifert-types
```

</details>

## Idea

Let `M` be the
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(p , q , r)`, let `A` be an [abelian group](group-theory.abelian-groups.md)
and write `Γ` for the first
[cohomology group](synthetic-homotopy-theory.cohomology-with-coefficients-in-abelian-groups.md)
`H¹(𝕊¹ ; A)`. The
[cohomology of `M`](synthetic-homotopy-theory.cohomology-finite-seifert-types.md)
in degrees one and two is the kernel and the cokernel of the difference
`L : Γ⁶ → Γ⁶`, which is given by a tuple of
[integer linear expressions](group-theory.integer-linear-expressions-abelian-groups.md).
Integer row and column operations reduce `L` to a smaller presentation, and
they are valid in every abelian group. We record such a reduction by tuples of
integer linear expressions that satisfy equations between tuples of integer
coefficients.

- If `K : Γᵏ → Γ⁶`, `T : Γᵏ → Γᵐ` and `P : Γ⁶ → Γᵏ` satisfy `L K ＝ C₁ T`,
  `1 ＝ K P + C₂ L`, `T P ＝ C₃ L` and `1 ＝ P K + C₄ T`, then `P` restricts to a
  bijection from `H¹(M ; A)` to the kernel of `T`.
- If `Q : Γʲ → Γ⁶`, `R : Γⁱ → Γʲ`, `S : Γ⁶ → Γʲ` and `W : Γ⁶ → Γⁱ` satisfy
  `1 ＝ Q S + L C₅`, `Q R ＝ L C₆`, `S Q ＝ 1` and `S L ＝ R W`, then `Q` induces a
  surjective additive map `Γʲ → H²(M ; A)` whose kernel is the image of `R`.

Both are natural in `A`.

## Definitions

### Reduced coordinates of classes of degree one

```agda
module _
  (p q r : ℤ) {k : ℕ} (P : tuple (integer-linear-expression 6) k)
  {l : Level} (A : Ab l)
  where

  reduced-coordinates-cohomology-Ab-finite-Seifert-type :
    type-cohomology-Ab (finite-Seifert-type p q r) A 1 →
    tuple (type-cohomology-Ab 𝕊¹ A 1) k
  reduced-coordinates-cohomology-Ab-finite-Seifert-type c =
    ev-tuple-integer-linear-expression
      ( cohomology-Ab 𝕊¹ A 1)
      ( P)
      ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c)
```

### Reduced presentations of the second cohomology group

```agda
module _
  (p q r : ℤ) {j : ℕ} (Q : tuple (integer-linear-expression j) 6)
  {l : Level} (A : Ab l)
  where

  map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type :
    tuple (type-cohomology-Ab 𝕊¹ A 1) j →
    type-cohomology-Ab (finite-Seifert-type p q r) A 2
  map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type a =
    map-presentation-second-cohomology-Ab-finite-Seifert-type p q r A
      ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) Q a)
```

## Properties

### The reduced coordinates identify the first cohomology group with the kernel of the relations

```agda
module _
  (p q r : ℤ) {k m : ℕ}
  (let L = difference-integer-linear-expression-finite-Seifert-type p q r)
  (K : tuple (integer-linear-expression k) 6)
  (T : tuple (integer-linear-expression k) m)
  (P : tuple (integer-linear-expression 6) k)
  (C1 : tuple (integer-linear-expression m) 6)
  (C2 : tuple (integer-linear-expression 6) 6)
  (C3 : tuple (integer-linear-expression 6) m)
  (C4 : tuple (integer-linear-expression m) k)
  (H1 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression L K) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression C1 T))
  (H2 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( var-tuple-integer-linear-expression 6) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( binary-map-tuple
        ( add-integer-linear-expression)
        ( subst-tuple-integer-linear-expression K P)
        ( subst-tuple-integer-linear-expression C2 L)))
  (H3 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression T P) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression C3 L))
  (H4 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( var-tuple-integer-linear-expression k) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( binary-map-tuple
        ( add-integer-linear-expression)
        ( subst-tuple-integer-linear-expression P K)
        ( subst-tuple-integer-linear-expression C4 T)))
  {l : Level} (A : Ab l)
  where

  abstract
    is-zero-relations-reduced-coordinates-cohomology-Ab-finite-Seifert-type :
      (c : type-cohomology-Ab (finite-Seifert-type p q r) A 1) →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( T)
        ( reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A c) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1))
    is-zero-relations-reduced-coordinates-cohomology-Ab-finite-Seifert-type c =
      ( inv
        ( compute-ev-subst-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( T)
          ( P)
          ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c))) ∙
      ( is-zero-ev-tuple-subst-eq-coefficients-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( subst-tuple-integer-linear-expression T P)
        ( C3)
        ( L)
        ( H3)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c)
        ( is-zero-difference-coordinates-cohomology-Ab-finite-Seifert-type
          p q r A c))

    compute-coordinates-reduced-coordinates-cohomology-Ab-finite-Seifert-type :
      (c : type-cohomology-Ab (finite-Seifert-type p q r) A 1) →
      coordinates-cohomology-Ab-finite-Seifert-type p q r A c ＝
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( K)
        ( reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A c)
    compute-coordinates-reduced-coordinates-cohomology-Ab-finite-Seifert-type
      c =
      ( inv
        ( compute-ev-var-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c))) ∙
      ( eq-ev-tuple-add-subst-eq-coefficients-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( var-tuple-integer-linear-expression 6)
        ( subst-tuple-integer-linear-expression K P)
        ( C2)
        ( L)
        ( H2)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c)
        ( is-zero-difference-coordinates-cohomology-Ab-finite-Seifert-type
          p q r A c)) ∙
      ( compute-ev-subst-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( K)
        ( P)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c))

    is-injective-reduced-coordinates-cohomology-Ab-finite-Seifert-type :
      is-injective
        ( reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A)
    is-injective-reduced-coordinates-cohomology-Ab-finite-Seifert-type
      {c} {c'} α =
      is-injective-coordinates-cohomology-Ab-finite-Seifert-type p q r A
        ( ( compute-coordinates-reduced-coordinates-cohomology-Ab-finite-Seifert-type
            ( c)) ∙
          ( ap
            ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) K)
            ( α)) ∙
          ( inv
            ( compute-coordinates-reduced-coordinates-cohomology-Ab-finite-Seifert-type
              ( c'))))

    is-zero-difference-is-zero-relations-cohomology-Ab-finite-Seifert-type :
      (s : tuple (type-cohomology-Ab 𝕊¹ A 1) k) →
      ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) T s ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1)) →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( L)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) K s) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1))
    is-zero-difference-is-zero-relations-cohomology-Ab-finite-Seifert-type
      s α =
      ( inv
        ( compute-ev-subst-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( L)
          ( K)
          ( s))) ∙
      ( is-zero-ev-tuple-subst-eq-coefficients-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( subst-tuple-integer-linear-expression L K)
        ( C1)
        ( T)
        ( H1)
        ( s)
        ( α))

    is-retraction-is-zero-relations-cohomology-Ab-finite-Seifert-type :
      (s : tuple (type-cohomology-Ab 𝕊¹ A 1) k) →
      ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) T s ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1)) →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( P)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) K s) ＝
      s
    is-retraction-is-zero-relations-cohomology-Ab-finite-Seifert-type s α =
      ( inv
        ( compute-ev-subst-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( P)
          ( K)
          ( s))) ∙
      ( inv
        ( eq-ev-tuple-add-subst-eq-coefficients-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( var-tuple-integer-linear-expression k)
          ( subst-tuple-integer-linear-expression P K)
          ( C4)
          ( T)
          ( H4)
          ( s)
          ( α))) ∙
      ( compute-ev-var-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( s))

    exists-class-is-zero-relations-reduced-coordinates-cohomology-Ab-finite-Seifert-type :
      (s : tuple (type-cohomology-Ab 𝕊¹ A 1) k) →
      ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) T s ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1)) →
      type-trunc-Prop
        ( Σ ( type-cohomology-Ab (finite-Seifert-type p q r) A 1)
            ( λ c →
              reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A
                ( c) ＝
              s))
    exists-class-is-zero-relations-reduced-coordinates-cohomology-Ab-finite-Seifert-type
      s α =
      map-trunc-Prop
        ( λ u →
          ( pr1 u ,
            ( ap
              ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) P)
              ( pr2 u)) ∙
            ( is-retraction-is-zero-relations-cohomology-Ab-finite-Seifert-type
              ( s)
              ( α))))
        ( exists-class-is-zero-difference-coordinates-cohomology-Ab-finite-Seifert-type
          ( p)
          ( q)
          ( r)
          ( A)
          ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) K s)
          ( is-zero-difference-is-zero-relations-cohomology-Ab-finite-Seifert-type
            ( s)
            ( α)))
```

### The reduced coordinates are additive

```agda
module _
  (p q r : ℤ) {k : ℕ} (P : tuple (integer-linear-expression 6) k)
  {l : Level} (A : Ab l)
  where

  abstract
    preserves-zero-reduced-coordinates-cohomology-Ab-finite-Seifert-type :
      reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A
        ( zero-Ab (cohomology-Ab (finite-Seifert-type p q r) A 1)) ＝
      constant-tuple (zero-Ab (cohomology-Ab 𝕊¹ A 1))
    preserves-zero-reduced-coordinates-cohomology-Ab-finite-Seifert-type =
      ( ap
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) P)
        ( preserves-zero-coordinates-cohomology-Ab-finite-Seifert-type
          p q r A)) ∙
      ( is-zero-ev-tuple-zero-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( P))

    preserves-add-reduced-coordinates-cohomology-Ab-finite-Seifert-type :
      (c c' : type-cohomology-Ab (finite-Seifert-type p q r) A 1) →
      reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A
        ( add-Ab (cohomology-Ab (finite-Seifert-type p q r) A 1) c c') ＝
      binary-map-tuple
        ( add-Ab (cohomology-Ab 𝕊¹ A 1))
        ( reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A c)
        ( reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A c')
    preserves-add-reduced-coordinates-cohomology-Ab-finite-Seifert-type c c' =
      ( ap
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) P)
        ( preserves-add-coordinates-cohomology-Ab-finite-Seifert-type
          p q r A c c')) ∙
      ( preserves-add-ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( P)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c'))
```

### The reduced coordinates are natural in the abelian group

```agda
module _
  (p q r : ℤ) {k : ℕ} (P : tuple (integer-linear-expression 6) k)
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  where

  abstract
    naturality-hom-reduced-coordinates-cohomology-Ab-finite-Seifert-type :
      (c : type-cohomology-Ab (finite-Seifert-type p q r) A 1) →
      map-tuple
        ( map-hom-cohomology-Ab 𝕊¹ A B φ 1)
        ( reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P A c) ＝
      reduced-coordinates-cohomology-Ab-finite-Seifert-type p q r P B
        ( map-hom-cohomology-Ab (finite-Seifert-type p q r) A B φ 1 c)
    naturality-hom-reduced-coordinates-cohomology-Ab-finite-Seifert-type c =
      ( preserves-ev-tuple-integer-linear-expression-hom-Ab
        ( cohomology-Ab 𝕊¹ A 1)
        ( cohomology-Ab 𝕊¹ B 1)
        ( hom-hom-cohomology-Ab 𝕊¹ A B φ 1)
        ( P)
        ( coordinates-cohomology-Ab-finite-Seifert-type p q r A c)) ∙
      ( ap
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ B 1) P)
        ( naturality-hom-coordinates-cohomology-Ab-finite-Seifert-type
          p q r A B φ c))
```

### Reduced presentations of the second cohomology group are surjective and their kernel is the image of the relations

```agda
module _
  (p q r : ℤ) {i j : ℕ}
  (let L = difference-integer-linear-expression-finite-Seifert-type p q r)
  (Q : tuple (integer-linear-expression j) 6)
  (R : tuple (integer-linear-expression i) j)
  (S : tuple (integer-linear-expression 6) j)
  (W : tuple (integer-linear-expression 6) i)
  (C5 : tuple (integer-linear-expression 6) 6)
  (C6 : tuple (integer-linear-expression i) 6)
  (H5 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( var-tuple-integer-linear-expression 6) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( binary-map-tuple
        ( add-integer-linear-expression)
        ( subst-tuple-integer-linear-expression Q S)
        ( subst-tuple-integer-linear-expression L C5)))
  (H6 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression Q R) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression L C6))
  (H7 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression S Q) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( var-tuple-integer-linear-expression j))
  (H8 :
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression S L) ＝
    map-tuple
      ( coefficients-integer-linear-expression)
      ( subst-tuple-integer-linear-expression R W))
  {l : Level} (A : Ab l)
  where

  abstract
    compute-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type :
      (t : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( Q)
        ( A)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) S t) ＝
      map-presentation-second-cohomology-Ab-finite-Seifert-type p q r A t
    compute-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
      t =
      ( inv
        ( right-unit-law-add-Ab
          ( cohomology-Ab (finite-Seifert-type p q r) A 2)
          ( _))) ∙
      ( ap
        ( add-Ab
          ( cohomology-Ab (finite-Seifert-type p q r) A 2)
          ( map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
            ( p)
            ( q)
            ( r)
            ( Q)
            ( A)
            ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) S t)))
        ( inv
          ( is-zero-map-presentation-difference-second-cohomology-Ab-finite-Seifert-type
            ( p)
            ( q)
            ( r)
            ( A)
            ( ev-tuple-integer-linear-expression
              ( cohomology-Ab 𝕊¹ A 1)
              ( C5)
              ( t))))) ∙
      ( inv
        ( preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type
          ( p)
          ( q)
          ( r)
          ( A)
          ( ev-tuple-integer-linear-expression
            ( cohomology-Ab 𝕊¹ A 1)
            ( Q)
            ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) S t))
          ( ev-tuple-integer-linear-expression
            ( cohomology-Ab 𝕊¹ A 1)
            ( L)
            ( ev-tuple-integer-linear-expression
              ( cohomology-Ab 𝕊¹ A 1)
              ( C5)
              ( t))))) ∙
      ( ap
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type p q r A)
        ( ( inv
            ( ap-binary
              ( binary-map-tuple (add-Ab (cohomology-Ab 𝕊¹ A 1)))
              ( compute-ev-subst-tuple-integer-linear-expression
                ( cohomology-Ab 𝕊¹ A 1)
                ( Q)
                ( S)
                ( t))
              ( compute-ev-subst-tuple-integer-linear-expression
                ( cohomology-Ab 𝕊¹ A 1)
                ( L)
                ( C5)
                ( t)))) ∙
          ( inv
            ( compute-ev-add-tuple-integer-linear-expression
              ( cohomology-Ab 𝕊¹ A 1)
              ( subst-tuple-integer-linear-expression Q S)
              ( subst-tuple-integer-linear-expression L C5)
              ( t))) ∙
          ( inv
            ( eq-ev-tuple-eq-coefficients-integer-linear-expression
              ( cohomology-Ab 𝕊¹ A 1)
              ( var-tuple-integer-linear-expression 6)
              ( binary-map-tuple
                ( add-integer-linear-expression)
                ( subst-tuple-integer-linear-expression Q S)
                ( subst-tuple-integer-linear-expression L C5))
              ( H5)
              ( t))) ∙
          ( compute-ev-var-tuple-integer-linear-expression
            ( cohomology-Ab 𝕊¹ A 1)
            ( t))))

    is-surjective-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type :
      is-surjective
        ( map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
          p q r Q A)
    is-surjective-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
      e =
      map-trunc-Prop
        ( λ u →
          ( ev-tuple-integer-linear-expression
              ( cohomology-Ab 𝕊¹ A 1)
              ( S)
              ( pr1 u) ,
            ( compute-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
              ( pr1 u)) ∙
            ( pr2 u)))
        ( is-surjective-map-presentation-second-cohomology-Ab-finite-Seifert-type
          p q r A e)

    is-zero-map-reduced-presentation-relations-second-cohomology-Ab-finite-Seifert-type :
      (w : tuple (type-cohomology-Ab 𝕊¹ A 1) i) →
      map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( Q)
        ( A)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) R w) ＝
      zero-Ab (cohomology-Ab (finite-Seifert-type p q r) A 2)
    is-zero-map-reduced-presentation-relations-second-cohomology-Ab-finite-Seifert-type
      w =
      ( ap
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type p q r A)
        ( ( inv
            ( compute-ev-subst-tuple-integer-linear-expression
              ( cohomology-Ab 𝕊¹ A 1)
              ( Q)
              ( R)
              ( w))) ∙
          ( eq-ev-tuple-eq-coefficients-integer-linear-expression
            ( cohomology-Ab 𝕊¹ A 1)
            ( subst-tuple-integer-linear-expression Q R)
            ( subst-tuple-integer-linear-expression L C6)
            ( H6)
            ( w)) ∙
          ( compute-ev-subst-tuple-integer-linear-expression
            ( cohomology-Ab 𝕊¹ A 1)
            ( L)
            ( C6)
            ( w)))) ∙
      ( is-zero-map-presentation-difference-second-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( A)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) C6 w))

    eq-relations-eq-difference-cohomology-Ab-finite-Seifert-type :
      (a : tuple (type-cohomology-Ab 𝕊¹ A 1) j)
      (s : tuple (type-cohomology-Ab 𝕊¹ A 1) 6) →
      ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) L s ＝
      ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) Q a →
      ev-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( R)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) W s) ＝
      a
    eq-relations-eq-difference-cohomology-Ab-finite-Seifert-type a s β =
      ( inv
        ( compute-ev-subst-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( R)
          ( W)
          ( s))) ∙
      ( inv
        ( eq-ev-tuple-eq-coefficients-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( subst-tuple-integer-linear-expression S L)
          ( subst-tuple-integer-linear-expression R W)
          ( H8)
          ( s))) ∙
      ( compute-ev-subst-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( S)
        ( L)
        ( s)) ∙
      ( ap (ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) S) β) ∙
      ( inv
        ( compute-ev-subst-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( S)
          ( Q)
          ( a))) ∙
      ( eq-ev-tuple-eq-coefficients-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( subst-tuple-integer-linear-expression S Q)
        ( var-tuple-integer-linear-expression j)
        ( H7)
        ( a)) ∙
      ( compute-ev-var-tuple-integer-linear-expression
        ( cohomology-Ab 𝕊¹ A 1)
        ( a))

    exists-relation-is-zero-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type :
      (a : tuple (type-cohomology-Ab 𝕊¹ A 1) j) →
      map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        p q r Q A a ＝
      zero-Ab (cohomology-Ab (finite-Seifert-type p q r) A 2) →
      type-trunc-Prop
        ( Σ ( tuple (type-cohomology-Ab 𝕊¹ A 1) i)
            ( λ w →
              ev-tuple-integer-linear-expression
                ( cohomology-Ab 𝕊¹ A 1)
                ( R)
                ( w) ＝
              a))
    exists-relation-is-zero-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
      a α =
      map-trunc-Prop
        ( λ u →
          ( ev-tuple-integer-linear-expression
              ( cohomology-Ab 𝕊¹ A 1)
              ( W)
              ( pr1 u) ,
            eq-relations-eq-difference-cohomology-Ab-finite-Seifert-type a
              ( pr1 u)
              ( pr2 u)))
        ( exists-difference-is-zero-map-presentation-second-cohomology-Ab-finite-Seifert-type
          ( p)
          ( q)
          ( r)
          ( A)
          ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) Q a)
          ( α))
```

### Reduced presentations of the second cohomology group preserve addition

```agda
module _
  (p q r : ℤ) {j : ℕ} (Q : tuple (integer-linear-expression j) 6)
  {l : Level} (A : Ab l)
  where

  abstract
    preserves-add-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type :
      (a a' : tuple (type-cohomology-Ab 𝕊¹ A 1) j) →
      map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( Q)
        ( A)
        ( binary-map-tuple (add-Ab (cohomology-Ab 𝕊¹ A 1)) a a') ＝
      add-Ab
        ( cohomology-Ab (finite-Seifert-type p q r) A 2)
        ( map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
          p q r Q A a)
        ( map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
          p q r Q A a')
    preserves-add-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
      a a' =
      ( ap
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type p q r A)
        ( preserves-add-ev-tuple-integer-linear-expression
          ( cohomology-Ab 𝕊¹ A 1)
          ( Q)
          ( a)
          ( a'))) ∙
      ( preserves-add-map-presentation-second-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( A)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) Q a)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) Q a'))
```

### Reduced presentations of the second cohomology group are natural in the abelian group

```agda
module _
  (p q r : ℤ) {j : ℕ} (Q : tuple (integer-linear-expression j) 6)
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (φ : hom-Ab A B)
  where

  abstract
    naturality-hom-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type :
      (a : tuple (type-cohomology-Ab 𝕊¹ A 1) j) →
      map-hom-cohomology-Ab (finite-Seifert-type p q r) A B φ 2
        ( map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
          p q r Q A a) ＝
      map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( Q)
        ( B)
        ( map-tuple (map-hom-cohomology-Ab 𝕊¹ A B φ 1) a)
    naturality-hom-map-reduced-presentation-second-cohomology-Ab-finite-Seifert-type
      a =
      ( naturality-hom-map-presentation-second-cohomology-Ab-finite-Seifert-type
        ( p)
        ( q)
        ( r)
        ( A)
        ( B)
        ( φ)
        ( ev-tuple-integer-linear-expression (cohomology-Ab 𝕊¹ A 1) Q a)) ∙
      ( ap
        ( map-presentation-second-cohomology-Ab-finite-Seifert-type p q r B)
        ( preserves-ev-tuple-integer-linear-expression-hom-Ab
          ( cohomology-Ab 𝕊¹ A 1)
          ( cohomology-Ab 𝕊¹ B 1)
          ( hom-hom-cohomology-Ab 𝕊¹ A B φ 1)
          ( Q)
          ( a)))
```
