# Conjugation and negation on suspensions

```agda
module synthetic-homotopy-theory.conjugation-and-negation-suspensions where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.commuting-squares-of-identifications
open import foundation.dependent-pair-types
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.involutions
open import foundation.universe-levels

open import synthetic-homotopy-theory.functoriality-suspensions
open import synthetic-homotopy-theory.suspension-structures
open import synthetic-homotopy-theory.suspensions-of-types
```

</details>

## Idea

Consider a type `A` equipped with a map `n : A → A`, which we think of as a
negation. Following {{#cite BR16}}, the
[suspension](synthetic-homotopy-theory.suspensions-of-types.md) `ΣA` carries two
induced operations:

- The
  {{#concept "conjugation" Disambiguation="on a suspension" Agda=conjugation-suspension}}
  `x ↦ x*` fixes the poles and sends the meridian at `a` to the meridian at
  `n a`. In other words, it is the suspension of `n`.
- The
  {{#concept "negation" Disambiguation="on a suspension" Agda=negation-suspension}}
  `x ↦ -x` exchanges the poles and sends the meridian at `a` to the inverse of
  the meridian at `n a`.

If `n` is an [involution](foundation.involutions.md), then so are conjugation
and negation.

## Definitions

### Conjugation on suspensions

```agda
module _
  {l : Level} {A : UU l} (n : A → A)
  where

  conjugation-suspension : suspension A → suspension A
  conjugation-suspension = map-suspension n

  compute-north-conjugation-suspension :
    conjugation-suspension north-suspension ＝ north-suspension
  compute-north-conjugation-suspension = compute-north-map-suspension n

  compute-south-conjugation-suspension :
    conjugation-suspension south-suspension ＝ south-suspension
  compute-south-conjugation-suspension = compute-south-map-suspension n

  compute-meridian-conjugation-suspension :
    (a : A) →
    coherence-square-identifications
      ( compute-north-conjugation-suspension)
      ( ap conjugation-suspension (meridian-suspension a))
      ( meridian-suspension (n a))
      ( compute-south-conjugation-suspension)
  compute-meridian-conjugation-suspension = compute-meridian-map-suspension n
```

### Negation on suspensions

```agda
module _
  {l : Level} {A : UU l} (n : A → A)
  where

  negation-suspension-structure : suspension-structure A (suspension A)
  pr1 negation-suspension-structure = south-suspension
  pr1 (pr2 negation-suspension-structure) = north-suspension
  pr2 (pr2 negation-suspension-structure) a = inv (meridian-suspension (n a))

  negation-suspension : suspension A → suspension A
  negation-suspension = cogap-suspension negation-suspension-structure

  compute-north-negation-suspension :
    negation-suspension north-suspension ＝ south-suspension
  compute-north-negation-suspension =
    compute-north-cogap-suspension negation-suspension-structure

  compute-south-negation-suspension :
    negation-suspension south-suspension ＝ north-suspension
  compute-south-negation-suspension =
    compute-south-cogap-suspension negation-suspension-structure

  compute-meridian-negation-suspension :
    (a : A) →
    coherence-square-identifications
      ( compute-north-negation-suspension)
      ( ap negation-suspension (meridian-suspension a))
      ( inv (meridian-suspension (n a)))
      ( compute-south-negation-suspension)
  compute-meridian-negation-suspension =
    compute-meridian-cogap-suspension negation-suspension-structure
```

## Properties

### Conjugation by an involution is an involution

```agda
module _
  {l : Level} {A : UU l} (n : A → A) (H : is-involution n)
  where

  is-involution-conjugation-suspension :
    is-involution (conjugation-suspension n)
  is-involution-conjugation-suspension =
    ( inv-preserves-comp-map-suspension n n) ∙h
    ( htpy-eq (ap map-suspension (eq-htpy H))) ∙h
    ( id-map-suspension A)
```

### Negation by an involution is an involution

We first prove the required path algebra for an arbitrary endomap `g` that
exchanges two points `N` and `S` and sends two identifications `m m' : N ＝ S`
to the inverses of each other.

```agda
module _
  {l1 l2 : Level} {Y : UU l1} {Z : UU l2} (g : Y → Z)
  where

  compute-ap-top-coherence-square-identifications-inv-right :
    {a b c d : Y} (u : a ＝ b) (s : b ＝ c) (t : a ＝ d) (m : c ＝ d) →
    coherence-square-identifications t u (inv m) s →
    ap g u ＝ (ap g t ∙ inv (ap g m)) ∙ inv (ap g s)
  compute-ap-top-coherence-square-identifications-inv-right
    u refl refl refl α =
    ap (ap g) (inv right-unit ∙ α)

module _
  {l : Level} {Y : UU l}
  where

  coherence-is-involution-exchange-identifications :
    {a b c d e f : Y}
    (P : e ＝ b) (v : a ＝ b) (Q : f ＝ a)
    (t : a ＝ d) (s : b ＝ c) (m : c ＝ d) →
    coherence-square-identifications t v (inv m) s →
    ((P ∙ inv v) ∙ inv Q) ∙ (Q ∙ t) ＝ (P ∙ s) ∙ m
  coherence-is-involution-exchange-identifications
    refl refl refl t refl refl β =
    inv right-unit ∙ inv β

module _
  {l : Level} {Y : UU l} (g : Y → Y) {N S : Y}
  (t : g N ＝ S) (s : g S ＝ N) (m m' : N ＝ S)
  (α : coherence-square-identifications t (ap g m) (inv m') s)
  (β : coherence-square-identifications t (ap g m') (inv m) s)
  where

  coherence-is-involution-exchange-points :
    coherence-square-identifications
      ( ap g t ∙ s)
      ( ap g (ap g m))
      ( m)
      ( ap g s ∙ t)
  coherence-is-involution-exchange-points =
    ( ap
      ( _∙ (ap g s ∙ t))
      ( compute-ap-top-coherence-square-identifications-inv-right g
        ( ap g m)
        ( s)
        ( t)
        ( m')
        ( α))) ∙
    ( coherence-is-involution-exchange-identifications
      ( ap g t)
      ( ap g m')
      ( ap g s)
      ( t)
      ( s)
      ( m)
      ( β))

module _
  {l : Level} {A : UU l} (n : A → A) (H : is-involution n)
  where

  htpy-function-out-of-suspension-is-involution-negation-suspension :
    htpy-function-out-of-suspension A
      ( negation-suspension n ∘ negation-suspension n)
      ( id)
  pr1 htpy-function-out-of-suspension-is-involution-negation-suspension =
    ( ap (negation-suspension n) (compute-north-negation-suspension n)) ∙
    ( compute-south-negation-suspension n)
  pr1
    ( pr2 htpy-function-out-of-suspension-is-involution-negation-suspension) =
    ( ap (negation-suspension n) (compute-south-negation-suspension n)) ∙
    ( compute-north-negation-suspension n)
  pr2
    ( pr2 htpy-function-out-of-suspension-is-involution-negation-suspension)
    a =
    ( ap
      ( _∙
        ( pr1
          ( pr2
            ( htpy-function-out-of-suspension-is-involution-negation-suspension))))
      ( ap-comp
        ( negation-suspension n)
        ( negation-suspension n)
        ( meridian-suspension a))) ∙
    ( coherence-is-involution-exchange-points
      ( negation-suspension n)
      ( compute-north-negation-suspension n)
      ( compute-south-negation-suspension n)
      ( meridian-suspension a)
      ( meridian-suspension (n a))
      ( compute-meridian-negation-suspension n a)
      ( ( compute-meridian-negation-suspension n (n a)) ∙
        ( ap
          ( λ b →
            compute-north-negation-suspension n ∙ inv (meridian-suspension b))
          ( H a)))) ∙
    ( ap
      ( concat
        ( pr1 htpy-function-out-of-suspension-is-involution-negation-suspension)
        ( _))
      ( inv (ap-id (meridian-suspension a))))

  is-involution-negation-suspension : is-involution (negation-suspension n)
  is-involution-negation-suspension =
    htpy-htpy-function-out-of-suspension A
      ( negation-suspension n ∘ negation-suspension n)
      ( id)
      ( htpy-function-out-of-suspension-is-involution-negation-suspension)
```

### Negation is conjugation followed by reflection

The negation of a suspension induced by a map `n` is homotopic to the
conjugation induced by `n` followed by the negation induced by the identity
map, i.e., by the reflection that exchanges the poles and reverses every
meridian.

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {Y : UU l2} {Z : UU l3}
  (f : X → Z) (k : X → Y) (r : Y → Z)
  where

  coherence-htpy-negation-reflection-conjugation :
    {N S : X} (m : N ＝ S)
    {B₁ B₂ : Y} (dN : k N ＝ B₁) (v : B₁ ＝ B₂) (dS : k S ＝ B₂) →
    coherence-square-identifications dN (ap k m) v dS →
    {A₁ A₂ : Z} (eN : r B₁ ＝ A₁) (w : A₁ ＝ A₂) (eS : r B₂ ＝ A₂) →
    coherence-square-identifications eN (ap r v) w eS →
    (cN : f N ＝ A₁) (cS : f S ＝ A₂) →
    coherence-square-identifications cN (ap f m) w cS →
    coherence-square-identifications
      ( cN ∙ inv (ap r dN ∙ eN))
      ( ap f m)
      ( ap (r ∘ k) m)
      ( cS ∙ inv (ap r dS ∙ eS))
  coherence-htpy-negation-reflection-conjugation
    refl refl refl .refl refl refl refl .refl refl cN .(cN ∙ refl) refl =
    refl

module _
  {l : Level} {A : UU l} (n : A → A)
  where

  htpy-function-out-of-suspension-negation-reflection-conjugation :
    htpy-function-out-of-suspension A
      ( negation-suspension n)
      ( negation-suspension id ∘ conjugation-suspension n)
  pr1 htpy-function-out-of-suspension-negation-reflection-conjugation =
    ( compute-north-negation-suspension n) ∙
    ( inv
      ( ( ap
          ( negation-suspension id)
          ( compute-north-conjugation-suspension n)) ∙
        ( compute-north-negation-suspension id)))
  pr1 (pr2 htpy-function-out-of-suspension-negation-reflection-conjugation) =
    ( compute-south-negation-suspension n) ∙
    ( inv
      ( ( ap
          ( negation-suspension id)
          ( compute-south-conjugation-suspension n)) ∙
        ( compute-south-negation-suspension id)))
  pr2 (pr2 htpy-function-out-of-suspension-negation-reflection-conjugation) a =
    coherence-htpy-negation-reflection-conjugation
      ( negation-suspension n)
      ( conjugation-suspension n)
      ( negation-suspension id)
      ( meridian-suspension a)
      ( compute-north-conjugation-suspension n)
      ( meridian-suspension (n a))
      ( compute-south-conjugation-suspension n)
      ( compute-meridian-conjugation-suspension n a)
      ( compute-north-negation-suspension id)
      ( inv (meridian-suspension (n a)))
      ( compute-south-negation-suspension id)
      ( compute-meridian-negation-suspension id (n a))
      ( compute-north-negation-suspension n)
      ( compute-south-negation-suspension n)
      ( compute-meridian-negation-suspension n a)

  htpy-negation-reflection-conjugation :
    negation-suspension n ~ negation-suspension id ∘ conjugation-suspension n
  htpy-negation-reflection-conjugation =
    htpy-htpy-function-out-of-suspension A
      ( negation-suspension n)
      ( negation-suspension id ∘ conjugation-suspension n)
      ( htpy-function-out-of-suspension-negation-reflection-conjugation)
```

### Negation and conjugation preserve homotopies

```agda
module _
  {l : Level} {A : UU l} {n n' : A → A} (H : n ~ n')
  where

  htpy-negation-suspension : negation-suspension n ~ negation-suspension n'
  htpy-negation-suspension = htpy-eq (ap negation-suspension (eq-htpy H))

  htpy-conjugation-suspension :
    conjugation-suspension n ~ conjugation-suspension n'
  htpy-conjugation-suspension = htpy-eq (ap conjugation-suspension (eq-htpy H))
```

## References

{{#bibliography}}
