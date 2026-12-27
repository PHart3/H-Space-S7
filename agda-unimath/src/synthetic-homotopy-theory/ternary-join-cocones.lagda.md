# Ternary join cocones

```agda
module synthetic-homotopy-theory.ternary-join-cocones where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.binary-homotopies
open import foundation.commuting-triangles-of-identifications
open import foundation.dependent-pair-types
open import foundation.equality-dependent-function-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.fundamental-theorem-of-identity-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.precomposition-functions
open import foundation.structure-identity-principle
open import foundation.torsorial-type-families
open import foundation.universal-property-equivalences
open import foundation.universe-levels
```

</details>

## Idea

Consider three types `A`, `B` and `C`. A
{{#concept "ternary join cocone" Agda=ternary-join-cocone}} on a type `X`
consists of maps

```text
  f : A → X
  g : B → X
  h : C → X,
```

families of [identifications](foundation-core.identity-types.md)

```text
  p : (a : A) (b : B) → f a ＝ g b
  q : (b : B) (c : C) → g b ＝ h c
  r : (a : A) (c : C) → f a ＝ h c,
```

and a family of
[commuting triangles of identifications](foundation.commuting-triangles-of-identifications.md)

```text
          p a b
    f a ------> g b
       \       /
  r a c \     / q b c
         ∨   ∨
          h c
```

indexed by `a : A`, `b : B` and `c : C`. A ternary join cocone is
{{#concept "universal" Disambiguation="ternary join cocone" Agda=universal-property-ternary-join}}
if every ternary join cocone on a type `Y` is obtained from it by postcomposing
with a unique map `X → Y`. Both iterated
[joins](synthetic-homotopy-theory.joins-of-types.md) `(A * B) * C` and
`A * (B * C)` carry a universal ternary join cocone, which is how we prove that
[joins are associative](synthetic-homotopy-theory.associativity-joins-of-types.md).
This approach follows the formalization of associativity of joins in the
Coq-HoTT library.

## Definitions

### Ternary join cocones

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4}
  (f : A → X) (g : B → X) (h : C → X)
  where

  structure-ternary-join-cocone : UU (l1 ⊔ l2 ⊔ l3 ⊔ l4)
  structure-ternary-join-cocone =
    Σ ( (a : A) (b : B) → f a ＝ g b)
      ( λ p →
        Σ ( (b : B) (c : C) → g b ＝ h c)
          ( λ q →
            Σ ( (a : A) (c : C) → f a ＝ h c)
              ( λ r →
                (a : A) (b : B) (c : C) →
                coherence-triangle-identifications (r a c) (q b c) (p a b))))

ternary-join-cocone :
  {l1 l2 l3 l4 : Level} (A : UU l1) (B : UU l2) (C : UU l3) (X : UU l4) →
  UU (l1 ⊔ l2 ⊔ l3 ⊔ l4)
ternary-join-cocone A B C X =
  Σ ( A → X)
    ( λ f →
      Σ ( B → X)
        ( λ g → Σ (C → X) (structure-ternary-join-cocone f g)))

module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4}
  (c : ternary-join-cocone A B C X)
  where

  left-map-ternary-join-cocone : A → X
  left-map-ternary-join-cocone = pr1 c

  middle-map-ternary-join-cocone : B → X
  middle-map-ternary-join-cocone = pr1 (pr2 c)

  right-map-ternary-join-cocone : C → X
  right-map-ternary-join-cocone = pr1 (pr2 (pr2 c))

  structure-ternary-join-cocone-ternary-join-cocone :
    structure-ternary-join-cocone
      ( left-map-ternary-join-cocone)
      ( middle-map-ternary-join-cocone)
      ( right-map-ternary-join-cocone)
  structure-ternary-join-cocone-ternary-join-cocone = pr2 (pr2 (pr2 c))
```

### Homotopies of ternary join cocones with the same underlying maps

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4}
  {f : A → X} {g : B → X} {h : C → X}
  where

  htpy-structure-ternary-join-cocone :
    (s s' : structure-ternary-join-cocone f g h) →
    UU (l1 ⊔ l2 ⊔ l3 ⊔ l4)
  htpy-structure-ternary-join-cocone (p , q , r , t) (p' , q' , r' , t') =
    Σ ( binary-htpy p p')
      ( λ α →
        Σ ( binary-htpy q q')
          ( λ β →
            Σ ( binary-htpy r r')
              ( λ γ →
                (a : A) (b : B) (c : C) →
                t a b c ∙ ap-binary (_∙_) (α a b) (β b c) ＝
                γ a c ∙ t' a b c)))

  refl-htpy-structure-ternary-join-cocone :
    (s : structure-ternary-join-cocone f g h) →
    htpy-structure-ternary-join-cocone s s
  refl-htpy-structure-ternary-join-cocone (p , q , r , t) =
    ( refl-binary-htpy p ,
      refl-binary-htpy q ,
      refl-binary-htpy r ,
      λ a b c → right-unit)

  htpy-eq-structure-ternary-join-cocone :
    (s s' : structure-ternary-join-cocone f g h) →
    s ＝ s' → htpy-structure-ternary-join-cocone s s'
  htpy-eq-structure-ternary-join-cocone s .s refl =
    refl-htpy-structure-ternary-join-cocone s

  abstract
    is-torsorial-htpy-structure-ternary-join-cocone :
      (s : structure-ternary-join-cocone f g h) →
      is-torsorial (htpy-structure-ternary-join-cocone s)
    is-torsorial-htpy-structure-ternary-join-cocone (p , q , r , t) =
      is-torsorial-Eq-structure
        ( is-torsorial-binary-htpy p)
        ( p , refl-binary-htpy p)
        ( is-torsorial-Eq-structure
          ( is-torsorial-binary-htpy q)
          ( q , refl-binary-htpy q)
          ( is-torsorial-Eq-structure
            ( is-torsorial-binary-htpy r)
            ( r , refl-binary-htpy r)
            ( is-torsorial-Eq-Π
              ( λ a →
                is-torsorial-Eq-Π
                  ( λ b →
                    is-torsorial-Eq-Π
                      ( λ c → is-torsorial-Id (t a b c ∙ refl)))))))

    is-equiv-htpy-eq-structure-ternary-join-cocone :
      (s s' : structure-ternary-join-cocone f g h) →
      is-equiv (htpy-eq-structure-ternary-join-cocone s s')
    is-equiv-htpy-eq-structure-ternary-join-cocone s =
      fundamental-theorem-id
        ( is-torsorial-htpy-structure-ternary-join-cocone s)
        ( htpy-eq-structure-ternary-join-cocone s)

  eq-htpy-structure-ternary-join-cocone :
    (s s' : structure-ternary-join-cocone f g h) →
    htpy-structure-ternary-join-cocone s s' → s ＝ s'
  eq-htpy-structure-ternary-join-cocone s s' =
    map-inv-is-equiv (is-equiv-htpy-eq-structure-ternary-join-cocone s s')
```

### Postcomposing ternary join cocones with maps

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {A : UU l1} {B : UU l2} {C : UU l3}
  {X : UU l4} {Y : UU l5}
  where

  ternary-join-cocone-map :
    ternary-join-cocone A B C X → (X → Y) → ternary-join-cocone A B C Y
  ternary-join-cocone-map (f , g , h , p , q , r , t) k =
    ( k ∘ f ,
      k ∘ g ,
      k ∘ h ,
      ( λ a b → ap k (p a b)) ,
      ( λ b c → ap k (q b c)) ,
      ( λ a c → ap k (r a c)) ,
      ( λ a b c →
        map-coherence-triangle-identifications k
          ( r a c)
          ( q b c)
          ( p a b)
          ( t a b c)))
```

### The universal property of ternary joins

```agda
universal-property-ternary-join :
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4} →
  ternary-join-cocone A B C X → UUω
universal-property-ternary-join c =
  {l : Level} (Y : UU l) → is-equiv (ternary-join-cocone-map {Y = Y} c)
```

## Properties

### Postcomposing ternary join cocones with composites of maps

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {Y : UU l2} {Z : UU l3}
  (u : X → Y) (k : Y → Z)
  where

  map-coherence-triangle-identifications-comp :
    {x y z : X} (r : x ＝ z) (q : y ＝ z) (p : x ＝ y)
    (t : coherence-triangle-identifications r q p) →
    map-coherence-triangle-identifications (k ∘ u) r q p t ∙
    ap-binary (_∙_) (ap-comp k u p) (ap-comp k u q) ＝
    ap-comp k u r ∙
    map-coherence-triangle-identifications k
      ( ap u r)
      ( ap u q)
      ( ap u p)
      ( map-coherence-triangle-identifications u r q p t)
  map-coherence-triangle-identifications-comp .refl refl refl refl = refl

module _
  {l1 l2 l3 l4 l5 l6 : Level} {A : UU l1} {B : UU l2} {C : UU l3}
  {X : UU l4} {Y : UU l5} {Z : UU l6}
  where

  ternary-join-cocone-map-comp :
    (c : ternary-join-cocone A B C X) (u : X → Y) (k : Y → Z) →
    ternary-join-cocone-map c (k ∘ u) ＝
    ternary-join-cocone-map (ternary-join-cocone-map c u) k
  ternary-join-cocone-map-comp c@(f , g , h , p , q , r , t) u k =
    eq-pair-eq-fiber
      ( eq-pair-eq-fiber
        ( eq-pair-eq-fiber
          ( eq-htpy-structure-ternary-join-cocone
            ( structure-ternary-join-cocone-ternary-join-cocone
              ( ternary-join-cocone-map c (k ∘ u)))
            ( structure-ternary-join-cocone-ternary-join-cocone
              ( ternary-join-cocone-map (ternary-join-cocone-map c u) k))
            ( ( λ a b → ap-comp k u (p a b)) ,
              ( λ b c → ap-comp k u (q b c)) ,
              ( λ a c → ap-comp k u (r a c)) ,
              ( λ a b c →
                map-coherence-triangle-identifications-comp u k
                  ( r a c)
                  ( q b c)
                  ( p a b)
                  ( t a b c))))))
```

### Uniqueness of universal ternary join cocones

```agda
module _
  {l1 l2 l3 l4 l5 : Level} {A : UU l1} {B : UU l2} {C : UU l3}
  {X : UU l4} {Y : UU l5}
  (c : ternary-join-cocone A B C X) (d : ternary-join-cocone A B C Y)
  (u : X → Y) (H : ternary-join-cocone-map c u ＝ d)
  where

  triangle-ternary-join-cocone-map :
    {l6 : Level} (Z : UU l6) →
    ternary-join-cocone-map d ~ ternary-join-cocone-map c ∘ precomp u Z
  triangle-ternary-join-cocone-map Z k =
    inv
      ( ( ternary-join-cocone-map-comp c u k) ∙
        ( ap (λ e → ternary-join-cocone-map e k) H))

  is-equiv-universal-property-ternary-join :
    universal-property-ternary-join c →
    universal-property-ternary-join d →
    is-equiv u
  is-equiv-universal-property-ternary-join up-c up-d =
    is-equiv-is-equiv-precomp u
      ( λ Z →
        is-equiv-top-map-triangle
          ( ternary-join-cocone-map d)
          ( ternary-join-cocone-map c)
          ( precomp u Z)
          ( triangle-ternary-join-cocone-map Z)
          ( up-c Z)
          ( up-d Z))

module _
  {l1 l2 l3 l4 l5 : Level} {A : UU l1} {B : UU l2} {C : UU l3}
  {X : UU l4} {Y : UU l5}
  (c : ternary-join-cocone A B C X) (d : ternary-join-cocone A B C Y)
  (up-c : universal-property-ternary-join c)
  where

  map-universal-property-ternary-join : X → Y
  map-universal-property-ternary-join = map-inv-is-equiv (up-c Y) d

  compute-map-universal-property-ternary-join :
    ternary-join-cocone-map c map-universal-property-ternary-join ＝ d
  compute-map-universal-property-ternary-join =
    is-section-map-inv-is-equiv (up-c Y) d

  module _
    (up-d : universal-property-ternary-join d)
    where

    is-equiv-map-universal-property-ternary-join :
      is-equiv map-universal-property-ternary-join
    is-equiv-map-universal-property-ternary-join =
      is-equiv-universal-property-ternary-join c d
        ( map-universal-property-ternary-join)
        ( compute-map-universal-property-ternary-join)
        ( up-c)
        ( up-d)
```
