# The inversion mapping torus of the circle

```agda
module synthetic-homotopy-theory.inversion-mapping-torus-circle where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.double-arrows
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.path-algebra
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.coequalizers
open import synthetic-homotopy-theory.coforks
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.universal-property-circle
```

</details>

## Idea

The
{{#concept "inversion mapping torus" Disambiguation="of the circle" Agda=inversion-mapping-torus-𝕊¹}}
of the [circle](synthetic-homotopy-theory.circle.md) is the
[coequalizer](synthetic-homotopy-theory.coequalizers.md) `K` of the identity map
and the inversion map `z ↦ z⁻¹` of the circle. In other words, it is the Klein
bottle.

A map `K → Z` consists of a point `z : Z` and loops `r j : z ＝ z` equipped with
an identification

```text
  (r ∙ j) ∙ r ＝ j.
```

Here `r` is the image of the loop of the circle and `j` is the image of the
path from the base point to itself that is added by the coequalizer. We call
such a triple an
{{#concept "inverted free loop" Agda=inverted-free-loop}}, since the
identification is equivalently an identification `r ∙ j ＝ j ∙ r⁻¹`.

## Definitions

### The inversion map of the circle

```agda
inv-𝕊¹ : 𝕊¹ → 𝕊¹
inv-𝕊¹ = map-apply-universal-property-𝕊¹ base-𝕊¹ (inv loop-𝕊¹)

compute-base-inv-𝕊¹ : inv-𝕊¹ base-𝕊¹ ＝ base-𝕊¹
compute-base-inv-𝕊¹ = base-universal-property-𝕊¹ base-𝕊¹ (inv loop-𝕊¹)

compute-loop-inv-𝕊¹ :
  ap inv-𝕊¹ loop-𝕊¹ ∙ compute-base-inv-𝕊¹ ＝
  compute-base-inv-𝕊¹ ∙ inv loop-𝕊¹
compute-loop-inv-𝕊¹ = loop-universal-property-𝕊¹ base-𝕊¹ (inv loop-𝕊¹)
```

### The inversion mapping torus of the circle

```agda
double-arrow-inversion-mapping-torus-𝕊¹ : double-arrow lzero lzero
double-arrow-inversion-mapping-torus-𝕊¹ = make-double-arrow id inv-𝕊¹

inversion-mapping-torus-𝕊¹ : UU lzero
inversion-mapping-torus-𝕊¹ =
  standard-coequalizer double-arrow-inversion-mapping-torus-𝕊¹

cofork-inversion-mapping-torus-𝕊¹ :
  cofork double-arrow-inversion-mapping-torus-𝕊¹ inversion-mapping-torus-𝕊¹
cofork-inversion-mapping-torus-𝕊¹ =
  cofork-standard-coequalizer double-arrow-inversion-mapping-torus-𝕊¹
```

### Inverted free loops

```agda
module _
  {l : Level} (Z : UU l)
  where

  inverted-free-loop : UU l
  inverted-free-loop =
    Σ ( free-loop Z)
      ( λ α →
        Σ ( base-free-loop α ＝ base-free-loop α)
          ( λ j → (loop-free-loop α ∙ j) ∙ loop-free-loop α ＝ j))
```

### The action of maps on inverted free loops

```agda
ap-concat-concat :
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (h : X → Y)
  {x y z w : X} (p : x ＝ y) (q : y ＝ z) (r : z ＝ w) →
  ap h ((p ∙ q) ∙ r) ＝ (ap h p ∙ ap h q) ∙ ap h r
ap-concat-concat h refl refl r = refl

module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (h : X → Y)
  where

  map-inverted-free-loop : inverted-free-loop X → inverted-free-loop Y
  map-inverted-free-loop ((z , r) , j , ρ) =
    ( ( h z , ap h r) ,
      ( ap h j) ,
      ( inv (ap-concat-concat h r j r) ∙ ap (ap h) ρ))
```

### Identifications of inverted free loops with a fixed base point

```agda
module _
  {l : Level} {Z : UU l} {z : Z}
  where

  eq-inverted-free-loop :
    {r r' : z ＝ z} (α : r ＝ r') {j j' : z ＝ z} (β : j ＝ j')
    {ρ : (r ∙ j) ∙ r ＝ j} {ρ' : (r' ∙ j') ∙ r' ＝ j'} →
    ρ ∙ β ＝
    horizontal-concat-Id² (horizontal-concat-Id² α β) α ∙ ρ' →
    Id {A = inverted-free-loop Z} ((z , r) , j , ρ) ((z , r') , j' , ρ')
  eq-inverted-free-loop {r} refl {j} refl γ =
    ap (λ ρ → ((z , r) , j , ρ)) (inv right-unit ∙ γ)
```

## Properties

### Homotopies between composites of maps with pointed maps

Consider maps `d₁ d₂ : A → B` and `f g : B → X`, an element `a : A` and
identifications `p : d₁ a ＝ b` and `p' : d₂ a ＝ b'`. Then an identification
`f (d₁ a) ＝ g (d₂ a)`, such as the value of a homotopy `f ∘ d₁ ~ g ∘ d₂`,
determines an identification `f b ＝ g b'`.

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {X : UU l3}
  (d₁ d₂ : A → B) (f g : B → X)
  where

  change-of-base-Id :
    {a : A} {b b' : B} (p : d₁ a ＝ b) (p' : d₂ a ＝ b') →
    f (d₁ a) ＝ g (d₂ a) → f b ＝ g b'
  change-of-base-Id p p' η = inv (ap f p) ∙ (η ∙ ap g p')

  is-equiv-change-of-base-Id :
    {a : A} {b b' : B} (p : d₁ a ＝ b) (p' : d₂ a ＝ b') →
    is-equiv (change-of-base-Id p p')
  is-equiv-change-of-base-Id {a} refl refl =
    is-equiv-concat' (f (d₁ a)) refl

module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {X : UU l3} {Y : UU l4}
  (d₁ d₂ : A → B) (f g : B → X) (h : X → Y)
  where

  ap-change-of-base-Id :
    {a : A} {b b' : B} (p : d₁ a ＝ b) (p' : d₂ a ＝ b')
    (η : f (d₁ a) ＝ g (d₂ a)) →
    change-of-base-Id d₁ d₂ (h ∘ f) (h ∘ g) p p' (ap h η) ＝
    ap h (change-of-base-Id d₁ d₂ f g p p' η)
  ap-change-of-base-Id refl refl η = inv (ap-concat h η refl)
```

Now suppose that `d₁` sends a loop `l` to a loop `u` and that `d₂` sends `l` to
the inverse of a loop `v`, up to the given identifications. Then a naturality
square of a homotopy `f ∘ d₁ ~ g ∘ d₂` at `l` determines an identification
`(ap f u ∙ j) ∙ ap g v ＝ j`. We state this for identifications with arbitrary
end points, so that it can be proven by identification elimination.

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {X : UU l3}
  (d₁ d₂ : A → B) (f g : B → X)
  where

  inverting-coherence-change-of-base-Id :
    {a₀ a₂ : A} (l : a₀ ＝ a₂)
    {b₀ b₂ : B} (p₀ : d₁ a₀ ＝ b₀) (p₂ : d₁ a₂ ＝ b₂) (u : b₀ ＝ b₂)
    (s : ap d₁ l ∙ p₂ ＝ p₀ ∙ u)
    {b₀' b₂' : B} (p₀' : d₂ a₀ ＝ b₀') (p₂' : d₂ a₂ ＝ b₂') (v : b₂' ＝ b₀')
    (s' : ap d₂ l ∙ p₂' ＝ p₀' ∙ inv v)
    (η₀ : f (d₁ a₀) ＝ g (d₂ a₀)) (η₂ : f (d₁ a₂) ＝ g (d₂ a₂)) →
    ap (f ∘ d₁) l ∙ η₂ ＝ η₀ ∙ ap (g ∘ d₂) l →
    ( ap f u ∙ change-of-base-Id d₁ d₂ f g p₂ p₂' η₂) ∙ ap g v ＝
    change-of-base-Id d₁ d₂ f g p₀ p₀' η₀
  inverting-coherence-change-of-base-Id
    refl refl ._ refl refl refl ._ refl refl η₀ η₂ ν =
    right-unit ∙ (right-unit ∙ ν)

  is-equiv-inverting-coherence-change-of-base-Id :
    {a₀ a₂ : A} (l : a₀ ＝ a₂)
    {b₀ b₂ : B} (p₀ : d₁ a₀ ＝ b₀) (p₂ : d₁ a₂ ＝ b₂) (u : b₀ ＝ b₂)
    (s : ap d₁ l ∙ p₂ ＝ p₀ ∙ u)
    {b₀' b₂' : B} (p₀' : d₂ a₀ ＝ b₀') (p₂' : d₂ a₂ ＝ b₂') (v : b₂' ＝ b₀')
    (s' : ap d₂ l ∙ p₂' ＝ p₀' ∙ inv v)
    (η₀ : f (d₁ a₀) ＝ g (d₂ a₀)) (η₂ : f (d₁ a₂) ＝ g (d₂ a₂)) →
    is-equiv
      ( inverting-coherence-change-of-base-Id
        l p₀ p₂ u s p₀' p₂' v s' η₀ η₂)
  is-equiv-inverting-coherence-change-of-base-Id
    refl refl ._ refl refl refl ._ refl refl η₀ η₂ =
    is-equiv-comp
      ( concat right-unit (η₀ ∙ refl))
      ( concat right-unit (η₀ ∙ refl))
      ( is-equiv-concat right-unit (η₀ ∙ refl))
      ( is-equiv-concat right-unit (η₀ ∙ refl))
```

This construction is natural with respect to postcomposition.

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {X : UU l3} {Y : UU l4}
  (d₁ d₂ : A → B) (f g : B → X) (h : X → Y)
  where

  naturality-inverting-coherence-change-of-base-Id-refl :
    {x x' : X} (η : x ＝ x') →
    ( right-unit ∙ (right-unit ∙ inv right-unit)) ∙
    ( inv (ap-concat h η refl)) ＝
    ( horizontal-concat-Id²
      ( horizontal-concat-Id²
        ( refl {x = refl {x = h x}})
        ( inv (ap-concat h η refl)))
      ( refl {x = refl {x = h x'}})) ∙
    ( ( inv (ap-concat-concat h refl (η ∙ refl) refl)) ∙
      ( ap (ap h) (right-unit ∙ (right-unit ∙ inv right-unit))))
  naturality-inverting-coherence-change-of-base-Id-refl refl = refl

  naturality-inverting-coherence-change-of-base-Id :
    (H : f ∘ d₁ ~ g ∘ d₂)
    {a₀ a₂ : A} (l : a₀ ＝ a₂)
    {b₀ b₂ : B} (p₀ : d₁ a₀ ＝ b₀) (p₂ : d₁ a₂ ＝ b₂) (u : b₀ ＝ b₂)
    (s : ap d₁ l ∙ p₂ ＝ p₀ ∙ u)
    {b₀' b₂' : B} (p₀' : d₂ a₀ ＝ b₀') (p₂' : d₂ a₂ ＝ b₂') (v : b₂' ＝ b₀')
    (s' : ap d₂ l ∙ p₂' ＝ p₀' ∙ inv v) →
    ( inverting-coherence-change-of-base-Id d₁ d₂ (h ∘ f) (h ∘ g)
      ( l) p₀ p₂ u s p₀' p₂' v s'
      ( ap h (H a₀))
      ( ap h (H a₂))
      ( inv (nat-htpy (h ·l H) l))) ∙
    ( ap-change-of-base-Id d₁ d₂ f g h p₀ p₀' (H a₀)) ＝
    ( horizontal-concat-Id²
      ( horizontal-concat-Id²
        ( ap-comp h f u)
        ( ap-change-of-base-Id d₁ d₂ f g h p₂ p₂' (H a₂)))
      ( ap-comp h g v)) ∙
    ( ( inv
        ( ap-concat-concat h
          ( ap f u)
          ( change-of-base-Id d₁ d₂ f g p₂ p₂' (H a₂))
          ( ap g v))) ∙
      ( ap
        ( ap h)
        ( inverting-coherence-change-of-base-Id d₁ d₂ f g
          ( l) p₀ p₂ u s p₀' p₂' v s'
          ( H a₀)
          ( H a₂)
          ( inv (nat-htpy H l)))))
  naturality-inverting-coherence-change-of-base-Id
    H {a₀} refl refl ._ refl refl refl ._ refl refl =
    naturality-inverting-coherence-change-of-base-Id-refl (H a₀)
```

### The inverted free loop of a cofork under the identity and inversion maps

```agda
module _
  {l : Level} {X : UU l}
  where

  inverted-free-loop-cofork-inversion-𝕊¹ :
    cofork double-arrow-inversion-mapping-torus-𝕊¹ X → inverted-free-loop X
  inverted-free-loop-cofork-inversion-𝕊¹ (f , H) =
    ( ev-free-loop free-loop-𝕊¹ X f ,
      change-of-base-Id id inv-𝕊¹ f f
        ( refl)
        ( compute-base-inv-𝕊¹)
        ( H base-𝕊¹) ,
      inverting-coherence-change-of-base-Id id inv-𝕊¹ f f
        ( loop-𝕊¹)
        ( refl)
        ( refl)
        ( loop-𝕊¹)
        ( right-unit ∙ ap-id loop-𝕊¹)
        ( compute-base-inv-𝕊¹)
        ( compute-base-inv-𝕊¹)
        ( loop-𝕊¹)
        ( compute-loop-inv-𝕊¹)
        ( H base-𝕊¹)
        ( H base-𝕊¹)
        ( inv (nat-htpy H loop-𝕊¹)))

  abstract
    is-equiv-inverted-free-loop-cofork-inversion-𝕊¹ :
      is-equiv inverted-free-loop-cofork-inversion-𝕊¹
    is-equiv-inverted-free-loop-cofork-inversion-𝕊¹ =
      is-equiv-comp
        ( map-Σ
          ( λ α →
            Σ ( base-free-loop α ＝ base-free-loop α)
              ( λ j → (loop-free-loop α ∙ j) ∙ loop-free-loop α ＝ j))
          ( ev-free-loop free-loop-𝕊¹ X)
          ( λ f →
            map-Σ
              ( λ j → (ap f loop-𝕊¹ ∙ j) ∙ ap f loop-𝕊¹ ＝ j)
              ( change-of-base-Id id inv-𝕊¹ f f refl compute-base-inv-𝕊¹)
              ( λ η →
                inverting-coherence-change-of-base-Id id inv-𝕊¹ f f
                  ( loop-𝕊¹)
                  ( refl)
                  ( refl)
                  ( loop-𝕊¹)
                  ( right-unit ∙ ap-id loop-𝕊¹)
                  ( compute-base-inv-𝕊¹)
                  ( compute-base-inv-𝕊¹)
                  ( loop-𝕊¹)
                  ( compute-loop-inv-𝕊¹)
                  ( η)
                  ( η))))
        ( tot (λ f → Eq-free-loop-htpy-𝕊¹ f (f ∘ inv-𝕊¹)))
        ( is-equiv-tot-is-fiberwise-equiv
          ( λ f → is-equiv-Eq-free-loop-htpy-𝕊¹ f (f ∘ inv-𝕊¹)))
        ( is-equiv-map-Σ _
          ( universal-property-𝕊¹ X)
          ( λ f →
            is-equiv-map-Σ _
              ( is-equiv-change-of-base-Id id inv-𝕊¹ f f
                ( refl)
                ( compute-base-inv-𝕊¹))
              ( λ η →
                is-equiv-inverting-coherence-change-of-base-Id id inv-𝕊¹ f f
                  ( loop-𝕊¹)
                  ( refl)
                  ( refl)
                  ( loop-𝕊¹)
                  ( right-unit ∙ ap-id loop-𝕊¹)
                  ( compute-base-inv-𝕊¹)
                  ( compute-base-inv-𝕊¹)
                  ( loop-𝕊¹)
                  ( compute-loop-inv-𝕊¹)
                  ( η)
                  ( η))))
```

### Naturality of the inverted free loop of a cofork

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2}
  (e : cofork double-arrow-inversion-mapping-torus-𝕊¹ X) (h : X → Y)
  where

  naturality-inverted-free-loop-cofork-inversion-𝕊¹ :
    inverted-free-loop-cofork-inversion-𝕊¹
      ( cofork-map double-arrow-inversion-mapping-torus-𝕊¹ e h) ＝
    map-inverted-free-loop h (inverted-free-loop-cofork-inversion-𝕊¹ e)
  naturality-inverted-free-loop-cofork-inversion-𝕊¹ =
    eq-inverted-free-loop
      ( ap-comp h (pr1 e) loop-𝕊¹)
      ( ap-change-of-base-Id id inv-𝕊¹ (pr1 e) (pr1 e) h
        ( refl)
        ( compute-base-inv-𝕊¹)
        ( pr2 e base-𝕊¹))
      ( naturality-inverting-coherence-change-of-base-Id
        id inv-𝕊¹ (pr1 e) (pr1 e) h
        ( pr2 e)
        ( loop-𝕊¹)
        ( refl)
        ( refl)
        ( loop-𝕊¹)
        ( right-unit ∙ ap-id loop-𝕊¹)
        ( compute-base-inv-𝕊¹)
        ( compute-base-inv-𝕊¹)
        ( loop-𝕊¹)
        ( compute-loop-inv-𝕊¹))
```

### The universal property of the inversion mapping torus with respect to inverted free loops

```agda
module _
  {l : Level} (X : UU l)
  where

  ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ :
    (inversion-mapping-torus-𝕊¹ → X) → inverted-free-loop X
  ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ =
    ( inverted-free-loop-cofork-inversion-𝕊¹) ∘
    ( cofork-map
      ( double-arrow-inversion-mapping-torus-𝕊¹)
      ( cofork-inversion-mapping-torus-𝕊¹))

  is-equiv-ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ :
    is-equiv ev-inverted-free-loop-inversion-mapping-torus-𝕊¹
  is-equiv-ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ =
    is-equiv-comp
      ( inverted-free-loop-cofork-inversion-𝕊¹)
      ( cofork-map
        ( double-arrow-inversion-mapping-torus-𝕊¹)
        ( cofork-inversion-mapping-torus-𝕊¹))
      ( up-standard-coequalizer double-arrow-inversion-mapping-torus-𝕊¹ X)
      ( is-equiv-inverted-free-loop-cofork-inversion-𝕊¹)

inverted-free-loop-inversion-mapping-torus-𝕊¹ :
  inverted-free-loop inversion-mapping-torus-𝕊¹
inverted-free-loop-inversion-mapping-torus-𝕊¹ =
  inverted-free-loop-cofork-inversion-𝕊¹ cofork-inversion-mapping-torus-𝕊¹

compute-ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ :
  {l : Level} {X : UU l} (h : inversion-mapping-torus-𝕊¹ → X) →
  ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ X h ＝
  map-inverted-free-loop h inverted-free-loop-inversion-mapping-torus-𝕊¹
compute-ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ =
  naturality-inverted-free-loop-cofork-inversion-𝕊¹
    ( cofork-inversion-mapping-torus-𝕊¹)
```

### The point and the two loops of the inversion mapping torus

```agda
point-inversion-mapping-torus-𝕊¹ : inversion-mapping-torus-𝕊¹
point-inversion-mapping-torus-𝕊¹ =
  base-free-loop (pr1 inverted-free-loop-inversion-mapping-torus-𝕊¹)

fiber-loop-inversion-mapping-torus-𝕊¹ :
  point-inversion-mapping-torus-𝕊¹ ＝ point-inversion-mapping-torus-𝕊¹
fiber-loop-inversion-mapping-torus-𝕊¹ =
  loop-free-loop (pr1 inverted-free-loop-inversion-mapping-torus-𝕊¹)

base-loop-inversion-mapping-torus-𝕊¹ :
  point-inversion-mapping-torus-𝕊¹ ＝ point-inversion-mapping-torus-𝕊¹
base-loop-inversion-mapping-torus-𝕊¹ =
  pr1 (pr2 inverted-free-loop-inversion-mapping-torus-𝕊¹)

coherence-loops-inversion-mapping-torus-𝕊¹ :
  ( fiber-loop-inversion-mapping-torus-𝕊¹ ∙
    base-loop-inversion-mapping-torus-𝕊¹) ∙
  ( fiber-loop-inversion-mapping-torus-𝕊¹) ＝
  base-loop-inversion-mapping-torus-𝕊¹
coherence-loops-inversion-mapping-torus-𝕊¹ =
  pr2 (pr2 inverted-free-loop-inversion-mapping-torus-𝕊¹)
```
