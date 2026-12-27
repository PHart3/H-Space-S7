# The double of the Möbius band

```agda
module synthetic-homotopy-theory.double-mobius-band where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.contractible-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.equivalences-contractible-types
open import foundation.function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.path-algebra
open import foundation.precomposition-functions
open import foundation.sections
open import foundation.torsorial-type-families
open import foundation.universal-property-equivalences
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import synthetic-homotopy-theory.circle
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.free-loops
open import synthetic-homotopy-theory.homotopies-maps-out-of-circle
open import synthetic-homotopy-theory.inversion-mapping-torus-circle
open import synthetic-homotopy-theory.universal-property-circle
open import synthetic-homotopy-theory.universal-property-pushouts
```

</details>

## Idea

The **double of the Möbius band** is the
[pushout](synthetic-homotopy-theory.pushouts.md) `W'` of the span

```text
        z ↦ z²        z ↦ z²
  𝕊¹ <--------- 𝕊¹ ---------> 𝕊¹.
```

More generally, consider a pushout `P` of a span `𝕊¹ <- 𝕊¹ -> 𝕊¹` of two pointed
maps that send the loop of the [circle](synthetic-homotopy-theory.circle.md) to
its square. A map `P → Z` consists of
[free loops](synthetic-homotopy-theory.free-loops.md) `(z , x)` and `(z' , y)`
in `Z` equipped with an identification `γ : z ＝ z'` such that the square

```text
          x ∙ x
     z ---------> z
     |            |
   γ |            | γ
     ∨            ∨
     z' --------> z'
          y ∙ y
```

commutes. We call this a
{{#concept "pair of free loops with equal squares" Agda=pair-of-free-loops-with-equal-squares}}.
The substitution `j := x` and `r := y⁻¹ ∙ x`, for `γ` the reflexivity
identification, turns pairs of free loops with equal squares into
[inverted free loops](synthetic-homotopy-theory.inversion-mapping-torus-circle.md).
It follows that `P` is equivalent to the inversion mapping torus of the circle,
i.e., to the Klein bottle.

## Definitions

### Pairs of free loops with equal squares

```agda
square-free-loop : {l : Level} {Z : UU l} → free-loop Z → free-loop Z
square-free-loop (z , x) = (z , x ∙ x)

module _
  {l : Level} (Z : UU l)
  where

  pair-of-free-loops-with-equal-squares : UU l
  pair-of-free-loops-with-equal-squares =
    Σ ( free-loop Z)
      ( λ α →
        Σ ( free-loop Z)
          ( λ β → Eq-free-loop (square-free-loop α) (square-free-loop β)))
```

### The action of maps on pairs of free loops with equal squares

```agda
ap-concat-concat' :
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (h : X → Y)
  {x y z w : X} (p : x ＝ y) (q : y ＝ z) (r : z ＝ w) →
  ap h (p ∙ (q ∙ r)) ＝ ap h p ∙ (ap h q ∙ ap h r)
ap-concat-concat' h refl refl r = refl

module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (h : X → Y)
  where

  map-coherence-equal-squares :
    {a b c d a' b' : X}
    (x₁ : a ＝ b) (x₂ : b ＝ c) (γ₂ : c ＝ d)
    (γ₀ : a ＝ a') (y₁ : a' ＝ b') (y₂ : b' ＝ d) →
    (x₁ ∙ x₂) ∙ γ₂ ＝ γ₀ ∙ (y₁ ∙ y₂) →
    (ap h x₁ ∙ ap h x₂) ∙ ap h γ₂ ＝ ap h γ₀ ∙ (ap h y₁ ∙ ap h y₂)
  map-coherence-equal-squares x₁ x₂ γ₂ γ₀ y₁ y₂ ρ =
    ( inv (ap-concat-concat h x₁ x₂ γ₂)) ∙
    ( ap (ap h) ρ ∙ ap-concat-concat' h γ₀ y₁ y₂)

  map-pair-of-free-loops-with-equal-squares :
    pair-of-free-loops-with-equal-squares X →
    pair-of-free-loops-with-equal-squares Y
  map-pair-of-free-loops-with-equal-squares ((z , x) , (z' , y) , γ , ρ) =
    ( ( h z , ap h x) ,
      ( h z' , ap h y) ,
      ( ap h γ) ,
      ( map-coherence-equal-squares x x γ γ y y ρ))
```

### Identifications of pairs of free loops with equal squares with fixed base points

```agda
module _
  {l : Level} {Z : UU l} {z z' : Z}
  where

  eq-pair-of-free-loops-with-equal-squares :
    {x x' : z ＝ z} (α : x ＝ x') {y y' : z' ＝ z'} (β : y ＝ y')
    {γ γ' : z ＝ z'} (δ : γ ＝ γ')
    {ρ : (x ∙ x) ∙ γ ＝ γ ∙ (y ∙ y)} {ρ' : (x' ∙ x') ∙ γ' ＝ γ' ∙ (y' ∙ y')} →
    ρ ∙ horizontal-concat-Id² δ (horizontal-concat-Id² β β) ＝
    horizontal-concat-Id² (horizontal-concat-Id² α α) δ ∙ ρ' →
    Id
      { A = pair-of-free-loops-with-equal-squares Z}
      ( (z , x) , (z' , y) , γ , ρ)
      ( (z , x') , (z' , y') , γ' , ρ')
  eq-pair-of-free-loops-with-equal-squares {x} refl {y} refl {γ} refl ε =
    ap (λ ρ → ((z , x) , (z' , y) , γ , ρ)) (inv right-unit ∙ ε)
```

## Properties

### Homotopies between composites of maps with pointed maps that square a loop

Consider maps `d₁ d₂ : A → B` that send a loop `l` to squares of loops, up to
given identifications. Then a naturality square of a homotopy `f ∘ d₁ ~ g ∘ d₂`
at `l` determines a commuting square as in the definition of pairs of free
loops with equal squares. We state this for identifications with arbitrary end
points.

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {X : UU l3}
  (d₁ d₂ : A → B) (f g : B → X)
  where

  squaring-coherence-change-of-base-Id :
    {a₀ a₂ : A} (l : a₀ ＝ a₂)
    {b₀ b₁ b₂ : B} (p₀ : d₁ a₀ ＝ b₀) (p₂ : d₁ a₂ ＝ b₂)
    (u₁ : b₀ ＝ b₁) (u₂ : b₁ ＝ b₂)
    (s : ap d₁ l ∙ p₂ ＝ p₀ ∙ (u₁ ∙ u₂))
    {b₀' b₁' b₂' : B} (p₀' : d₂ a₀ ＝ b₀') (p₂' : d₂ a₂ ＝ b₂')
    (v₁ : b₀' ＝ b₁') (v₂ : b₁' ＝ b₂')
    (s' : ap d₂ l ∙ p₂' ＝ p₀' ∙ (v₁ ∙ v₂))
    (η₀ : f (d₁ a₀) ＝ g (d₂ a₀)) (η₂ : f (d₁ a₂) ＝ g (d₂ a₂)) →
    ap (f ∘ d₁) l ∙ η₂ ＝ η₀ ∙ ap (g ∘ d₂) l →
    ( ap f u₁ ∙ ap f u₂) ∙ change-of-base-Id d₁ d₂ f g p₂ p₂' η₂ ＝
    change-of-base-Id d₁ d₂ f g p₀ p₀' η₀ ∙ (ap g v₁ ∙ ap g v₂)
  squaring-coherence-change-of-base-Id
    refl refl ._ refl refl refl refl ._ refl refl refl η₀ η₂ ν =
    right-unit ∙ (ν ∙ inv right-unit)

  is-equiv-squaring-coherence-change-of-base-Id :
    {a₀ a₂ : A} (l : a₀ ＝ a₂)
    {b₀ b₁ b₂ : B} (p₀ : d₁ a₀ ＝ b₀) (p₂ : d₁ a₂ ＝ b₂)
    (u₁ : b₀ ＝ b₁) (u₂ : b₁ ＝ b₂)
    (s : ap d₁ l ∙ p₂ ＝ p₀ ∙ (u₁ ∙ u₂))
    {b₀' b₁' b₂' : B} (p₀' : d₂ a₀ ＝ b₀') (p₂' : d₂ a₂ ＝ b₂')
    (v₁ : b₀' ＝ b₁') (v₂ : b₁' ＝ b₂')
    (s' : ap d₂ l ∙ p₂' ＝ p₀' ∙ (v₁ ∙ v₂))
    (η₀ : f (d₁ a₀) ＝ g (d₂ a₀)) (η₂ : f (d₁ a₂) ＝ g (d₂ a₂)) →
    is-equiv
      ( squaring-coherence-change-of-base-Id
        l p₀ p₂ u₁ u₂ s p₀' p₂' v₁ v₂ s' η₀ η₂)
  is-equiv-squaring-coherence-change-of-base-Id
    refl refl ._ refl refl refl refl ._ refl refl refl η₀ η₂ =
    is-equiv-comp
      ( concat right-unit ((η₀ ∙ refl) ∙ refl))
      ( concat' η₂ (inv right-unit))
      ( is-equiv-concat' η₂ (inv right-unit))
      ( is-equiv-concat right-unit ((η₀ ∙ refl) ∙ refl))

module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {X : UU l3} {Y : UU l4}
  (d₁ d₂ : A → B) (f g : B → X) (h : X → Y)
  where

  naturality-squaring-coherence-change-of-base-Id-refl :
    {x x' : X} (η : x ＝ x') →
    ( right-unit ∙ (inv right-unit ∙ inv right-unit)) ∙
    ( horizontal-concat-Id²
      ( inv (ap-concat h η refl))
      ( horizontal-concat-Id²
        ( refl {x = refl {x = h x'}})
        ( refl {x = refl {x = h x'}}))) ＝
    ( horizontal-concat-Id²
      ( horizontal-concat-Id²
        ( refl {x = refl {x = h x}})
        ( refl {x = refl {x = h x}}))
      ( inv (ap-concat h η refl))) ∙
    ( map-coherence-equal-squares h refl refl (η ∙ refl) (η ∙ refl) refl refl
      ( right-unit ∙ (inv right-unit ∙ inv right-unit)))
  naturality-squaring-coherence-change-of-base-Id-refl refl = refl

  naturality-squaring-coherence-change-of-base-Id :
    (H : f ∘ d₁ ~ g ∘ d₂)
    {a₀ a₂ : A} (l : a₀ ＝ a₂)
    {b₀ b₁ b₂ : B} (p₀ : d₁ a₀ ＝ b₀) (p₂ : d₁ a₂ ＝ b₂)
    (u₁ : b₀ ＝ b₁) (u₂ : b₁ ＝ b₂)
    (s : ap d₁ l ∙ p₂ ＝ p₀ ∙ (u₁ ∙ u₂))
    {b₀' b₁' b₂' : B} (p₀' : d₂ a₀ ＝ b₀') (p₂' : d₂ a₂ ＝ b₂')
    (v₁ : b₀' ＝ b₁') (v₂ : b₁' ＝ b₂')
    (s' : ap d₂ l ∙ p₂' ＝ p₀' ∙ (v₁ ∙ v₂)) →
    ( squaring-coherence-change-of-base-Id d₁ d₂ (h ∘ f) (h ∘ g)
      ( l) p₀ p₂ u₁ u₂ s p₀' p₂' v₁ v₂ s'
      ( ap h (H a₀))
      ( ap h (H a₂))
      ( inv (nat-htpy (h ·l H) l))) ∙
    ( horizontal-concat-Id²
      ( ap-change-of-base-Id d₁ d₂ f g h p₀ p₀' (H a₀))
      ( horizontal-concat-Id² (ap-comp h g v₁) (ap-comp h g v₂))) ＝
    ( horizontal-concat-Id²
      ( horizontal-concat-Id² (ap-comp h f u₁) (ap-comp h f u₂))
      ( ap-change-of-base-Id d₁ d₂ f g h p₂ p₂' (H a₂))) ∙
    ( map-coherence-equal-squares h
      ( ap f u₁)
      ( ap f u₂)
      ( change-of-base-Id d₁ d₂ f g p₂ p₂' (H a₂))
      ( change-of-base-Id d₁ d₂ f g p₀ p₀' (H a₀))
      ( ap g v₁)
      ( ap g v₂)
      ( squaring-coherence-change-of-base-Id d₁ d₂ f g
        ( l) p₀ p₂ u₁ u₂ s p₀' p₂' v₁ v₂ s'
        ( H a₀)
        ( H a₂)
        ( inv (nat-htpy H l))))
  naturality-squaring-coherence-change-of-base-Id
    H {a₀} refl refl ._ refl refl refl refl ._ refl refl refl =
    naturality-squaring-coherence-change-of-base-Id-refl (H a₀)
```

### Homotopies between composites of maps that send a loop to given loops

Consider maps `d₁ d₂ : A → B` that send a loop `l` to loops `u` and `v`, up to
given identifications. Then a naturality square of a homotopy `f ∘ d₁ ~ g ∘ d₂`
at `l` determines a commuting square with sides `ap f u` and `ap g v`.

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {X : UU l3}
  (d₁ d₂ : A → B) (f g : B → X)
  where

  coherence-change-of-base-Id :
    {a₀ a₂ : A} (l : a₀ ＝ a₂)
    {b₀ b₂ : B} (p₀ : d₁ a₀ ＝ b₀) (p₂ : d₁ a₂ ＝ b₂) (u : b₀ ＝ b₂)
    (s : ap d₁ l ∙ p₂ ＝ p₀ ∙ u)
    {b₀' b₂' : B} (p₀' : d₂ a₀ ＝ b₀') (p₂' : d₂ a₂ ＝ b₂') (v : b₀' ＝ b₂')
    (s' : ap d₂ l ∙ p₂' ＝ p₀' ∙ v)
    (η₀ : f (d₁ a₀) ＝ g (d₂ a₀)) (η₂ : f (d₁ a₂) ＝ g (d₂ a₂)) →
    ap (f ∘ d₁) l ∙ η₂ ＝ η₀ ∙ ap (g ∘ d₂) l →
    ap f u ∙ change-of-base-Id d₁ d₂ f g p₂ p₂' η₂ ＝
    change-of-base-Id d₁ d₂ f g p₀ p₀' η₀ ∙ ap g v
  coherence-change-of-base-Id
    refl refl ._ refl refl refl ._ refl refl η₀ η₂ ν =
    right-unit ∙ (ν ∙ inv right-unit)
```

### The pair of free loops with equal squares of a cocone under two squaring maps

```agda
module _
  (d₁ d₂ : 𝕊¹ → 𝕊¹)
  (p₁ : d₁ base-𝕊¹ ＝ base-𝕊¹)
  (s₁ : ap d₁ loop-𝕊¹ ∙ p₁ ＝ p₁ ∙ (loop-𝕊¹ ∙ loop-𝕊¹))
  (p₂ : d₂ base-𝕊¹ ＝ base-𝕊¹)
  (s₂ : ap d₂ loop-𝕊¹ ∙ p₂ ＝ p₂ ∙ (loop-𝕊¹ ∙ loop-𝕊¹))
  where

  module _
    {l : Level} {X : UU l}
    where

    pair-of-free-loops-with-equal-squares-cocone :
      cocone d₁ d₂ X → pair-of-free-loops-with-equal-squares X
    pair-of-free-loops-with-equal-squares-cocone (f , g , H) =
      ( ev-free-loop free-loop-𝕊¹ X f ,
        ev-free-loop free-loop-𝕊¹ X g ,
        change-of-base-Id d₁ d₂ f g p₁ p₂ (H base-𝕊¹) ,
        squaring-coherence-change-of-base-Id d₁ d₂ f g
          ( loop-𝕊¹)
          ( p₁)
          ( p₁)
          ( loop-𝕊¹)
          ( loop-𝕊¹)
          ( s₁)
          ( p₂)
          ( p₂)
          ( loop-𝕊¹)
          ( loop-𝕊¹)
          ( s₂)
          ( H base-𝕊¹)
          ( H base-𝕊¹)
          ( inv (nat-htpy H loop-𝕊¹)))

    abstract
      is-equiv-pair-of-free-loops-with-equal-squares-cocone :
        is-equiv pair-of-free-loops-with-equal-squares-cocone
      is-equiv-pair-of-free-loops-with-equal-squares-cocone =
        is-equiv-comp
          ( map-Σ
            ( λ α →
              Σ ( free-loop X)
                ( λ β →
                  Eq-free-loop (square-free-loop α) (square-free-loop β)))
            ( ev-free-loop free-loop-𝕊¹ X)
            ( λ f →
              map-Σ
                ( λ β →
                  Eq-free-loop
                    ( square-free-loop (ev-free-loop free-loop-𝕊¹ X f))
                    ( square-free-loop β))
                ( ev-free-loop free-loop-𝕊¹ X)
                ( λ g →
                  map-Σ
                    ( λ γ →
                      ( ap f loop-𝕊¹ ∙ ap f loop-𝕊¹) ∙ γ ＝
                      γ ∙ (ap g loop-𝕊¹ ∙ ap g loop-𝕊¹))
                    ( change-of-base-Id d₁ d₂ f g p₁ p₂)
                    ( λ η →
                      squaring-coherence-change-of-base-Id d₁ d₂ f g
                        ( loop-𝕊¹)
                        ( p₁)
                        ( p₁)
                        ( loop-𝕊¹)
                        ( loop-𝕊¹)
                        ( s₁)
                        ( p₂)
                        ( p₂)
                        ( loop-𝕊¹)
                        ( loop-𝕊¹)
                        ( s₂)
                        ( η)
                        ( η)))))
          ( tot
            ( λ f → tot (λ g → Eq-free-loop-htpy-𝕊¹ (f ∘ d₁) (g ∘ d₂))))
          ( is-equiv-tot-is-fiberwise-equiv
            ( λ f →
              is-equiv-tot-is-fiberwise-equiv
                ( λ g → is-equiv-Eq-free-loop-htpy-𝕊¹ (f ∘ d₁) (g ∘ d₂))))
          ( is-equiv-map-Σ _
            ( universal-property-𝕊¹ X)
            ( λ f →
              is-equiv-map-Σ _
                ( universal-property-𝕊¹ X)
                ( λ g →
                  is-equiv-map-Σ _
                    ( is-equiv-change-of-base-Id d₁ d₂ f g p₁ p₂)
                    ( λ η →
                      is-equiv-squaring-coherence-change-of-base-Id
                        d₁ d₂ f g
                        ( loop-𝕊¹)
                        ( p₁)
                        ( p₁)
                        ( loop-𝕊¹)
                        ( loop-𝕊¹)
                        ( s₁)
                        ( p₂)
                        ( p₂)
                        ( loop-𝕊¹)
                        ( loop-𝕊¹)
                        ( s₂)
                        ( η)
                        ( η)))))

  module _
    {l1 l2 : Level} {X : UU l1} {Y : UU l2} (c : cocone d₁ d₂ X) (h : X → Y)
    where

    naturality-pair-of-free-loops-with-equal-squares-cocone :
      pair-of-free-loops-with-equal-squares-cocone (cocone-map d₁ d₂ c h) ＝
      map-pair-of-free-loops-with-equal-squares h
        ( pair-of-free-loops-with-equal-squares-cocone c)
    naturality-pair-of-free-loops-with-equal-squares-cocone =
      eq-pair-of-free-loops-with-equal-squares
        ( ap-comp h (pr1 c) loop-𝕊¹)
        ( ap-comp h (pr1 (pr2 c)) loop-𝕊¹)
        ( ap-change-of-base-Id d₁ d₂ (pr1 c) (pr1 (pr2 c)) h
          ( p₁)
          ( p₂)
          ( pr2 (pr2 c) base-𝕊¹))
        ( naturality-squaring-coherence-change-of-base-Id
          d₁ d₂ (pr1 c) (pr1 (pr2 c)) h
          ( pr2 (pr2 c))
          ( loop-𝕊¹)
          ( p₁)
          ( p₁)
          ( loop-𝕊¹)
          ( loop-𝕊¹)
          ( s₁)
          ( p₂)
          ( p₂)
          ( loop-𝕊¹)
          ( loop-𝕊¹)
          ( s₂))
```

### Pairs of free loops with equal squares are inverted free loops

```agda
module _
  {l : Level} {Z : UU l}
  where

  coherence-inverted-free-loop-equal-squares :
    {a b c b' m : Z}
    (x₁ : a ＝ b) (x₂ : b ＝ c) (y₁ : a ＝ b') (y₂ : b' ＝ c) (x₃ : b' ＝ m) →
    (x₁ ∙ x₂) ∙ refl ＝ y₁ ∙ y₂ →
    ((inv y₁ ∙ x₁) ∙ x₂) ∙ (inv y₂ ∙ x₃) ＝ x₃
  coherence-inverted-free-loop-equal-squares refl refl refl ._ refl refl = refl

  abstract
    is-equiv-coherence-inverted-free-loop-equal-squares :
      {a b c b' m : Z}
      (x₁ : a ＝ b) (x₂ : b ＝ c) (y₁ : a ＝ b') (y₂ : b' ＝ c) (x₃ : b' ＝ m) →
      is-equiv (coherence-inverted-free-loop-equal-squares x₁ x₂ y₁ y₂ x₃)
    is-equiv-coherence-inverted-free-loop-equal-squares
      {a} refl refl refl y₂ refl =
      is-fiberwise-equiv-is-equiv-tot
        { f =
          λ y →
          coherence-inverted-free-loop-equal-squares refl refl refl y refl}
        ( is-equiv-is-contr _
          ( is-torsorial-Id refl)
          ( is-contr-map-is-equiv
            ( is-equiv-comp
              ( concat' a refl)
              ( inv)
              ( is-equiv-inv a a)
              ( is-equiv-concat' a refl))
            ( refl)))
        ( y₂)

  inverted-free-loop-pair-of-free-loops-with-equal-squares :
    pair-of-free-loops-with-equal-squares Z → inverted-free-loop Z
  inverted-free-loop-pair-of-free-loops-with-equal-squares
    ((z , x) , (.z , y) , refl , ρ) =
    ( ( z , inv y ∙ x) ,
      ( x) ,
      ( coherence-inverted-free-loop-equal-squares x x y y x ρ))
```

To show that this map is an equivalence, we first remove the contractible choice
of the second base point.

```agda
  pair-of-loops-with-equal-squares : UU l
  pair-of-loops-with-equal-squares =
    Σ ( free-loop Z)
      ( λ α →
        Σ ( base-free-loop α ＝ base-free-loop α)
          ( λ y → (loop-free-loop α ∙ loop-free-loop α) ∙ refl ＝ y ∙ y))

  pair-of-free-loops-pair-of-loops-with-equal-squares :
    pair-of-loops-with-equal-squares → pair-of-free-loops-with-equal-squares Z
  pair-of-free-loops-pair-of-loops-with-equal-squares (α , y , ρ) =
    ( α , (base-free-loop α , y) , refl , ρ)

  pair-of-loops-pair-of-free-loops-with-equal-squares :
    pair-of-free-loops-with-equal-squares Z → pair-of-loops-with-equal-squares
  pair-of-loops-pair-of-free-loops-with-equal-squares
    (α , (._ , y) , refl , ρ) =
    ( α , y , ρ)

  is-section-pair-of-loops-pair-of-free-loops-with-equal-squares :
    is-section
      ( pair-of-free-loops-pair-of-loops-with-equal-squares)
      ( pair-of-loops-pair-of-free-loops-with-equal-squares)
  is-section-pair-of-loops-pair-of-free-loops-with-equal-squares
    (α , (._ , y) , refl , ρ) =
    refl

  is-equiv-pair-of-free-loops-pair-of-loops-with-equal-squares :
    is-equiv pair-of-free-loops-pair-of-loops-with-equal-squares
  is-equiv-pair-of-free-loops-pair-of-loops-with-equal-squares =
    is-equiv-is-invertible
      ( pair-of-loops-pair-of-free-loops-with-equal-squares)
      ( is-section-pair-of-loops-pair-of-free-loops-with-equal-squares)
      ( refl-htpy)

  swap-loops-inverted-free-loop :
    Σ ( free-loop Z)
      ( λ α →
        Σ ( base-free-loop α ＝ base-free-loop α)
          ( λ r → (r ∙ loop-free-loop α) ∙ r ＝ loop-free-loop α)) →
    inverted-free-loop Z
  swap-loops-inverted-free-loop ((z , j) , r , ρ) = ((z , r) , j , ρ)

  is-equiv-swap-loops-inverted-free-loop :
    is-equiv swap-loops-inverted-free-loop
  is-equiv-swap-loops-inverted-free-loop =
    is-equiv-is-invertible
      ( λ ((z , r) , j , ρ) → ((z , j) , r , ρ))
      ( refl-htpy)
      ( refl-htpy)

  abstract
    is-equiv-inverted-free-loop-pair-of-free-loops-with-equal-squares :
      is-equiv inverted-free-loop-pair-of-free-loops-with-equal-squares
    is-equiv-inverted-free-loop-pair-of-free-loops-with-equal-squares =
      is-equiv-left-factor
        ( inverted-free-loop-pair-of-free-loops-with-equal-squares)
        ( pair-of-free-loops-pair-of-loops-with-equal-squares)
        ( is-equiv-comp
          ( swap-loops-inverted-free-loop)
          ( tot
            ( λ α →
              map-Σ
                ( λ r → (r ∙ loop-free-loop α) ∙ r ＝ loop-free-loop α)
                ( λ y → inv y ∙ loop-free-loop α)
                ( λ y →
                  coherence-inverted-free-loop-equal-squares
                    ( loop-free-loop α)
                    ( loop-free-loop α)
                    ( y)
                    ( y)
                    ( loop-free-loop α))))
          ( is-equiv-tot-is-fiberwise-equiv
            ( λ α →
              is-equiv-map-Σ _
                ( is-equiv-comp
                  ( concat' (base-free-loop α) (loop-free-loop α))
                  ( inv)
                  ( is-equiv-inv (base-free-loop α) (base-free-loop α))
                  ( is-equiv-concat' (base-free-loop α) (loop-free-loop α)))
                ( λ y →
                  is-equiv-coherence-inverted-free-loop-equal-squares
                    ( loop-free-loop α)
                    ( loop-free-loop α)
                    ( y)
                    ( y)
                    ( loop-free-loop α))))
          ( is-equiv-swap-loops-inverted-free-loop))
        ( is-equiv-pair-of-free-loops-pair-of-loops-with-equal-squares)
```

### Naturality of the inverted free loop of a pair of free loops with equal squares

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} (h : X → Y)
  where

  compute-ap-inv-concat :
    {a b b' : X} (y : a ＝ b') (x : a ＝ b) →
    inv (ap h y) ∙ ap h x ＝ ap h (inv y ∙ x)
  compute-ap-inv-concat refl x = refl

  naturality-coherence-inverted-free-loop-equal-squares :
    {a b c b' m : X}
    (x₁ : a ＝ b) (x₂ : b ＝ c) (y₁ : a ＝ b') (y₂ : b' ＝ c) (x₃ : b' ＝ m)
    (ρ : (x₁ ∙ x₂) ∙ refl ＝ y₁ ∙ y₂) →
    ( coherence-inverted-free-loop-equal-squares
      ( ap h x₁)
      ( ap h x₂)
      ( ap h y₁)
      ( ap h y₂)
      ( ap h x₃)
      ( map-coherence-equal-squares h x₁ x₂ refl refl y₁ y₂ ρ)) ∙
    ( refl) ＝
    ( horizontal-concat-Id²
      ( horizontal-concat-Id² (compute-ap-inv-concat y₁ x₁) refl)
      ( compute-ap-inv-concat y₂ x₃)) ∙
    ( ( inv (ap-concat-concat h (inv y₁ ∙ x₁) x₂ (inv y₂ ∙ x₃))) ∙
      ( ap
        ( ap h)
        ( coherence-inverted-free-loop-equal-squares x₁ x₂ y₁ y₂ x₃ ρ)))
  naturality-coherence-inverted-free-loop-equal-squares
    refl refl refl ._ refl refl =
    refl

  naturality-inverted-free-loop-pair-of-free-loops-with-equal-squares :
    (δ : pair-of-free-loops-with-equal-squares X) →
    inverted-free-loop-pair-of-free-loops-with-equal-squares
      ( map-pair-of-free-loops-with-equal-squares h δ) ＝
    map-inverted-free-loop h
      ( inverted-free-loop-pair-of-free-loops-with-equal-squares δ)
  naturality-inverted-free-loop-pair-of-free-loops-with-equal-squares
    ((z , x) , (.z , y) , refl , ρ) =
    eq-inverted-free-loop
      ( compute-ap-inv-concat y x)
      ( refl)
      ( naturality-coherence-inverted-free-loop-equal-squares x x y y x ρ)
```

### The action of a map on the loops of a pair of free loops with equal squares

Consider a pair of free loops `(z , x)` and `(z' , y)` with equal squares along
`γ : z ＝ z'`, and a map `h` that sends its inverted free loop to the inverted
free loop `(z₀ , r₀ , j₀)`. Then `h` sends the loop `x ∙ x` to `j₀ ∙ j₀` and the
loop `(x ∙ (γ ∙ y ∙ γ⁻¹))⁻¹ ∙ (x ∙ x)` to `r₀`.

```agda
module _
  {l1 l2 : Level} {Z : UU l1} {Z' : UU l2} (h : Z → Z')
  where

  compute-inv-concat-concat-Id :
    {a b c d : Z} (x₁ : a ＝ b) (y : b ＝ c) (x₂ : b ＝ d) →
    inv (x₁ ∙ (y ∙ refl)) ∙ (x₁ ∙ x₂) ＝ inv y ∙ x₂
  compute-inv-concat-concat-Id refl refl refl = refl

  Eq-loops-map-inverted-free-loop-pair-of-free-loops-with-equal-squares :
    {z z' : Z} (x : z ＝ z) (y : z' ＝ z') (γ : z ＝ z')
    (ρ : (x ∙ x) ∙ γ ＝ γ ∙ (y ∙ y))
    {z₀ : Z'} {r₀ j₀ : z₀ ＝ z₀} {ρ₀ : (r₀ ∙ j₀) ∙ r₀ ＝ j₀} →
    map-inverted-free-loop h
      ( inverted-free-loop-pair-of-free-loops-with-equal-squares
        ( (z , x) , (z' , y) , γ , ρ)) ＝
    ( (z₀ , r₀) , j₀ , ρ₀) →
    Σ ( h z ＝ z₀)
      ( λ e →
        ( ap h (x ∙ x) ∙ e ＝ e ∙ (j₀ ∙ j₀)) ×
        ( ap h (inv (x ∙ (γ ∙ (y ∙ inv γ))) ∙ (x ∙ x)) ∙ e ＝ e ∙ r₀))
  Eq-loops-map-inverted-free-loop-pair-of-free-loops-with-equal-squares
    x y refl ρ refl =
    ( refl ,
      right-unit ∙ ap-concat h x x ,
      right-unit ∙ ap (ap h) (compute-inv-concat-concat-Id x y x))
```

### Pushouts of two squaring maps of the circle are equivalent to the inversion mapping torus

```agda
module _
  (d₁ d₂ : 𝕊¹ → 𝕊¹)
  (p₁ : d₁ base-𝕊¹ ＝ base-𝕊¹)
  (s₁ : ap d₁ loop-𝕊¹ ∙ p₁ ＝ p₁ ∙ (loop-𝕊¹ ∙ loop-𝕊¹))
  (p₂ : d₂ base-𝕊¹ ＝ base-𝕊¹)
  (s₂ : ap d₂ loop-𝕊¹ ∙ p₂ ＝ p₂ ∙ (loop-𝕊¹ ∙ loop-𝕊¹))
  {l1 : Level} {P : UU l1} (c : cocone d₁ d₂ P)
  (up-c : universal-property-pushout d₁ d₂ c)
  where

  ev-pair-of-free-loops-with-equal-squares :
    {l : Level} (X : UU l) → (P → X) → pair-of-free-loops-with-equal-squares X
  ev-pair-of-free-loops-with-equal-squares X =
    ( pair-of-free-loops-with-equal-squares-cocone d₁ d₂ p₁ s₁ p₂ s₂) ∘
    ( cocone-map d₁ d₂ c)

  is-equiv-ev-pair-of-free-loops-with-equal-squares :
    {l : Level} (X : UU l) →
    is-equiv (ev-pair-of-free-loops-with-equal-squares X)
  is-equiv-ev-pair-of-free-loops-with-equal-squares X =
    is-equiv-comp
      ( pair-of-free-loops-with-equal-squares-cocone d₁ d₂ p₁ s₁ p₂ s₂)
      ( cocone-map d₁ d₂ c)
      ( up-c X)
      ( is-equiv-pair-of-free-loops-with-equal-squares-cocone
        d₁ d₂ p₁ s₁ p₂ s₂)

  compute-ev-pair-of-free-loops-with-equal-squares :
    {l2 l3 : Level} {X : UU l2} {Y : UU l3} (k : P → X) (h : X → Y) →
    ev-pair-of-free-loops-with-equal-squares Y (h ∘ k) ＝
    map-pair-of-free-loops-with-equal-squares h
      ( ev-pair-of-free-loops-with-equal-squares X k)
  compute-ev-pair-of-free-loops-with-equal-squares k h =
    ( ap
      ( pair-of-free-loops-with-equal-squares-cocone d₁ d₂ p₁ s₁ p₂ s₂)
      ( cocone-map-comp d₁ d₂ c k h)) ∙
    ( naturality-pair-of-free-loops-with-equal-squares-cocone
      d₁ d₂ p₁ s₁ p₂ s₂
      ( cocone-map d₁ d₂ c k)
      ( h))

  map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ :
    P → inversion-mapping-torus-𝕊¹
  map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ =
    map-inv-is-equiv
      ( is-equiv-ev-pair-of-free-loops-with-equal-squares
        ( inversion-mapping-torus-𝕊¹))
      ( map-inv-is-equiv
        ( is-equiv-inverted-free-loop-pair-of-free-loops-with-equal-squares)
        ( inverted-free-loop-inversion-mapping-torus-𝕊¹))

  compute-inverted-free-loop-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ :
    inverted-free-loop-pair-of-free-loops-with-equal-squares
      ( ev-pair-of-free-loops-with-equal-squares
        ( inversion-mapping-torus-𝕊¹)
        ( map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹)) ＝
    inverted-free-loop-inversion-mapping-torus-𝕊¹
  compute-inverted-free-loop-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ =
    ( ap
      ( inverted-free-loop-pair-of-free-loops-with-equal-squares)
      ( is-section-map-inv-is-equiv
        ( is-equiv-ev-pair-of-free-loops-with-equal-squares
          ( inversion-mapping-torus-𝕊¹))
        ( map-inv-is-equiv
          ( is-equiv-inverted-free-loop-pair-of-free-loops-with-equal-squares)
          ( inverted-free-loop-inversion-mapping-torus-𝕊¹)))) ∙
    ( is-section-map-inv-is-equiv
      ( is-equiv-inverted-free-loop-pair-of-free-loops-with-equal-squares)
      ( inverted-free-loop-inversion-mapping-torus-𝕊¹))

  coherence-triangle-precomp-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ :
    {l : Level} (X : UU l) →
    ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ X ~
    ( inverted-free-loop-pair-of-free-loops-with-equal-squares) ∘
    ( ev-pair-of-free-loops-with-equal-squares X) ∘
    ( precomp map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ X)
  coherence-triangle-precomp-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹
    X h =
    ( compute-ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ h) ∙
    ( inv
      ( ( ap
          ( inverted-free-loop-pair-of-free-loops-with-equal-squares)
          ( compute-ev-pair-of-free-loops-with-equal-squares
            ( map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹)
            ( h))) ∙
        ( naturality-inverted-free-loop-pair-of-free-loops-with-equal-squares
          ( h)
          ( ev-pair-of-free-loops-with-equal-squares
            ( inversion-mapping-torus-𝕊¹)
            ( map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹))) ∙
        ( ap
          ( map-inverted-free-loop h)
          ( compute-inverted-free-loop-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹))))

  abstract
    is-equiv-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ :
      is-equiv map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹
    is-equiv-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ =
      is-equiv-is-equiv-precomp
        ( map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹)
        ( λ X →
          is-equiv-top-map-triangle
            ( ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ X)
            ( ( inverted-free-loop-pair-of-free-loops-with-equal-squares) ∘
              ( ev-pair-of-free-loops-with-equal-squares X))
            ( precomp map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹ X)
            ( coherence-triangle-precomp-map-inversion-mapping-torus-pushout-squaring-maps-𝕊¹
              ( X))
            ( is-equiv-comp
              ( inverted-free-loop-pair-of-free-loops-with-equal-squares)
              ( ev-pair-of-free-loops-with-equal-squares X)
              ( is-equiv-ev-pair-of-free-loops-with-equal-squares X)
              ( is-equiv-inverted-free-loop-pair-of-free-loops-with-equal-squares))
            ( is-equiv-ev-inverted-free-loop-inversion-mapping-torus-𝕊¹ X))
```
