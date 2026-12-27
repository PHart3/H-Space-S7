# The Cayley–Dickson construction

```agda
module synthetic-homotopy-theory.cayley-dickson-construction where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.evaluation-functions
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.injective-maps
open import foundation.transport-along-identifications
open import foundation.universe-levels

open import structured-types.noncoherent-h-spaces
open import structured-types.pointed-types

open import synthetic-homotopy-theory.cayley-dickson-imaginaroids
open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.conjugation-and-negation-suspensions
open import synthetic-homotopy-theory.joins-of-types
open import synthetic-homotopy-theory.maps-out-of-torus
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.suspensions-of-types
```

</details>

## Idea

Consider an
[associative Cayley–Dickson imaginaroid](synthetic-homotopy-theory.cayley-dickson-imaginaroids.md)
`A`, and write `S` for the
[suspension](synthetic-homotopy-theory.suspensions-of-types.md) of `A`. The
{{#concept "Cayley–Dickson construction" Agda=noncoherent-h-space-structure-cayley-dickson-construction}}
{{#cite BR16}} is the
[noncoherent H-space](structured-types.noncoherent-h-spaces.md) structure on
the [join](synthetic-homotopy-theory.joins-of-types.md) `S * S` with unit
`inl 1` and multiplication given on point constructors by

```text
  (inl a) (inl c) := inl (a c)
  (inl a) (inr d) := inr (d a)
  (inr b) (inl c) := inr (b c*)
  (inr b) (inr d) := inl (- (d* b)).
```

To define the multiplication on the glue identifications of the join, we have
to show that for all `a b c d : S` the diamond

```text
               inl (a c)
              /         \
             /           \
     inr (d a)           inr (b c*)
             \           /
              \         /
            inl (- (d* b))
```

of glue identifications commutes. A diamond with vertices `inl x`, `inl x'`,
`inr y` and `inr y'` in a join commutes as soon as there is an element of the
join `(x ＝ x') * (y ＝ y')`. Furthermore, for any point `z` of a suspension
there is an element of the join `(z ＝ N) * (z ＝ S)`. We apply this to the
point `z := (d* b)* (a c)`. If `z` is the north pole `1`, then `a c ＝ d* b` and
hence `d a ＝ b c*`. If `z` is the south pole `-1`, then `a c ＝ - (d* b)`. Both
implications use that the multiplication on `S` is associative.

## Lemmas

### Homotopies of cogap maps induced by homotopies of cocones

```agda
module _
  {l1 l2 l3 l4 : Level} {S : UU l1} {A : UU l2} {B : UU l3}
  (f : S → A) (g : S → B) {X : UU l4}
  where

  htpy-cogap-eq-cocone :
    {c c' : cocone f g X} → c ＝ c' → cogap f g c ~ cogap f g c'
  htpy-cogap-eq-cocone e = htpy-eq (ap (cogap f g) e)

  compute-inl-htpy-cogap-eq-cocone :
    {c c' : cocone f g X} (e : c ＝ c') (a : A) →
    htpy-cogap-eq-cocone e (inl-pushout f g a) ∙ compute-inl-cogap f g c' a ＝
    compute-inl-cogap f g c a ∙
    horizontal-htpy-cocone f g c c' (htpy-eq-cocone f g c c' e) a
  compute-inl-htpy-cogap-eq-cocone refl a = inv right-unit

  htpy-cogap-htpy-cocone :
    (c c' : cocone f g X) → htpy-cocone f g c c' → cogap f g c ~ cogap f g c'
  htpy-cogap-htpy-cocone c c' K =
    htpy-cogap-eq-cocone (eq-htpy-cocone f g c c' K)

  compute-inl-htpy-cogap-htpy-cocone :
    (c c' : cocone f g X) (K : htpy-cocone f g c c') (a : A) →
    htpy-cogap-htpy-cocone c c' K (inl-pushout f g a) ∙
    compute-inl-cogap f g c' a ＝
    compute-inl-cogap f g c a ∙ horizontal-htpy-cocone f g c c' K a
  compute-inl-htpy-cogap-htpy-cocone c c' K a =
    ( compute-inl-htpy-cogap-eq-cocone (eq-htpy-cocone f g c c' K) a) ∙
    ( ap
      ( λ K' →
        compute-inl-cogap f g c a ∙ horizontal-htpy-cocone f g c c' K' a)
      ( is-section-map-inv-is-equiv (is-equiv-htpy-eq-cocone f g c c') K))

  htpy-htpy-cocone-map-pushout :
    (h h' : pushout f g → X) →
    htpy-cocone f g
      ( cocone-map f g (cocone-pushout f g) h)
      ( cocone-map f g (cocone-pushout f g) h') →
    h ~ h'
  htpy-htpy-cocone-map-pushout h h' K =
    htpy-eq
      ( is-injective-is-equiv
        ( up-pushout f g X)
        ( eq-htpy-cocone f g
          ( cocone-map f g (cocone-pushout f g) h)
          ( cocone-map f g (cocone-pushout f g) h')
          ( K)))
```

### Diamonds in joins

Consider elements `x x' : X` and `y y' : Y`. The four glue identifications
between them in the join `X * Y` form a diamond. This diamond commutes as soon
as we have an element of the join `(x ＝ x') * (y ＝ y')` {{#cite BR16}}.

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2}
  where

  coherence-diamond-join : (x x' : X) (y y' : Y) → UU (l1 ⊔ l2)
  coherence-diamond-join x x' y y' =
    glue-join (x , y) ∙ inv (glue-join (x' , y)) ＝
    glue-join (x , y') ∙ inv (glue-join (x' , y'))

  coherence-diamond-join-eq-left :
    {x x' : X} (p : x ＝ x') (y y' : Y) → coherence-diamond-join x x' y y'
  coherence-diamond-join-eq-left {x} refl y y' =
    right-inv (glue-join (x , y)) ∙ inv (right-inv (glue-join (x , y')))

  coherence-diamond-join-eq-right :
    (x x' : X) {y y' : Y} (q : y ＝ y') → coherence-diamond-join x x' y y'
  coherence-diamond-join-eq-right x x' refl = refl

  coherence-coherence-diamond-join :
    {x x' : X} (p : x ＝ x') {y y' : Y} (q : y ＝ y') →
    coherence-diamond-join-eq-left p y y' ＝
    coherence-diamond-join-eq-right x x' q
  coherence-coherence-diamond-join {x} refl {y} refl =
    right-inv (right-inv (glue-join (x , y)))

  coherence-diamond-join-join-Id :
    (x x' : X) (y y' : Y) →
    (x ＝ x') * (y ＝ y') → coherence-diamond-join x x' y y'
  coherence-diamond-join-join-Id x x' y y' =
    cogap-join
      ( coherence-diamond-join x x' y y')
      ( ( λ p → coherence-diamond-join-eq-left p y y') ,
        ( λ q → coherence-diamond-join-eq-right x x' q) ,
        ( λ (p , q) → coherence-coherence-diamond-join p q))

  nat-glue-join :
    {x x' : X} (p : x ＝ x') {y y' : Y} (q : y ＝ y') →
    glue-join (x , y) ∙ ap inr-join q ＝ ap inl-join p ∙ glue-join (x' , y')
  nat-glue-join refl refl = right-unit
```

### Every point of a suspension is the north pole or the south pole

For every point `x` of a suspension there is an element of the join
`(x ＝ N) * (x ＝ S)`.

```agda
module _
  {l : Level} {X : UU l}
  where

  tr-inl-join-Id-poles-suspension :
    {x y : suspension X} (p : x ＝ y) (r : x ＝ north-suspension) →
    tr
      ( λ z → (z ＝ north-suspension) * (z ＝ south-suspension {X = X}))
      ( p)
      ( inl-join r) ＝
    inl-join (inv p ∙ r)
  tr-inl-join-Id-poles-suspension refl r = refl

  join-Id-poles-suspension :
    (x : suspension X) → (x ＝ north-suspension) * (x ＝ south-suspension)
  join-Id-poles-suspension =
    dependent-cogap-suspension
      ( λ x → (x ＝ north-suspension) * (x ＝ south-suspension))
      ( inl-join refl ,
        inr-join refl ,
        λ a →
        ( tr-inl-join-Id-poles-suspension (meridian-suspension a) refl) ∙
        ( glue-join (inv (meridian-suspension a) ∙ refl , refl)))
```

### Evaluating commuting squares of identifications of functions

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2}
  where

  htpy-eq-coherence-square-Id :
    {f g h k : X → Y} (P : f ＝ g) (Q : g ＝ k) (R : f ＝ h) (T : h ＝ k) →
    P ∙ Q ＝ R ∙ T → (x : X) →
    htpy-eq P x ∙ htpy-eq Q x ＝ htpy-eq R x ∙ htpy-eq T x
  htpy-eq-coherence-square-Id refl Q refl .Q refl x = refl
```

## Definitions

### Cancellation laws in the suspension of an associative Cayley–Dickson imaginaroid

```agda
module _
  {l : Level} (A : Associative-Cayley-Dickson-Imaginaroid l)
  (let I = imaginaroid-Associative-Cayley-Dickson-Imaginaroid A)
  (let S = type-suspension-Cayley-Dickson-Imaginaroid I)
  (let μ = mul-Cayley-Dickson-Imaginaroid I)
  (let conj = conjugation-Cayley-Dickson-Imaginaroid I)
  (let neg = negation-Cayley-Dickson-Imaginaroid I)
  where

  eq-mul-mul-conjugation-Cayley-Dickson-Imaginaroid :
    (v w : S) → v ＝ μ w (μ (conj w) v)
  eq-mul-mul-conjugation-Cayley-Dickson-Imaginaroid v w =
    ( inv (left-unit-law-mul-Cayley-Dickson-Imaginaroid I v)) ∙
    ( ap
      ( λ t → μ t v)
      ( inv (right-inverse-law-mul-Cayley-Dickson-Imaginaroid I w))) ∙
    ( associative-mul-Associative-Cayley-Dickson-Imaginaroid A w (conj w) v)

  eq-is-north-mul-conjugation-Cayley-Dickson-Imaginaroid :
    (v w : S) → μ (conj w) v ＝ north-suspension → v ＝ w
  eq-is-north-mul-conjugation-Cayley-Dickson-Imaginaroid v w p =
    ( eq-mul-mul-conjugation-Cayley-Dickson-Imaginaroid v w) ∙
    ( ap (μ w) p) ∙
    ( right-unit-law-mul-Cayley-Dickson-Imaginaroid I w)

  eq-neg-is-south-mul-conjugation-Cayley-Dickson-Imaginaroid :
    (v w : S) → μ (conj w) v ＝ south-suspension → v ＝ neg w
  eq-neg-is-south-mul-conjugation-Cayley-Dickson-Imaginaroid v w q =
    ( eq-mul-mul-conjugation-Cayley-Dickson-Imaginaroid v w) ∙
    ( ap (μ w) q) ∙
    ( ap
      ( μ w)
      ( inv
        ( compute-north-negation-suspension
          ( neg-Cayley-Dickson-Imaginaroid I)))) ∙
    ( right-negation-law-mul-Cayley-Dickson-Imaginaroid I w north-suspension) ∙
    ( ap neg (right-unit-law-mul-Cayley-Dickson-Imaginaroid I w))

  eq-mul-conjugation-Cayley-Dickson-Imaginaroid :
    (a b c d : S) → μ a c ＝ μ (conj d) b → μ d a ＝ μ b (conj c)
  eq-mul-conjugation-Cayley-Dickson-Imaginaroid a b c d e =
    ( inv (right-unit-law-mul-Cayley-Dickson-Imaginaroid I (μ d a))) ∙
    ( ap
      ( μ (μ d a))
      ( inv (right-inverse-law-mul-Cayley-Dickson-Imaginaroid I c))) ∙
    ( inv
      ( associative-mul-Associative-Cayley-Dickson-Imaginaroid A
        ( μ d a)
        ( c)
        ( conj c))) ∙
    ( ap
      ( λ t → μ t (conj c))
      ( ( associative-mul-Associative-Cayley-Dickson-Imaginaroid A d a c) ∙
        ( ap (μ d) e) ∙
        ( inv
          ( associative-mul-Associative-Cayley-Dickson-Imaginaroid A
            ( d)
            ( conj d)
            ( b))) ∙
        ( ap
          ( λ t → μ t b)
          ( right-inverse-law-mul-Cayley-Dickson-Imaginaroid I d)) ∙
        ( left-unit-law-mul-Cayley-Dickson-Imaginaroid I b)))

  join-Id-mul-Cayley-Dickson-Imaginaroid :
    (a b c d : S) →
    (μ a c ＝ neg (μ (conj d) b)) * (μ d a ＝ μ b (conj c))
  join-Id-mul-Cayley-Dickson-Imaginaroid a b c d =
    cogap-join
      ( (μ a c ＝ neg (μ (conj d) b)) * (μ d a ＝ μ b (conj c)))
      ( ( λ p →
          inr-join
            ( eq-mul-conjugation-Cayley-Dickson-Imaginaroid a b c d
              ( eq-is-north-mul-conjugation-Cayley-Dickson-Imaginaroid
                ( μ a c)
                ( μ (conj d) b)
                ( p)))) ,
        ( λ q →
          inl-join
            ( eq-neg-is-south-mul-conjugation-Cayley-Dickson-Imaginaroid
              ( μ a c)
              ( μ (conj d) b)
              ( q))) ,
        ( λ (p , q) →
          inv
            ( glue-join
              ( eq-neg-is-south-mul-conjugation-Cayley-Dickson-Imaginaroid
                  ( μ a c)
                  ( μ (conj d) b)
                  ( q) ,
                eq-mul-conjugation-Cayley-Dickson-Imaginaroid a b c d
                  ( eq-is-north-mul-conjugation-Cayley-Dickson-Imaginaroid
                    ( μ a c)
                    ( μ (conj d) b)
                    ( p))))))
      ( join-Id-poles-suspension (μ (conj (μ (conj d) b)) (μ a c)))
```

### The multiplication of the Cayley–Dickson construction

```agda
  type-cayley-dickson-construction : UU l
  type-cayley-dickson-construction = S * S

  unit-cayley-dickson-construction : type-cayley-dickson-construction
  unit-cayley-dickson-construction = inl-join north-suspension

  pointed-type-cayley-dickson-construction : Pointed-Type l
  pointed-type-cayley-dickson-construction =
    ( type-cayley-dickson-construction , unit-cayley-dickson-construction)

  cocone-left-mul-cayley-dickson-construction :
    S → cocone (pr1 {A = S} {B = λ _ → S}) pr2 (S * S)
  cocone-left-mul-cayley-dickson-construction a =
    ( inl-join ∘ μ a ,
      inr-join ∘ (λ d → μ d a) ,
      λ (c , d) → glue-join (μ a c , μ d a))

  cocone-right-mul-cayley-dickson-construction :
    S → cocone (pr1 {A = S} {B = λ _ → S}) pr2 (S * S)
  cocone-right-mul-cayley-dickson-construction b =
    ( inr-join ∘ (λ c → μ b (conj c)) ,
      inl-join ∘ (λ d → neg (μ (conj d) b)) ,
      λ (c , d) → inv (glue-join (neg (μ (conj d) b) , μ b (conj c))))

  htpy-cocone-mul-cayley-dickson-construction :
    (a b : S) →
    htpy-cocone pr1 pr2
      ( cocone-left-mul-cayley-dickson-construction a)
      ( cocone-right-mul-cayley-dickson-construction b)
  htpy-cocone-mul-cayley-dickson-construction a b =
    ( ( λ c → glue-join (μ a c , μ b (conj c))) ,
      ( λ d → inv (glue-join (neg (μ (conj d) b) , μ d a))) ,
      ( λ (c , d) →
        coherence-diamond-join-join-Id
          ( μ a c)
          ( neg (μ (conj d) b))
          ( μ d a)
          ( μ b (conj c))
          ( join-Id-mul-Cayley-Dickson-Imaginaroid a b c d)))

  left-mul-cayley-dickson-construction :
    S → type-cayley-dickson-construction → type-cayley-dickson-construction
  left-mul-cayley-dickson-construction a =
    cogap-join (S * S) (cocone-left-mul-cayley-dickson-construction a)

  right-mul-cayley-dickson-construction :
    S → type-cayley-dickson-construction → type-cayley-dickson-construction
  right-mul-cayley-dickson-construction b =
    cogap-join (S * S) (cocone-right-mul-cayley-dickson-construction b)

  cocone-mul-cayley-dickson-construction :
    cocone (pr1 {A = S} {B = λ _ → S}) pr2 (S * S → S * S)
  cocone-mul-cayley-dickson-construction =
    ( left-mul-cayley-dickson-construction ,
      right-mul-cayley-dickson-construction ,
      λ (a , b) →
      ap
        ( cogap-join (S * S))
        ( eq-htpy-cocone pr1 pr2
          ( cocone-left-mul-cayley-dickson-construction a)
          ( cocone-right-mul-cayley-dickson-construction b)
          ( htpy-cocone-mul-cayley-dickson-construction a b)))

  mul-cayley-dickson-construction :
    type-cayley-dickson-construction → type-cayley-dickson-construction →
    type-cayley-dickson-construction
  mul-cayley-dickson-construction =
    cogap-join (S * S → S * S) cocone-mul-cayley-dickson-construction
```

## Properties

### The left unit law of the Cayley–Dickson construction

```agda
  htpy-cocone-left-mul-unit-cayley-dickson-construction :
    htpy-cocone pr1 pr2
      ( cocone-left-mul-cayley-dickson-construction north-suspension)
      ( cocone-join)
  htpy-cocone-left-mul-unit-cayley-dickson-construction =
    ( ( λ c → ap inl-join (left-unit-law-mul-Cayley-Dickson-Imaginaroid I c)) ,
      ( λ d → ap inr-join (right-unit-law-mul-Cayley-Dickson-Imaginaroid I d)) ,
      ( λ (c , d) →
        nat-glue-join
          ( left-unit-law-mul-Cayley-Dickson-Imaginaroid I c)
          ( right-unit-law-mul-Cayley-Dickson-Imaginaroid I d)))

  left-unit-law-mul-cayley-dickson-construction :
    (y : type-cayley-dickson-construction) →
    mul-cayley-dickson-construction unit-cayley-dickson-construction y ＝ y
  left-unit-law-mul-cayley-dickson-construction y =
    ( htpy-eq
      ( compute-inl-cogap-join
        ( cocone-mul-cayley-dickson-construction)
        ( north-suspension))
      ( y)) ∙
    ( htpy-cogap-htpy-cocone pr1 pr2
      ( cocone-left-mul-cayley-dickson-construction north-suspension)
      ( cocone-join)
      ( htpy-cocone-left-mul-unit-cayley-dickson-construction)
      ( y)) ∙
    ( htpy-eq
      ( ( ap
          ( cogap-join (S * S))
          ( inv (cocone-map-id pr1 pr2 cocone-join))) ∙
        ( is-retraction-cogap pr1 pr2 id))
      ( y))
```

### The right unit law of the Cayley–Dickson construction

```agda
  horizontal-htpy-cocone-right-unit-law-mul-cayley-dickson-construction :
    (a : S) →
    mul-cayley-dickson-construction
      ( inl-join a)
      ( unit-cayley-dickson-construction) ＝
    inl-join a
  horizontal-htpy-cocone-right-unit-law-mul-cayley-dickson-construction a =
    ( ( htpy-eq
        ( compute-inl-cogap-join cocone-mul-cayley-dickson-construction a)
        ( unit-cayley-dickson-construction)) ∙
      ( compute-inl-cogap-join
        ( cocone-left-mul-cayley-dickson-construction a)
        ( north-suspension))) ∙
    ( ap inl-join (right-unit-law-mul-Cayley-Dickson-Imaginaroid I a))

  eq-mul-conjugation-north-Cayley-Dickson-Imaginaroid :
    (b : S) → μ b (conj north-suspension) ＝ b
  eq-mul-conjugation-north-Cayley-Dickson-Imaginaroid b =
    ( ap
      ( μ b)
      ( compute-north-conjugation-suspension
        ( neg-Cayley-Dickson-Imaginaroid I))) ∙
    ( right-unit-law-mul-Cayley-Dickson-Imaginaroid I b)

  vertical-htpy-cocone-right-unit-law-mul-cayley-dickson-construction :
    (b : S) →
    mul-cayley-dickson-construction
      ( inr-join b)
      ( unit-cayley-dickson-construction) ＝
    inr-join b
  vertical-htpy-cocone-right-unit-law-mul-cayley-dickson-construction b =
    ( ( htpy-eq
        ( compute-inr-cogap-join cocone-mul-cayley-dickson-construction b)
        ( unit-cayley-dickson-construction)) ∙
      ( compute-inl-cogap-join
        ( cocone-right-mul-cayley-dickson-construction b)
        ( north-suspension))) ∙
    ( ap inr-join (eq-mul-conjugation-north-Cayley-Dickson-Imaginaroid b))

  coherence-htpy-cocone-right-unit-law-mul-cayley-dickson-construction :
    (a b : S) →
    ap
      ( λ x →
        mul-cayley-dickson-construction x unit-cayley-dickson-construction)
      ( glue-join (a , b)) ∙
    vertical-htpy-cocone-right-unit-law-mul-cayley-dickson-construction b ＝
    horizontal-htpy-cocone-right-unit-law-mul-cayley-dickson-construction a ∙
    ap id (glue-join (a , b))
  coherence-htpy-cocone-right-unit-law-mul-cayley-dickson-construction a b =
    ( vertical-concat-coherence-square-Id
      ( ap
        ( λ x →
          mul-cayley-dickson-construction x unit-cayley-dickson-construction)
        ( glue-join (a , b)))
      ( ( htpy-eq
          ( compute-inl-cogap-join cocone-mul-cayley-dickson-construction a)
          ( unit-cayley-dickson-construction)) ∙
        ( compute-inl-cogap-join
          ( cocone-left-mul-cayley-dickson-construction a)
          ( north-suspension)))
      ( ( htpy-eq
          ( compute-inr-cogap-join cocone-mul-cayley-dickson-construction b)
          ( unit-cayley-dickson-construction)) ∙
        ( compute-inl-cogap-join
          ( cocone-right-mul-cayley-dickson-construction b)
          ( north-suspension)))
      ( glue-join (μ a north-suspension , μ b (conj north-suspension)))
      ( ap inl-join (right-unit-law-mul-Cayley-Dickson-Imaginaroid I a))
      ( ap inr-join (eq-mul-conjugation-north-Cayley-Dickson-Imaginaroid b))
      ( glue-join (a , b))
      ( vertical-concat-coherence-square-Id
        ( ap
          ( λ x →
            mul-cayley-dickson-construction x unit-cayley-dickson-construction)
          ( glue-join (a , b)))
        ( htpy-eq
          ( compute-inl-cogap-join cocone-mul-cayley-dickson-construction a)
          ( unit-cayley-dickson-construction))
        ( htpy-eq
          ( compute-inr-cogap-join cocone-mul-cayley-dickson-construction b)
          ( unit-cayley-dickson-construction))
        ( htpy-cogap-htpy-cocone pr1 pr2
          ( cocone-left-mul-cayley-dickson-construction a)
          ( cocone-right-mul-cayley-dickson-construction b)
          ( htpy-cocone-mul-cayley-dickson-construction a b)
          ( unit-cayley-dickson-construction))
        ( compute-inl-cogap-join
          ( cocone-left-mul-cayley-dickson-construction a)
          ( north-suspension))
        ( compute-inl-cogap-join
          ( cocone-right-mul-cayley-dickson-construction b)
          ( north-suspension))
        ( glue-join (μ a north-suspension , μ b (conj north-suspension)))
        ( ( ap
            ( _∙
              htpy-eq
                ( compute-inr-cogap-join
                  ( cocone-mul-cayley-dickson-construction)
                  ( b))
                ( unit-cayley-dickson-construction))
            ( ap-comp
              ( ev unit-cayley-dickson-construction)
              ( mul-cayley-dickson-construction)
              ( glue-join (a , b)))) ∙
          ( htpy-eq-coherence-square-Id
            ( ap mul-cayley-dickson-construction (glue-join (a , b)))
            ( compute-inr-cogap-join cocone-mul-cayley-dickson-construction b)
            ( compute-inl-cogap-join cocone-mul-cayley-dickson-construction a)
            ( ap
              ( cogap-join (S * S))
              ( eq-htpy-cocone pr1 pr2
                ( cocone-left-mul-cayley-dickson-construction a)
                ( cocone-right-mul-cayley-dickson-construction b)
                ( htpy-cocone-mul-cayley-dickson-construction a b)))
            ( compute-glue-cogap-join
              ( cocone-mul-cayley-dickson-construction)
              ( a , b))
            ( unit-cayley-dickson-construction)))
        ( compute-inl-htpy-cogap-htpy-cocone pr1 pr2
          ( cocone-left-mul-cayley-dickson-construction a)
          ( cocone-right-mul-cayley-dickson-construction b)
          ( htpy-cocone-mul-cayley-dickson-construction a b)
          ( north-suspension)))
      ( nat-glue-join
        ( right-unit-law-mul-Cayley-Dickson-Imaginaroid I a)
        ( eq-mul-conjugation-north-Cayley-Dickson-Imaginaroid b))) ∙
    ( ap
      ( horizontal-htpy-cocone-right-unit-law-mul-cayley-dickson-construction
          ( a) ∙_)
      ( inv (ap-id (glue-join (a , b)))))

  right-unit-law-mul-cayley-dickson-construction :
    (x : type-cayley-dickson-construction) →
    mul-cayley-dickson-construction x unit-cayley-dickson-construction ＝ x
  right-unit-law-mul-cayley-dickson-construction =
    htpy-htpy-cocone-map-pushout pr1 pr2
      ( λ x →
        mul-cayley-dickson-construction x unit-cayley-dickson-construction)
      ( id)
      ( horizontal-htpy-cocone-right-unit-law-mul-cayley-dickson-construction ,
        vertical-htpy-cocone-right-unit-law-mul-cayley-dickson-construction ,
        λ (a , b) →
        coherence-htpy-cocone-right-unit-law-mul-cayley-dickson-construction
          ( a)
          ( b))
```

### The Cayley–Dickson construction is a noncoherent H-space

```agda
  noncoherent-h-space-structure-cayley-dickson-construction :
    noncoherent-h-space-structure pointed-type-cayley-dickson-construction
  noncoherent-h-space-structure-cayley-dickson-construction =
    ( mul-cayley-dickson-construction ,
      left-unit-law-mul-cayley-dickson-construction ,
      right-unit-law-mul-cayley-dickson-construction)
```

## References

{{#bibliography}}
