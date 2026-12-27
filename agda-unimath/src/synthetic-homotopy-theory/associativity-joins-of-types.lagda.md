# Associativity of joins of types

```agda
module synthetic-homotopy-theory.associativity-joins-of-types where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-dependent-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.commuting-triangles-of-identifications
open import foundation.dependent-identifications
open import foundation.dependent-pair-types
open import foundation.equality-dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-extensionality-axiom
open import foundation.function-types
open import foundation.functoriality-dependent-function-types
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.type-arithmetic-dependent-function-types
open import foundation.universal-property-dependent-pair-types
open import foundation.universe-levels

open import synthetic-homotopy-theory.cocones-under-spans
open import synthetic-homotopy-theory.dependent-cocones-under-spans
open import synthetic-homotopy-theory.joins-of-types
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.ternary-join-cocones
```

</details>

## Idea

The [join](synthetic-homotopy-theory.joins-of-types.md) of types is associative:
for any three types `A`, `B` and `C` there is an
[equivalence](foundation-core.equivalences.md)

```text
  (A * B) * C ≃ A * (B * C).
```

We prove this by showing that both types carry a
[universal ternary join cocone](synthetic-homotopy-theory.ternary-join-cocones.md).
Indeed, a map `(A * B) * C → X` is a triple consisting of maps `u : A * B → X`
and `k : C → X` and a family of identifications `H y c : u y ＝ k c`. By the
dependent universal property of the join `A * B`, the family `H` consists of
families `r a c : u (inl a) ＝ k c` and `q b c : u (inr b) ＝ k c`, and
identifications `r a c ＝ ap u (glue a b) ∙ q b c`. Together with the cocone
determined by `u`, this is a ternary join cocone. The argument for `A * (B * C)`
is similar.

## Lemmas

### Dependent identifications in families of pointwise identifications

Given maps `u : Y → X` and `k : C → X`, a dependent identification over
`p : y ＝ y'` from `ρ` to `κ` in the family `y ↦ (c : C) → u y ＝ k c` is a
family of commuting triangles of identifications

```text
         ap u p
    u y -------> u y'
       \        /
    ρ c \      / κ c
         ∨    ∨
          k c.
```

```agda
module _
  {l1 l2 l3 : Level} {Y : UU l1} {C : UU l2} {X : UU l3}
  (u : Y → X) (k : C → X)
  where

  map-compute-dependent-identification-htpy-left-map :
    {y y' : Y} (p : y ＝ y')
    (ρ : (c : C) → u y ＝ k c) (κ : (c : C) → u y' ＝ k c) →
    dependent-identification (λ y → (c : C) → u y ＝ k c) p ρ κ →
    (c : C) → coherence-triangle-identifications (ρ c) (κ c) (ap u p)
  map-compute-dependent-identification-htpy-left-map refl ρ κ = htpy-eq

  is-equiv-map-compute-dependent-identification-htpy-left-map :
    {y y' : Y} (p : y ＝ y')
    (ρ : (c : C) → u y ＝ k c) (κ : (c : C) → u y' ＝ k c) →
    is-equiv (map-compute-dependent-identification-htpy-left-map p ρ κ)
  is-equiv-map-compute-dependent-identification-htpy-left-map refl ρ κ =
    funext ρ κ
```

Postcomposition with a map `h : X → X'` preserves these triangles.

```agda
module _
  {l1 l2 l3 l4 : Level} {Y : UU l1} {C : UU l2} {X : UU l3} {X' : UU l4}
  (u : Y → X) (k : C → X) (h : X → X')
  (G : (y : Y) (c : C) → u y ＝ k c)
  where

  naturality-map-compute-dependent-identification-htpy-left-map :
    {y y' : Y} (p : y ＝ y') (c : C) →
    map-compute-dependent-identification-htpy-left-map (h ∘ u) (h ∘ k) p
      ( λ c → ap h (G y c))
      ( λ c → ap h (G y' c))
      ( apd (λ y c → ap h (G y c)) p)
      ( c) ∙
    ap-binary (_∙_) (ap-comp h u p) (refl {x = ap h (G y' c)}) ＝
    map-coherence-triangle-identifications h
      ( G y c)
      ( G y' c)
      ( ap u p)
      ( map-compute-dependent-identification-htpy-left-map u k p
        ( G y)
        ( G y')
        ( apd G p)
        ( c))
  naturality-map-compute-dependent-identification-htpy-left-map refl c = refl
```

Similarly, given maps `f : A → X` and `v : Z → X`, a dependent identification
over `p : z ＝ z'` from `ρ` to `κ` in the family `z ↦ (a : A) → f a ＝ v z` is a
family of commuting triangles of identifications

```text
          ρ a
    f a ------> v z
       \       /
    κ a \     / ap v p
         ∨   ∨
         v z'.
```

```agda
module _
  {l1 l2 l3 : Level} {A : UU l1} {Z : UU l2} {X : UU l3}
  (f : A → X) (v : Z → X)
  where

  map-compute-dependent-identification-htpy-right-map :
    {z z' : Z} (p : z ＝ z')
    (ρ : (a : A) → f a ＝ v z) (κ : (a : A) → f a ＝ v z') →
    dependent-identification (λ z → (a : A) → f a ＝ v z) p ρ κ →
    (a : A) → coherence-triangle-identifications (κ a) (ap v p) (ρ a)
  map-compute-dependent-identification-htpy-right-map refl ρ κ α a =
    inv (htpy-eq α a) ∙ inv right-unit

  is-equiv-map-compute-dependent-identification-htpy-right-map :
    {z z' : Z} (p : z ＝ z')
    (ρ : (a : A) → f a ＝ v z) (κ : (a : A) → f a ＝ v z') →
    is-equiv (map-compute-dependent-identification-htpy-right-map p ρ κ)
  is-equiv-map-compute-dependent-identification-htpy-right-map refl ρ κ =
    is-equiv-comp
      ( map-Π (λ a s → inv s ∙ inv right-unit))
      ( htpy-eq)
      ( funext ρ κ)
      ( is-equiv-map-Π-is-fiberwise-equiv
        ( λ a →
          is-equiv-comp
            ( concat' (κ a) (inv right-unit))
            ( inv)
            ( is-equiv-inv (ρ a) (κ a))
            ( is-equiv-concat' (κ a) (inv right-unit))))

module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {Z : UU l2} {X : UU l3} {X' : UU l4}
  (f : A → X) (v : Z → X) (h : X → X')
  (G : (z : Z) (a : A) → f a ＝ v z)
  where

  naturality-map-compute-dependent-identification-htpy-right-map :
    {z z' : Z} (p : z ＝ z') (a : A) →
    map-compute-dependent-identification-htpy-right-map (h ∘ f) (h ∘ v) p
      ( λ a → ap h (G z a))
      ( λ a → ap h (G z' a))
      ( apd (λ z a → ap h (G z a)) p)
      ( a) ∙
    ap-binary (_∙_) (refl {x = ap h (G z a)}) (ap-comp h v p) ＝
    map-coherence-triangle-identifications h
      ( G z' a)
      ( ap v p)
      ( G z a)
      ( map-compute-dependent-identification-htpy-right-map f v p
        ( G z)
        ( G z')
        ( apd G p)
        ( a))
  naturality-map-compute-dependent-identification-htpy-right-map
    {z} refl a =
    right-unit ∙
    compute-refl-right-map-coherence-triangle-identifications h (G z a)
```

## Properties

### The ternary join cocone on `(A * B) * C`

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4}
  where

  ternary-join-cocone-cocone-left-join :
    cocone {A = A * B} {B = C} pr1 pr2 X → ternary-join-cocone A B C X
  ternary-join-cocone-cocone-left-join (u , k , H) =
    ( u ∘ inl-join ,
      u ∘ inr-join ,
      k ,
      ( λ a b → ap u (glue-join (a , b))) ,
      ( λ b c → H (inr-join b , c)) ,
      ( λ a c → H (inl-join a , c)) ,
      ( λ a b →
        map-compute-dependent-identification-htpy-left-map u k
          ( glue-join (a , b))
          ( λ c → H (inl-join a , c))
          ( λ c → H (inr-join b , c))
          ( apd (ev-pair H) (glue-join (a , b)))))
```

To show that this map is an equivalence, we factor it through the type of
cocones under the span `A ← A × B → B` equipped with a map `k : C → X` and the
data of a dependent cocone over it in the family `y ↦ (c : C) → u y ＝ k c`.

```agda
  type-intermediate-cocone-left-join : UU (l1 ⊔ l2 ⊔ l3 ⊔ l4)
  type-intermediate-cocone-left-join =
    Σ ( cocone {A = A} {B = B} pr1 pr2 X)
      ( λ (f , g , p) →
        Σ ( C → X)
          ( λ k →
            Σ ( (a : A) (c : C) → f a ＝ k c)
              ( λ r →
                Σ ( (b : B) (c : C) → g b ＝ k c)
                  ( λ q →
                    (s : A × B) (c : C) →
                    coherence-triangle-identifications
                      ( r (pr1 s) c)
                      ( q (pr2 s) c)
                      ( p s)))))

  map-intermediate-cocone-left-join :
    cocone {A = A * B} {B = C} pr1 pr2 X → type-intermediate-cocone-left-join
  map-intermediate-cocone-left-join =
    map-Σ _
      ( cocone-map pr1 pr2 cocone-join)
      ( λ u →
        tot
          ( λ k →
            ( tot
              ( λ r →
                tot
                  ( λ q →
                    map-Π
                      ( λ s →
                        map-compute-dependent-identification-htpy-left-map u k
                          ( glue-join s)
                          ( r (pr1 s))
                          ( q (pr2 s)))))) ∘
            ( dependent-cocone-map pr1 pr2 cocone-join
              ( λ y → (c : C) → u y ＝ k c)) ∘
            ( ev-pair)))

  abstract
    is-equiv-map-intermediate-cocone-left-join :
      is-equiv map-intermediate-cocone-left-join
    is-equiv-map-intermediate-cocone-left-join =
      is-equiv-map-Σ _
        ( up-join X)
        ( λ u →
          is-equiv-tot-is-fiberwise-equiv
            ( λ k →
              is-equiv-comp _ _
                ( is-equiv-ev-pair)
                ( is-equiv-comp _ _
                  ( dup-pushout pr1 pr2 (λ y → (c : C) → u y ＝ k c))
                  ( is-equiv-tot-is-fiberwise-equiv
                    ( λ r →
                      is-equiv-tot-is-fiberwise-equiv
                        ( λ q →
                          is-equiv-map-Π-is-fiberwise-equiv
                            ( λ s →
                              is-equiv-map-compute-dependent-identification-htpy-left-map
                                ( u)
                                ( k)
                                ( glue-join s)
                                ( r (pr1 s))
                                ( q (pr2 s)))))))))

  ternary-join-cocone-intermediate-cocone-left-join :
    type-intermediate-cocone-left-join → ternary-join-cocone A B C X
  ternary-join-cocone-intermediate-cocone-left-join
    ((f , g , p) , k , r , q , t) =
    ( f , g , k , (λ a b → p (a , b)) , q , r , (λ a b → t (a , b)))

  is-equiv-ternary-join-cocone-intermediate-cocone-left-join :
    is-equiv ternary-join-cocone-intermediate-cocone-left-join
  is-equiv-ternary-join-cocone-intermediate-cocone-left-join =
    is-equiv-is-invertible
      ( λ (f , g , k , p , q , r , t) →
        ( (f , g , (λ s → p (pr1 s) (pr2 s))) ,
          k ,
          r ,
          q ,
          ( λ s → t (pr1 s) (pr2 s))))
      ( refl-htpy)
      ( refl-htpy)

  abstract
    is-equiv-ternary-join-cocone-cocone-left-join :
      is-equiv ternary-join-cocone-cocone-left-join
    is-equiv-ternary-join-cocone-cocone-left-join =
      is-equiv-comp
        ( ternary-join-cocone-intermediate-cocone-left-join)
        ( map-intermediate-cocone-left-join)
        ( is-equiv-map-intermediate-cocone-left-join)
        ( is-equiv-ternary-join-cocone-intermediate-cocone-left-join)

module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {C : UU l3}
  where

  ternary-join-cocone-left-join : ternary-join-cocone A B C ((A * B) * C)
  ternary-join-cocone-left-join =
    ternary-join-cocone-cocone-left-join cocone-join

  htpy-ternary-join-cocone-map-left-join :
    {l4 : Level} {X : UU l4} →
    ternary-join-cocone-map ternary-join-cocone-left-join ~
    ternary-join-cocone-cocone-left-join {X = X} ∘
    cocone-map pr1 pr2 cocone-join
  htpy-ternary-join-cocone-map-left-join h =
    inv
      ( eq-pair-eq-fiber
        ( eq-pair-eq-fiber
          ( eq-pair-eq-fiber
            ( eq-htpy-structure-ternary-join-cocone
              ( structure-ternary-join-cocone-ternary-join-cocone
                ( ternary-join-cocone-cocone-left-join
                  ( cocone-map pr1 pr2 cocone-join h)))
              ( structure-ternary-join-cocone-ternary-join-cocone
                ( ternary-join-cocone-map ternary-join-cocone-left-join h))
              ( ( λ a b → ap-comp h inl-join (glue-join (a , b))) ,
                ( λ b c → refl) ,
                ( λ a c → refl) ,
                ( λ a b →
                  naturality-map-compute-dependent-identification-htpy-left-map
                    ( inl-join)
                    ( inr-join)
                    ( h)
                    ( ev-pair glue-join)
                    ( glue-join (a , b))))))))

  abstract
    up-ternary-join-cocone-left-join :
      universal-property-ternary-join ternary-join-cocone-left-join
    up-ternary-join-cocone-left-join X =
      is-equiv-htpy
        ( ternary-join-cocone-cocone-left-join ∘ cocone-map pr1 pr2 cocone-join)
        ( htpy-ternary-join-cocone-map-left-join)
        ( is-equiv-comp
          ( ternary-join-cocone-cocone-left-join)
          ( cocone-map pr1 pr2 cocone-join)
          ( up-join X)
          ( is-equiv-ternary-join-cocone-cocone-left-join))
```

### The ternary join cocone on `A * (B * C)`

```agda
module _
  {l1 l2 l3 l4 : Level} {A : UU l1} {B : UU l2} {C : UU l3} {X : UU l4}
  where

  ternary-join-cocone-cocone-right-join :
    cocone {A = A} {B = B * C} pr1 pr2 X → ternary-join-cocone A B C X
  ternary-join-cocone-cocone-right-join (f , v , H) =
    ( f ,
      v ∘ inl-join ,
      v ∘ inr-join ,
      ( λ a b → H (a , inl-join b)) ,
      ( λ b c → ap v (glue-join (b , c))) ,
      ( λ a c → H (a , inr-join c)) ,
      ( λ a b c →
        map-compute-dependent-identification-htpy-right-map f v
          ( glue-join (b , c))
          ( λ a → H (a , inl-join b))
          ( λ a → H (a , inr-join c))
          ( apd (swap-Π (ev-pair H)) (glue-join (b , c)))
          ( a)))

  type-intermediate-cocone-right-join : UU (l1 ⊔ l2 ⊔ l3 ⊔ l4)
  type-intermediate-cocone-right-join =
    Σ ( A → X)
      ( λ f →
        Σ ( cocone {A = B} {B = C} pr1 pr2 X)
          ( λ (g , k , q) →
            Σ ( (b : B) (a : A) → f a ＝ g b)
              ( λ p →
                Σ ( (c : C) (a : A) → f a ＝ k c)
                  ( λ r →
                    (s : B × C) (a : A) →
                    coherence-triangle-identifications
                      ( r (pr2 s) a)
                      ( q s)
                      ( p (pr1 s) a)))))

  map-intermediate-cocone-right-join :
    cocone {A = A} {B = B * C} pr1 pr2 X → type-intermediate-cocone-right-join
  map-intermediate-cocone-right-join =
    tot
      ( λ f →
        map-Σ _
          ( cocone-map pr1 pr2 cocone-join)
          ( λ v →
            ( tot
              ( λ p →
                tot
                  ( λ r →
                    map-Π
                      ( λ s →
                        map-compute-dependent-identification-htpy-right-map f v
                          ( glue-join s)
                          ( p (pr1 s))
                          ( r (pr2 s)))))) ∘
            ( dependent-cocone-map pr1 pr2 cocone-join
              ( λ z → (a : A) → f a ＝ v z)) ∘
            ( swap-Π) ∘
            ( ev-pair)))

  abstract
    is-equiv-map-intermediate-cocone-right-join :
      is-equiv map-intermediate-cocone-right-join
    is-equiv-map-intermediate-cocone-right-join =
      is-equiv-tot-is-fiberwise-equiv
        ( λ f →
          is-equiv-map-Σ _
            ( up-join X)
            ( λ v →
              is-equiv-comp _ _
                ( is-equiv-ev-pair)
                ( is-equiv-comp _ _
                  ( is-equiv-swap-Π)
                  ( is-equiv-comp _ _
                    ( dup-pushout pr1 pr2 (λ z → (a : A) → f a ＝ v z))
                    ( is-equiv-tot-is-fiberwise-equiv
                      ( λ p →
                        is-equiv-tot-is-fiberwise-equiv
                          ( λ r →
                            is-equiv-map-Π-is-fiberwise-equiv
                              ( λ s →
                                is-equiv-map-compute-dependent-identification-htpy-right-map
                                  ( f)
                                  ( v)
                                  ( glue-join s)
                                  ( p (pr1 s))
                                  ( r (pr2 s))))))))))

  ternary-join-cocone-intermediate-cocone-right-join :
    type-intermediate-cocone-right-join → ternary-join-cocone A B C X
  ternary-join-cocone-intermediate-cocone-right-join
    (f , (g , k , q) , p , r , t) =
    ( f ,
      g ,
      k ,
      swap-Π p ,
      ( λ b c → q (b , c)) ,
      swap-Π r ,
      ( λ a b c → t (b , c) a))

  is-equiv-ternary-join-cocone-intermediate-cocone-right-join :
    is-equiv ternary-join-cocone-intermediate-cocone-right-join
  is-equiv-ternary-join-cocone-intermediate-cocone-right-join =
    is-equiv-is-invertible
      ( λ (f , g , k , p , q , r , t) →
        ( f ,
          (g , k , (λ s → q (pr1 s) (pr2 s))) ,
          swap-Π p ,
          swap-Π r ,
          ( λ s a → t a (pr1 s) (pr2 s))))
      ( refl-htpy)
      ( refl-htpy)

  abstract
    is-equiv-ternary-join-cocone-cocone-right-join :
      is-equiv ternary-join-cocone-cocone-right-join
    is-equiv-ternary-join-cocone-cocone-right-join =
      is-equiv-comp
        ( ternary-join-cocone-intermediate-cocone-right-join)
        ( map-intermediate-cocone-right-join)
        ( is-equiv-map-intermediate-cocone-right-join)
        ( is-equiv-ternary-join-cocone-intermediate-cocone-right-join)

module _
  {l1 l2 l3 : Level} {A : UU l1} {B : UU l2} {C : UU l3}
  where

  ternary-join-cocone-right-join : ternary-join-cocone A B C (A * (B * C))
  ternary-join-cocone-right-join =
    ternary-join-cocone-cocone-right-join cocone-join

  htpy-ternary-join-cocone-map-right-join :
    {l4 : Level} {X : UU l4} →
    ternary-join-cocone-map ternary-join-cocone-right-join ~
    ternary-join-cocone-cocone-right-join {X = X} ∘
    cocone-map pr1 pr2 cocone-join
  htpy-ternary-join-cocone-map-right-join h =
    inv
      ( eq-pair-eq-fiber
        ( eq-pair-eq-fiber
          ( eq-pair-eq-fiber
            ( eq-htpy-structure-ternary-join-cocone
              ( structure-ternary-join-cocone-ternary-join-cocone
                ( ternary-join-cocone-cocone-right-join
                  ( cocone-map pr1 pr2 cocone-join h)))
              ( structure-ternary-join-cocone-ternary-join-cocone
                ( ternary-join-cocone-map ternary-join-cocone-right-join h))
              ( ( λ a b → refl) ,
                ( λ b c → ap-comp h inr-join (glue-join (b , c))) ,
                ( λ a c → refl) ,
                ( λ a b c →
                  naturality-map-compute-dependent-identification-htpy-right-map
                    ( inl-join)
                    ( inr-join)
                    ( h)
                    ( swap-Π (ev-pair glue-join))
                    ( glue-join (b , c))
                    ( a)))))))

  abstract
    up-ternary-join-cocone-right-join :
      universal-property-ternary-join ternary-join-cocone-right-join
    up-ternary-join-cocone-right-join X =
      is-equiv-htpy
        ( ternary-join-cocone-cocone-right-join ∘
          cocone-map pr1 pr2 cocone-join)
        ( htpy-ternary-join-cocone-map-right-join)
        ( is-equiv-comp
          ( ternary-join-cocone-cocone-right-join)
          ( cocone-map pr1 pr2 cocone-join)
          ( up-join X)
          ( is-equiv-ternary-join-cocone-cocone-right-join))
```

### Joins of types are associative

```agda
module _
  {l1 l2 l3 : Level} (A : UU l1) (B : UU l2) (C : UU l3)
  where

  map-associative-join : (A * B) * C → A * (B * C)
  map-associative-join =
    map-universal-property-ternary-join
      ( ternary-join-cocone-left-join)
      ( ternary-join-cocone-right-join)
      ( up-ternary-join-cocone-left-join)

  compute-ternary-join-cocone-map-associative-join :
    ternary-join-cocone-map ternary-join-cocone-left-join map-associative-join ＝
    ternary-join-cocone-right-join
  compute-ternary-join-cocone-map-associative-join =
    compute-map-universal-property-ternary-join
      ( ternary-join-cocone-left-join)
      ( ternary-join-cocone-right-join)
      ( up-ternary-join-cocone-left-join)

  is-equiv-map-associative-join : is-equiv map-associative-join
  is-equiv-map-associative-join =
    is-equiv-map-universal-property-ternary-join
      ( ternary-join-cocone-left-join)
      ( ternary-join-cocone-right-join)
      ( up-ternary-join-cocone-left-join)
      ( up-ternary-join-cocone-right-join)

  associative-join : (A * B) * C ≃ A * (B * C)
  associative-join = (map-associative-join , is-equiv-map-associative-join)

  compute-inl-inl-map-associative-join :
    map-associative-join ∘ inl-join ∘ inl-join ~ inl-join
  compute-inl-inl-map-associative-join =
    htpy-eq
      ( ap
        ( left-map-ternary-join-cocone)
        ( compute-ternary-join-cocone-map-associative-join))
```

## References

The proof via ternary join cocones follows the formalization of associativity of
joins in the Coq-HoTT library.

## External links

- [`Homotopy.Join.JoinAssoc`](https://github.com/HoTT/Coq-HoTT/blob/master/theories/Homotopy/Join/JoinAssoc.v)
  in the Coq-HoTT library
