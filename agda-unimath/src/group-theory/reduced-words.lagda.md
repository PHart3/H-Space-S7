# Reduced words

```agda
module group-theory.reduced-words where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.equality-natural-numbers
open import elementary-number-theory.natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.coproduct-types
open import foundation.decidable-equality
open import foundation.decidable-types
open import foundation.dependent-pair-types
open import foundation.empty-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.negation
open import foundation.propositions
open import foundation.raising-universe-levels
open import foundation.raising-universe-levels-unit-type
open import foundation.sets
open import foundation.transport-along-identifications
open import foundation.universe-levels
```

</details>

## Idea

Consider a type `A`. A **letter** is an element of `A + A`: an element
`inl a`, the generator `a`, or an element `inr a`, its formal inverse. A
{{#concept "reduced word" Agda=reduced-word}} over `A` is a finite list of
letters in which no letter is followed by its inverse. The reduced words are
the elements of the free group on `A`.

We define the reduced words of length `n` by recursion on `n`, together with
the predicate that a word starts with a given letter: a reduced word of length
`n + 1` consists of a letter `x` and a reduced word `w` of length `n` that does
not start with the inverse of `x`.

If `A` has
[decidable equality](foundation.decidable-equality.md), then for every letter
`y` a reduced word either does not start with `y`, or it is obtained by
prepending `y` to a reduced word that does not start with the inverse of `y`.

## Definitions

### Letters

```agda
module _
  {l : Level} (A : UU l)
  where

  letter-reduced-word : UU l
  letter-reduced-word = A + A

  inv-letter-reduced-word : letter-reduced-word → letter-reduced-word
  inv-letter-reduced-word (inl a) = inr a
  inv-letter-reduced-word (inr a) = inl a
```

### Reduced words of a given length

```agda
  structure-reduced-word-of-length :
    ℕ → Σ (UU l) (λ R → letter-reduced-word → R → UU l)
  structure-reduced-word-of-length zero-ℕ =
    ( raise-unit l , λ y w → raise-empty l)
  structure-reduced-word-of-length (succ-ℕ n) =
    ( Σ ( letter-reduced-word)
        ( λ x →
          Σ ( pr1 (structure-reduced-word-of-length n))
            ( λ w →
              ¬ ( pr2
                  ( structure-reduced-word-of-length n)
                  ( inv-letter-reduced-word x)
                  ( w)))) ,
      λ y w → pr1 w ＝ y)

  reduced-word-of-length : ℕ → UU l
  reduced-word-of-length n = pr1 (structure-reduced-word-of-length n)

  starts-with-reduced-word-of-length :
    (n : ℕ) → letter-reduced-word → reduced-word-of-length n → UU l
  starts-with-reduced-word-of-length n =
    pr2 (structure-reduced-word-of-length n)
```

### Reduced words

```agda
  reduced-word : UU l
  reduced-word = Σ ℕ reduced-word-of-length

  empty-reduced-word : reduced-word
  empty-reduced-word = (zero-ℕ , raise-star)
```

### Reduced words that do not start with a given letter

```agda
  reduced-word-not-starting-with : letter-reduced-word → UU l
  reduced-word-not-starting-with y =
    Σ ( ℕ)
      ( λ n →
        Σ ( reduced-word-of-length n)
          ( λ w → ¬ (starts-with-reduced-word-of-length n y w)))
```

### The decomposition of reduced words with respect to a letter

```agda
  map-decomposition-reduced-word :
    (y : letter-reduced-word) →
    reduced-word-not-starting-with y +
    reduced-word-not-starting-with (inv-letter-reduced-word y) →
    reduced-word
  map-decomposition-reduced-word y (inl (n , w , ν)) = (n , w)
  map-decomposition-reduced-word y (inr (n , w , ν)) = (succ-ℕ n , y , w , ν)
```

## Properties

### If `A` has decidable equality, then the type of reduced words is a set

```agda
module _
  {l : Level} {A : UU l} (d : has-decidable-equality A)
  where

  has-decidable-equality-letter-reduced-word :
    has-decidable-equality (letter-reduced-word A)
  has-decidable-equality-letter-reduced-word =
    has-decidable-equality-coproduct d d

  is-set-letter-reduced-word : is-set (letter-reduced-word A)
  is-set-letter-reduced-word =
    is-set-has-decidable-equality has-decidable-equality-letter-reduced-word

  is-set-reduced-word-of-length :
    (n : ℕ) → is-set (reduced-word-of-length A n)
  is-set-reduced-word-of-length zero-ℕ = is-set-raise-unit
  is-set-reduced-word-of-length (succ-ℕ n) =
    is-set-Σ
      ( is-set-letter-reduced-word)
      ( λ x →
        is-set-Σ
          ( is-set-reduced-word-of-length n)
          ( λ w → is-set-is-prop is-prop-neg))

  is-set-reduced-word : is-set (reduced-word A)
  is-set-reduced-word = is-set-Σ is-set-ℕ is-set-reduced-word-of-length
```

### If `A` has decidable equality, then the decomposition of reduced words with respect to a letter is an equivalence

```agda
module _
  {l : Level} {A : UU l} (d : has-decidable-equality A)
  (y : letter-reduced-word A)
  where

  map-inv-decomposition-is-decidable-reduced-word :
    (n : ℕ) (x : letter-reduced-word A) (w : reduced-word-of-length A n)
    (ν :
      ¬ ( starts-with-reduced-word-of-length A n
          ( inv-letter-reduced-word A x)
          ( w))) →
    is-decidable (x ＝ y) →
    reduced-word-not-starting-with A y +
    reduced-word-not-starting-with A (inv-letter-reduced-word A y)
  map-inv-decomposition-is-decidable-reduced-word n x w ν (inl p) =
    inr
      ( n ,
        w ,
        tr
          ( λ t →
            ¬ ( starts-with-reduced-word-of-length A n
                ( inv-letter-reduced-word A t)
                ( w)))
          ( p)
          ( ν))
  map-inv-decomposition-is-decidable-reduced-word n x w ν (inr np) =
    inl (succ-ℕ n , (x , w , ν) , np)

  map-inv-decomposition-reduced-word :
    reduced-word A →
    reduced-word-not-starting-with A y +
    reduced-word-not-starting-with A (inv-letter-reduced-word A y)
  map-inv-decomposition-reduced-word (zero-ℕ , w) =
    inl (zero-ℕ , w , map-inv-raise)
  map-inv-decomposition-reduced-word (succ-ℕ n , x , w , ν) =
    map-inv-decomposition-is-decidable-reduced-word n x w ν
      ( has-decidable-equality-letter-reduced-word d x y)

  is-section-map-inv-decomposition-is-decidable-reduced-word :
    (n : ℕ) (x : letter-reduced-word A) (w : reduced-word-of-length A n)
    (ν :
      ¬ ( starts-with-reduced-word-of-length A n
          ( inv-letter-reduced-word A x)
          ( w)))
    (δ : is-decidable (x ＝ y)) →
    map-decomposition-reduced-word A y
      ( map-inv-decomposition-is-decidable-reduced-word n x w ν δ) ＝
    ( succ-ℕ n , x , w , ν)
  is-section-map-inv-decomposition-is-decidable-reduced-word
    n x w ν (inl refl) =
    refl
  is-section-map-inv-decomposition-is-decidable-reduced-word
    n x w ν (inr np) =
    refl

  is-section-map-inv-decomposition-reduced-word :
    map-decomposition-reduced-word A y ∘ map-inv-decomposition-reduced-word ~
    id
  is-section-map-inv-decomposition-reduced-word (zero-ℕ , w) = refl
  is-section-map-inv-decomposition-reduced-word (succ-ℕ n , x , w , ν) =
    is-section-map-inv-decomposition-is-decidable-reduced-word n x w ν
      ( has-decidable-equality-letter-reduced-word d x y)

  is-retraction-map-inv-decomposition-is-decidable-inl-reduced-word :
    (n : ℕ) (x : letter-reduced-word A) (w : reduced-word-of-length A n)
    (ν :
      ¬ ( starts-with-reduced-word-of-length A n
          ( inv-letter-reduced-word A x)
          ( w)))
    (np : ¬ (x ＝ y)) (δ : is-decidable (x ＝ y)) →
    map-inv-decomposition-is-decidable-reduced-word n x w ν δ ＝
    inl (succ-ℕ n , (x , w , ν) , np)
  is-retraction-map-inv-decomposition-is-decidable-inl-reduced-word
    n x w ν np (inl p) =
    ex-falso (np p)
  is-retraction-map-inv-decomposition-is-decidable-inl-reduced-word
    n x w ν np (inr np') =
    ap (λ t → inl (succ-ℕ n , (x , w , ν) , t)) (eq-is-prop is-prop-neg)

  is-retraction-map-inv-decomposition-is-decidable-inr-reduced-word :
    (n : ℕ) (w : reduced-word-of-length A n)
    (ν :
      ¬ ( starts-with-reduced-word-of-length A n
          ( inv-letter-reduced-word A y)
          ( w)))
    (δ : is-decidable (y ＝ y)) →
    map-inv-decomposition-is-decidable-reduced-word n y w ν δ ＝
    inr (n , w , ν)
  is-retraction-map-inv-decomposition-is-decidable-inr-reduced-word
    n w ν (inl p) =
    ap (λ t → inr (n , w , t)) (eq-is-prop is-prop-neg)
  is-retraction-map-inv-decomposition-is-decidable-inr-reduced-word
    n w ν (inr np) =
    ex-falso (np refl)

  is-retraction-map-inv-decomposition-reduced-word :
    map-inv-decomposition-reduced-word ∘ map-decomposition-reduced-word A y ~
    id
  is-retraction-map-inv-decomposition-reduced-word (inl (zero-ℕ , w , ν)) =
    ap (λ t → inl (zero-ℕ , w , t)) (eq-is-prop is-prop-neg)
  is-retraction-map-inv-decomposition-reduced-word
    ( inl (succ-ℕ n , (x , w , ν) , np)) =
    is-retraction-map-inv-decomposition-is-decidable-inl-reduced-word
      n x w ν np
      ( has-decidable-equality-letter-reduced-word d x y)
  is-retraction-map-inv-decomposition-reduced-word (inr (n , w , ν)) =
    is-retraction-map-inv-decomposition-is-decidable-inr-reduced-word n w ν
      ( has-decidable-equality-letter-reduced-word d y y)

  is-equiv-map-decomposition-reduced-word :
    is-equiv (map-decomposition-reduced-word A y)
  is-equiv-map-decomposition-reduced-word =
    is-equiv-is-invertible
      ( map-inv-decomposition-reduced-word)
      ( is-section-map-inv-decomposition-reduced-word)
      ( is-retraction-map-inv-decomposition-reduced-word)

  equiv-decomposition-reduced-word :
    reduced-word-not-starting-with A y +
    reduced-word-not-starting-with A (inv-letter-reduced-word A y) ≃
    reduced-word A
  equiv-decomposition-reduced-word =
    ( map-decomposition-reduced-word A y ,
      is-equiv-map-decomposition-reduced-word)
```
