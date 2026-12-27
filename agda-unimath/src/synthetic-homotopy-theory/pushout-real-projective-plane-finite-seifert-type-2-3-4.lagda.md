# The pushout of the real projective plane and the finite Seifert type `M(2 , 3 , 4)`

```agda
module synthetic-homotopy-theory.pushout-real-projective-plane-finite-seifert-type-2-3-4 where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.integers

open import foundation.1-types
open import foundation.action-on-identifications-functions
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.identity-types
open import foundation.null-homotopic-maps
open import foundation.truncation-levels
open import foundation.universe-levels

open import synthetic-homotopy-theory.2-truncation-finite-seifert-type-2-2-4
open import synthetic-homotopy-theory.circle-bundle-real-projective-plane
open import synthetic-homotopy-theory.finite-seifert-types
open import synthetic-homotopy-theory.null-homotopic-maps-finite-seifert-types-2-3
open import synthetic-homotopy-theory.null-homotopic-maps-out-of-pushouts
open import synthetic-homotopy-theory.pushouts
open import synthetic-homotopy-theory.real-projective-plane
open import synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4
```

</details>

## Idea

The
[finite Seifert type](synthetic-homotopy-theory.finite-seifert-types.md)
`M(2 , 2 , 4)` is the total space of a
[circle bundle](synthetic-homotopy-theory.circle-bundle-real-projective-plane.md)
`q : M(2 , 2 , 4) → ℝP²` over the
[real projective plane](synthetic-homotopy-theory.real-projective-plane.md) and
of a
[three-sheeted cover](synthetic-homotopy-theory.total-space-three-sheeted-cover-finite-seifert-type-2-3-4.md)
`p : M(2 , 2 , 4) → M(2 , 3 , 4)`. We consider the
[pushout](synthetic-homotopy-theory.pushouts.md)

```text
                  p
    M(2 , 2 , 4) -----> M(2 , 3 , 4)
         |                   |
       q |                   |
         ∨                 ⌜ ∨
        ℝP² ---------------> E
```

and show that every map `φ : E → D` into a
[1-type](foundation-core.1-types.md) is null-homotopic.

The fibers of `q` are circles, so `q` is a
0-[connected map](foundation.connected-maps.md), and therefore `φ` is
[null-homotopic](synthetic-homotopy-theory.null-homotopic-maps-out-of-pushouts.md)
as soon as its restriction to `M(2 , 3 , 4)` is. The map `p` restricts to the
identity on the third filling circles, and `q` is constant on the third filling
circle of `M(2 , 2 , 4)`. Hence the restriction of `φ` to the third filling
circle of `M(2 , 3 , 4)` is null-homotopic, which
[implies](synthetic-homotopy-theory.null-homotopic-maps-finite-seifert-types-2-3.md)
that the restriction of `φ` to `M(2 , 3 , 4)` is null-homotopic.

## Definitions

```agda
pushout-real-projective-plane-finite-Seifert-type-2-3-4 : UU lzero
pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
  pushout
    ( map-circle-bundle-real-projective-plane)
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)

inl-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
  real-projective-plane →
  pushout-real-projective-plane-finite-Seifert-type-2-3-4
inl-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
  inl-pushout
    ( map-circle-bundle-real-projective-plane)
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)

inr-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
  finite-Seifert-type-2-3-4 →
  pushout-real-projective-plane-finite-Seifert-type-2-3-4
inr-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
  inr-pushout
    ( map-circle-bundle-real-projective-plane)
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)

glue-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
  (x : finite-Seifert-type-2-2-4) →
  inl-pushout-real-projective-plane-finite-Seifert-type-2-3-4
    ( map-circle-bundle-real-projective-plane x) ＝
  inr-pushout-real-projective-plane-finite-Seifert-type-2-3-4
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4 x)
glue-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
  glue-pushout
    ( map-circle-bundle-real-projective-plane)
    ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)

point-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
  pushout-real-projective-plane-finite-Seifert-type-2-3-4
point-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
  inl-pushout-real-projective-plane-finite-Seifert-type-2-3-4
    ( point-real-projective-plane)
```

## Properties

### Maps out of the pushout into 1-types are null-homotopic

```agda
module _
  {l : Level} {D : UU l} (T : is-1-type D)
  (φ : pushout-real-projective-plane-finite-Seifert-type-2-3-4 → D)
  where

  is-null-homotopic-map-third-filling-circle-map-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    is-null-homotopic-map
      ( φ ∘
        inr-pushout-real-projective-plane-finite-Seifert-type-2-3-4 ∘
        inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 3) (int-ℕ 4) ∘
        inr)
  pr1
    is-null-homotopic-map-third-filling-circle-map-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    φ point-pushout-real-projective-plane-finite-Seifert-type-2-3-4
  pr2
    is-null-homotopic-map-third-filling-circle-map-pushout-real-projective-plane-finite-Seifert-type-2-3-4
    t =
    ( ap
      ( φ ∘ inr-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
      ( inv
        ( htpy-third-filling-circle-map-three-sheeted-cover-finite-Seifert-type-2-3-4
          ( t)))) ∙
    ( ap
      ( φ)
      ( inv
        ( glue-pushout-real-projective-plane-finite-Seifert-type-2-3-4
          ( inr-finite-Seifert-type (int-ℕ 2) (int-ℕ 2) (int-ℕ 4) (inr t))))) ∙
    ( ap
      ( φ ∘ inl-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
      ( htpy-third-filling-circle-map-circle-bundle-real-projective-plane t))

  is-null-homotopic-map-is-1-type-pushout-real-projective-plane-finite-Seifert-type-2-3-4 :
    is-null-homotopic-map φ
  is-null-homotopic-map-is-1-type-pushout-real-projective-plane-finite-Seifert-type-2-3-4 =
    is-null-homotopic-map-cocone-is-connected-left-map
      ( map-circle-bundle-real-projective-plane)
      ( map-three-sheeted-cover-finite-Seifert-type-2-3-4)
      ( cocone-pushout
        ( map-circle-bundle-real-projective-plane)
        ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( up-pushout
        ( map-circle-bundle-real-projective-plane)
        ( map-three-sheeted-cover-finite-Seifert-type-2-3-4))
      ( zero-𝕋)
      ( is-0-connected-map-map-circle-bundle-real-projective-plane)
      ( T)
      ( φ)
      ( is-null-homotopic-map-finite-Seifert-type-2-3
        ( int-ℕ 4)
        ( T)
        ( φ ∘ inr-pushout-real-projective-plane-finite-Seifert-type-2-3-4)
        ( is-null-homotopic-map-third-filling-circle-map-pushout-real-projective-plane-finite-Seifert-type-2-3-4))
```
