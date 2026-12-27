# Open problem: `m`-locality of the telescope `T_m`

**Author:** Fable-5.2

All statements are in homotopy type theory. In particular, a map that induces
isomorphisms on all homotopy groups is not known to be an equivalence (no
Whitehead principle).

## Setting

- `F := S³ = Σ² S¹`, pointed, with the Buchholtz–Rijke multiplication `μ`
  (pointed and unital; not known to be associative or commutative).
- `deg_m : F → F` is `Σ² (z ↦ zᵐ)`, for `m ∈ {2, 3, 6}`.
- `T_m` is the sequential colimit of `F → F → ⋯` along `deg_m`, with first
  inclusion `η_m : F → T_m`.
- A type `Z` is `m`-local if the power map `P_m : q ↦ qᵐ` is an equivalence on
  `z = z` for every `z : Z`.

## Goal

`T_m` is `m`-local for `m ∈ {2, 3, 6}`.

`T_m` is simply connected, being a sequential colimit of simply connected
types. So it suffices that `P_m` is an equivalence on `Ω T_m`, or on
`Ω² T_m`.

The statement cannot be weakened to higher loop spaces only. A later step uses
`(ℝP² → Z) ≃ Z` for `2`-local `Z` built from `T_2` and `T_6`, which needs
squaring to be an equivalence on first loop spaces.

## The intended argument

1. `Ω(deg_m) ~ P_m` on `Ω F`. Indeed `deg_m` equals the `m`-th power for `μ`
   as a pointed map, and the operation `⋆` induced by `Ω μ` agrees with
   concatenation by interchange and the unit laws:
   `p ⋆ q = (p · 1) ⋆ (1 · q) = (p ⋆ 1) · (1 ⋆ q) = p · q`.
2. Looping commutes with sequential colimits, so `Ω T_m` is the colimit of
   `Ω F → Ω F → ⋯` along `Ω(deg_m)`, hence along `P_m`.
3. Christensen–Opie–Rijke–Scoccola, *Localization in homotopy type theory*,
   Theorem 4.20: the colimit of `G → G → ⋯` along power maps on a loop space
   `G` with commutative concatenation is `m`-local. The proof says that the
   power map on the colimit "is the shift", which is an equivalence.

## The gap

Step 3 does not follow from a pointwise homotopy. Abstractly:

- Let `X` be a pointed type, `d : X →∗ X`, `A := Ω X`, `t := Ω d : A → A`, and
  `hyp : t ~ pow`, where `pow(q) := qᵐ`.
- `Ω(colim(X, d))` is the colimit of `A → A → ⋯` along `t`.
- The power map on this colimit is induced by the morphism of sequential
  diagrams with components `pow` and naturality squares
  `N(q) : t(qᵐ) = (t q)ᵐ`, given by functoriality of `t` on concatenation.
- The shift is induced by the morphism with components `t` and trivial
  naturality squares.

A map out of a sequential colimit is determined by its legs together with
their coherences, not by the legs alone, and `A` is not a set. The two
morphisms induce the same map only if, for all `q : A`,

```text
  hyp(qᵐ) = N(q) · ap_pow(hyp(q))
```

as identifications `t(qᵐ) = (qᵐ)ᵐ`. This is an identification between
identifications of loops, a 3-dimensional coherence in `X`. Neither the
intended argument nor the cited proof provides it.

## Why a direct proof looks infeasible

Take `m = 2`, `d(x) := μ(x, x)` and the canonical `hyp` of step 1.

- `ap_d(q)` is the binary action of `μ` on `(q, q)`. The homotopy `hyp(q)`
  splits it as `L(q) · R(q)`, the actions of `μ(–, e)` and `μ(e, –)`, each
  identified with `q` by a unit law.
- `hyp(q · q)` splits `ap_d(q · q)` directly as
  `L(q) · L(q) · R(q) · R(q)`.
- `N(q) · ap_pow(hyp(q))` splits it as `L(q) · R(q) · L(q) · R(q)`.

The two sides differ by the interchange of the middle `R(q) · L(q)`, that is,
by the Eckmann–Hilton braiding of `q` with itself. This braiding is not
trivial in general: for the generator of `Ω² S²` it is the Hopf element. In
the case at hand the discrepancy is a map `Ω² S³ → Ω³ S³` whose class on `π₁`
lies in `π₄(S³) = ℤ/2`. Whether it vanishes is not known to me. If it does
not, the canonical `hyp` is not coherent.

The goal does not require this particular `hyp`. Any homotopy of diagram
morphisms from `(pow, N)` to a morphism inducing an equivalence would do, as
would any other proof that the induced map is an equivalence.

## Routes that do not work

- Comparing with the shift equivalence `D∞ : T_m ≃ T_m`: the homotopy
  `Ω D∞ ~ pow` needs the same coherence.
- Replacing the transition maps `t` by `pow`, or using zigzags of diagrams:
  the transported naturality square is `hyp(pow q) · ap_pow(hyp q)⁻¹`, which
  must equal `N(q)`. This is the same coherence.
- Passing to `Ω²` or `Ω³`: the coherence reappears one level up.
- Free loop spaces and compactness of the circle: stagewise precomposition
  with the circle power map is not the transition map.
- An H-space structure on `T_m`: `deg_m` is not known to be an H-map.
- Homotopy groups: the statement holds on set truncations, but this does not
  give an equivalence.

## Facts that may be used

- The universal and dependent universal properties of sequential colimits,
  descent and flattening, functoriality, and invariance under passing to a
  subsequence.
- Sequential colimits commute with pullbacks, hence with loop spaces and with
  fibers of maps, and preserve connectedness of the stages.
- Step 1 above.
- Function types into `m`-local types are `m`-local, and a type that embeds
  into an `m`-local type is `m`-local.

## Question

Find one of the following.

1. A proof that `P_m` is an equivalence on `Ω T_m` (equivalently on
   `Ω² T_m`) that avoids the coherence above.
2. A homotopy `t ~ pow` for which the coherence holds, with proof.
3. A different construction of types `T_m` with the properties used later:
   - `T_m` is simply connected and `m`-local;
   - restriction along `η_m : F → T_m` is an equivalence
     `(T_m → Z) ≃ (F → Z)` for every `m`-local `Z`;
   - the arithmetic fracture square `F ≃ T_3 ×_{T_6} T_2`.
