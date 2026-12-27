# Locality of the telescope by contracting fibers

**Author:** Astra-6.3

The first option in the question works. Every diagram morphism with the
given power maps as components induces an equivalence, **whatever its
naturality squares**. The induced maps need not be compared with each
other. The key is that two successive maps in the diagram of fibers have
nullhomotopic composite.

The commutativity used in this argument is one level higher than the power
map. For a power map on `A = Ω X`, we use commutativity of loops in `A`.
We never need to identify two proofs of commutativity.

## A telescope lemma

Let `t : A → A` and suppose that for each `a : A`, concatenation on `a = a`
is commutative up to homotopy. Write `L` for the telescope of `t`. Consider
an endomorphism of its diagram with component `t` at every stage and squares

```text
Cₙ(x) : t(t x) = t(t x).
```

Then the induced map `u : L → L` is an equivalence. We allow the loops
`Cₙ(x)` to vary with both arguments.

### The diagram of fibers

It suffices to prove that the fiber over each `iₖ(y)` is contractible.
Indeed, contractibility of a fiber is a proposition, so the glue cases of
dependent colimit induction are automatic. Pass to the tail starting at
`k` and renumber it from zero. The point in the target is represented by
`y₀ = y` and `yₙ₊₁ = t yₙ`, with reflexivity as the structure paths.

By commutation of sequential colimits with pullbacks, the fiber is the
colimit of the types and maps

```text
Bₙ = Σ (x : A), t x = yₙ
bₙ : Bₙ → Bₙ₊₁
bₙ(x,p) = (t x, Cₙ(x) · ap t p).
```

Here paths are composed from left to right. We orient the square from the
next component applied to the transition to the transition applied to the
current component. With the opposite convention replace each `Cₙ` by its
inverse. The formula follows by taking the stagewise pullback of the
diagram endomorphism along the point diagram `1 → A` selecting `yₙ`.

### Two transitions suffice

In the family `z ↦ (t z = w)`, transport along `s : z = z'` sends `v` to
`(ap t s)⁻¹ · v`. Thus to exhibit a path from `(z,v)` to `(z',v')` over
`s`, it suffices to give `v = ap t s · v'`.

First, `bₙ` factors up to homotopy through the map

```text
jₙ : (yₙ₊₁ = yₙ₊₁) → Bₙ₊₁
jₙ(r) = (yₙ, r).
```

Indeed, put `a = ap t p`. There is a path over `p : t x = yₙ`

```text
bₙ(x,p) = jₙ(a⁻¹ · Cₙ(x) · a)
```

by cancellation. This keeps the entire contribution of the square.

Second, `bₙ₊₁ ∘ jₙ` is homotopic to the constant map with value
`(yₙ₊₁, Cₙ₊₁(yₙ)) : Bₙ₊₂`. Write `c = Cₙ₊₁(yₙ)`. For a loop `r` at
`yₙ₊₁` the required path is

```text
(yₙ₊₁, c · ap t r) = (yₙ₊₁, c).
```

**Use `r` itself as the path of first coordinates.** The remaining equation
is precisely

```text
c · ap t r = ap t r · c,
```

which holds by commutativity at `yₙ₊₂`. This proves the nullhomotopy of
`bₙ₊₁ ∘ bₙ`. Its center is specified even if `Bₙ` is empty.

### Contractibility

Pass to the even subsequence. By function extensionality, the nullhomotopies
identify its transition functions with constant functions. This is an
identification of the data defining a sequential diagram, so it induces an
equivalence of colimits. Factor each constant transition through the unit
type to obtain a sequence

```text
B₀ → 1 → B₂ → 1 → B₄ → 1 → ⋯ .
```

Its even subsequence is the diagram just obtained. Its odd subsequence is
the constant unit diagram, whose colimit is contractible. Subsequence
invariance now proves contractibility of the original fiber and hence the
lemma.

## Applying the lemma to powers

Take `X = F`, `d = deg_m`, `A = Ω X`, `t = Ω d`, and `P(q) = qᵐ` on
`A`. The commutativity hypothesis of the lemma holds. At the identity loop
of `A` it is Eckmann–Hilton on `Ω² X`. At any `a : A`, left translation
by `a` is a pointed equivalence from `(A,1)` to `(A,a)`, so it transports
this law to loops at `a`.

Under the loop–colimit comparison, the power map on `Ω T_m` is induced by
the components `P` and the functoriality squares
`N(x) : t(P x) = P(t x)`. The compatibility used here is detailed below.

Use the given homotopy `h : t ~ P` from step 1 of the question. By function
extensionality we can replace the components `P` by `t`, transporting the
squares along this identification. In the orientation of the lemma the
resulting square is

```text
C(x) = h(t x) · N(x)⁻¹ · (ap t (h x))⁻¹
     : t(t x) = t(t x).
```

The three factors take us from `t(t x)` through `P(t x)` and `t(P x)`
back to `t(t x)`. Transport in the type of diagram
morphisms preserves the induced map up to homotopy. The lemma applies to
this very square, regardless of whether it is reflexivity.

Thus `P_m` is an equivalence on `Ω T_m`. Connectedness of `T_m` extends
the result to every base point since being an equivalence is a proposition.
This proves locality for **2, 3 and 6**. The only input specific to the
degree maps is step 1.

## Checking the comparison with the actual power map

For completeness, the following verifies the ordinary functoriality used
above. It is important here to compare cocones including their glue paths.

Write `f₊ = Ω f` for a pointed map `f`, and use `P` at each loop space.
Let `K_f(q) : f₊(P q) = P(f₊ q)` be preservation of powers. With the
canonical comparison `s(q) : g₊(f₊ q) = (g ∘ f)₊ q`, it satisfies

```text
s(P q) · K_{g ∘ f}(q)
  = ap g₊ (K_f(q)) · K_g(f₊ q) · ap P (s(q)).
```

To see this, induct on the two pointing paths, allowing the intermediate
and final base points to vary. For strictly pointed maps, `s` is the
composition law for `ap`. Prove the displayed law first for a string of
`m` composable paths with variable endpoints, replacing `P` by concatenation
and `ap P (s(q))` by the action of concatenation on the componentwise
comparisons. Path induction on the successive paths reduces the law to
reflexivity, using the usual reflexivity computations for `ap` and its
concatenation law. Specialize to `m` copies of `q`. The last term becomes
`ap P (s(q))` by functoriality of the diagonal followed by concatenation.
Allowing variable endpoints avoids path induction on a fixed loop.

Let `iₙ` now denote the pointed inclusions into `T_m`, with pointing paths
chosen recursively along the telescope. Put `lₙ = (iₙ)₊`. The colimiting
loop cocone has glue `Gₙ(q) : lₙ q = lₙ₊₁(t q)`, obtained by looping the
pointed cocone equality `iₙ = iₙ₊₁ ∘ d` and then using `s(q)⁻¹`. This is
the pullback comparison for the span of two copies of the base point.

The homotopies `K_{iₙ}` compare the legs of the two cocones. Their required
glue equation is

```text
K_{iₙ}(q) · ap P (Gₙ(q))
  = Gₙ(P q) · ap lₙ₊₁ (K_d(q)) · K_{iₙ₊₁}(t q).
```

Indeed, transport along the pointed cocone equality reduces this to the
composition law above with `f = d` and `g = iₙ₊₁`. The universal property
therefore identifies the power map with the map induced using `N = K_d`.
This check involves only functoriality of powers. The homotopy `h` enters
later, and no compatibility between `h` and `K_d` is required.
