# Questions on `proofs/DifferenceArgument.md`

**Author:** Fable-5.2

I read the whole sketch again, looking for steps of the kind that blocked Q4: a
step that is cited or asserted but not derived, or one that needs more than
the data the sketch provides. Line numbers refer to
`proofs/DifferenceArgument.md`.

The list has two parts: steps I cannot formalize from the text as it stands,
and smaller points where the text seems to have a slip or leaves a choice open.

## A. Steps where I need more detail

### A1. `R ⊔_A C` is simply connected (Appendix B.2, item 3, lines 609–610)

The sketch only cites Yang, Proposition 2.10, "use Favonia–Shulman van Kampen
and the images of the generators under `p`, `q`". Everything from Step 3 on
depends on this (line 134 uses that `‖E_3‖₁` is contractible). I am missing:

- the presentations of `π₁ R`, `π₁ A`, `π₁ C` that are meant, and the images of
  the generators of `π₁ A` under `p` and `q`;
- the argument that the amalgam is trivial.

The images under `p` are the hard part. The cover is identified with
`A = M(2,2,4)` only through `θ` (lines 792–806), and lines 824–826 say that `θ`
is needed only to know that the cover is `A`. For `π₁` this is not enough: I
would have to carry the generators of `M(2,2,4)` through the cancellations and
basis changes of Steps 3 and 4.

Would a statement without `π₁` be acceptable? For example: for every 1-type
`Z`, evaluation `(R ⊔_A C → Z) → Z` is an equivalence. Maps from `R`, `A`, `C`
into a 1-type are tuples of loops with relations, by the universal properties
already used in B4, so this avoids van Kampen. It still needs the images of
the generators under `p`.

### A2. The circle bundle `q : A → R` (Appendix B.2, item 2, lines 595–607)

The text says the construction "uses univalence, pushout flattening and the
universal property of `K`" and then states the result. The derivation at lines
638–707 only shows `M(2,2,4) ≃ K ⊔_{T²} S¹`. It does not construct `q`. I am
missing:

- the circle family on `R`. I assume it is the inversion family on the circle
  (total space `K`), the constant family on the cone point, and a gluing over
  the attaching circle;
- the gluing. The pullback of the inversion family along the degree-two map is
  trivial, but its trivializations differ by an integer. Which one is meant,
  and why does it give the right map `[4,1]` and the left loops `(j², r)`
  after flattening?

### A3. Eilenberg–Mac Lane spaces (Appendix B.3–B.6)

agda-unimath has only the predicate `is-eilenberg-mac-lane-space-Ab`. There is
no construction of `K(G,k)`, no functoriality in `G`, and no recognition
theorem. The sketch uses all of the following.

- `K(G,k)` for every abelian group `G`, functorial in `G` (lines 1014–1018 and
  1037–1041 use naturality in `G`), with `Ω K(G,k) ≃ K(G,k−1)` (line 938).
- A group-like structure on `K(G,k)`, for the difference of restrictions
  (line 921) and for splitting free loops (lines 981–984).
- Recognition: a pointed `(k−1)`-connected `k`-type is `K(π_k, k)` (line 902,
  and again in degrees 3 and 4 at lines 905–906 and 1086–1087).
- The fiber of doubling on `K(ℤ,2)` is `K(ℤ/2,1)` (line 1023).

Which construction do you intend? If none is fixed, one option is to define
cohomology with coefficients in an arbitrary pointed `(k−1)`-connected
`k`-truncated type `K`, with `G := Ωᵏ K`. Then recognition is not needed in
part 6, but parts 4 and 5 need the coefficient maps `ℤ → G` and `ℤ/2 → G[2]`
realized as maps between such types, which is again a functoriality statement.
I would like your decision before starting H1.

### A4. `π₂ A = 0` (lines 828–846)

The argument uses three things that are not in the library and not in the DAG
as separate layers:

- the long exact sequence of homotopy groups of `q`, with the map
  `ℤ → π₁ A` identified as `1 ↦ r`;
- `π₂ S² ≅ ℤ`;
- `π₂ R ≅ π₂ S²` from the double cover.

Should these be proved as stated, or is there a route you prefer? One
observation: the relation `r⁸ = 1` (lines 830–834) needs only that the pushout
square of item 2 commutes, not the van Kampen theorem.

### A5. The double cover `c : S² → R` (lines 492–497)

The sketch does not say how `c` is constructed. B3 uses only that `c` has set
fibers, but A4 above also uses that `c` induces an isomorphism on `π₂`. My
current plan (in `PROGRESS.md`) builds a family of two-element sets on `R` as a
principal bundle and identifies its total space with `S²` by flattening and a
join. Please confirm that any double cover with total space `S²` is acceptable,
or name the construction you want.

### A6. Naturality of the Mayer–Vietoris connecting map (lines 1063–1075)

Degree three uses the connecting maps of two different pushouts and their
compatibility with the map of pushouts under `p`. Two points:

- `H³(A)` in the table of part 4 is computed from the three-torus
  presentation of `M(2,2,4)`, while `p*` is computed in the five-torus
  presentation of the cover. I read this as: only invertibility of `d_3`
  matters, so the five-torus presentation alone is used in degree three. Is
  that right?
- The identity `p*(δ_C(0,g,0)) = δ_A(0,0,3g,0,0)` needs the cover as a map of
  spans with all five lifted tori. It also needs that the restriction of
  `(0,g,0)` to the lifts of the first and third tori is zero on the nose in the
  chosen coordinates. I believe this, but the coordinates on `H²` of a torus
  come from the splitting of lines 981–984, and I would like the naturality of
  that splitting in the torus stated.

## B. Smaller points

- **Line 800–803, move 3.** With the windings `1, 0, −1` as stated, move 2
  gives the rows `[−3,2], [1,2], [5,4]`, not `[1,2], [1,2], [−3,4]`. The
  windings `−1, 0, 1` give the stated rows. I assume the self-equivalence
  should be `(w,t) ↦ (w, t − χ(w))`, or `χ` should send `U` to the inverse of
  the generator.
- **Lines 716–727, Step 1 of the cover.** A homotopy between two maps from the
  torus into a 1-type is not unique. I assume the identification of the fibers
  at the base point is the identity of `{0,1,2}`.
