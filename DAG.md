# Proof DAG: an H-space structure on the 7-sphere

Layers follow `proofs/ProofOutline.md` (steps 1–7), `DifferenceArgument.md`
(Steps 1–7, Appendices A–B) and `Imaginaroid.md` (parts 1–4). Where
`proofs/questions/` answers a question on the sketch, the answer takes
precedence; "Answers A1–A6, B" refers to `questions/SKETCH-ANSWERS.md`. "CD" is
Buchholtz–Rijke, *The Cayley–Dickson construction in HoTT*. Layers are listed in
a topological order. Each goal must type-check in agda-unimath without postulates.

## Outline step 1: the 7-sphere as a join

J1 | Associativity of joins, `(A * B) * C ≃ A * (B * C)` |
deps: none |
status: done

Note (J1): join associativity is already formalized in Coq-HoTT at
<https://github.com/HoTT/Coq-HoTT/blob/master/theories/Homotopy/Join/JoinAssoc.v>;
port that proof.

J2 | Joins of spheres: `ΣA * B ≃∗ Σ(A * B)`, hence `Sⁿ * Sᵐ ≃∗ Sⁿ⁺ᵐ⁺¹`; in particular `S³ ≃∗ S¹ * S¹` and `S⁷ ≃∗ S³ * S³` |
deps: J1 |
status: done

## Outline step 2: the Cayley–Dickson construction

C1 | Define Cayley–Dickson imaginaroids (CD Def. 4.7) and associative imaginaroids: an involutive negation on `A`, an H-space structure on `ΣA` with conjugation, and the laws `xx* = 1`, `x(-y) = -(xy)`, `(xy)* = y*x*` |
deps: none |
status: done

C2 | CD Def. 4.8: for an associative imaginaroid `A`, construct the multiplication on `ΣA * ΣA` with its unit laws, giving a noncoherent H-space |
deps: C1 |
status: done

## Outline step 3: the associative multiplication on S³ (`DifferenceArgument.md`)

### Loop-space algebra and degree maps

D1 | Interchange for H-spaces: for a pointed unital `μ`, the operation induced by `Ωμ` agrees with concatenation, and concatenation on `Ω²` commutes; `Ω` of the power map `q ↦ qⁿ` on a loop space is the power map on double loops |
deps: none |
status: done

D2 | Pointed adjunction `(ΣB →∗ Y) ≃ (B →∗ ΩY)`: naturality in both variables, pointwise multiplication corresponds to concatenation, and precomposition by meridian reflection corresponds to inversion |
deps: D1 |
status: done

D3 | The S⁰-imaginaroid and the Buchholtz–Rijke unital multiplication on `F := S³ ≃ S¹ * S¹` |
deps: J2, C2 |
status: done

D4 | Degree maps `deg_m := Σ²(z ↦ zᵐ)` on `F`: pointed homotopies `deg_u ∘ deg_v ~ deg_uv`, the pointed identification `deg_m = P_m^μ`, and `Ω(deg_m)(q) = qᵐ` |
deps: D1, D2, D3 |
status: done

### m-local types

M1 | Define `m`-local types (`q ↦ qᵐ` is an equivalence on every loop type); closure under function types, dependent products and pullbacks; for connected types it suffices to check one loop type, and for simply connected ones the double loop type |
deps: D1 |
status: done

M2 | For `m`-local `Z`, precomposition by `deg_m` is an equivalence on `F → Z` |
deps: D2, D4, M1 |
status: done

M3 | The simply connected cover `C` of the universe at an `m`-local type `Y` is `m`-local (Step 3, "Show that C is m-local") |
deps: M1 |
status: done

### Sequential colimits

Q1 | Sequential colimits commute with dependent pair types (Sojakova et al., Thm. 5.1) |
deps: none |
status: done

Q2 | Sequential colimits commute with pullbacks (Cor. 7.6) and preserve connectedness of the stages (Cor. 7.7(3)) |
deps: Q1 |
status: done

Q4 | For a pointed map `d : X →∗ X` with `Ω d ~ P_m`, the power map `P_m` is an equivalence on the loop space of the colimit of `X → X → ⋯` along `d`; hence this colimit is `m`-local when `X` is connected (version of Christensen et al., Thm. 4.20) |
deps: D1, M1, Q1, Q2 |
status: done

Note (Q4): Q4 follows `questions/Q4-SOLUTION.md`. It is proved for the
telescope of `d` itself and uses neither the commutation of loop spaces with
sequential colimits nor cofinality.

### Step 1 and Appendix A: the fracture square

T1 | The telescopes `T_m` of `deg_m` for `m ∈ {2,3,6}` are `m`-local; restriction along `η_m` gives `(T_m → Z) ≃ (F → Z)` for `m`-local `Z`; the maps `j_i : T_i → T_6` with `α_i : j_i ∘ η_i ~ η_6` |
deps: D4, M2, Q2, Q4 |
status: done

Note (T1): `j_i` is the map of telescopes induced by the degree maps
`deg (mⁿ)` (the map `v_i` of Appendix A.3) and `α_i` is its computation on the
first inclusion. T3 needs no comparison of `(v_i , γ_i)` with `(j_i , α_i)`.

T2 | Appendix A.1–A.2: the stagewise pullbacks `B_k`, the maps `t_k`, and each `t_k` is an equivalence (Bézout matrices on `ΩF × ΩF`) |
deps: D4 |
status: done

T3 | Appendix A.3 (arithmetic fracture): `F ≃ T_3 ×_{T_6} T_2` via `x ↦ (η_3 x, η_2 x, α_3(x) · α_2(x)⁻¹)` |
deps: T1, T2, Q2 |
status: done

### Appendix B: the families of Step 2

B1 | `ℝP²` as the cofibre of the degree-two circle map, a double cover `c : S² → ℝP²` with set fibres, and for `2`-local `Z` evaluation `(ℝP² → Z) → Z` is an equivalence |
deps: M1, J2 |
status: done

Note (B1): any `c` with set fibres and total space `S²` will do (Answer A5).

B2 | The complex Hopf map `h : S³ → S²` with circle fibres |
deps: J2 |
status: done

B3 | Appendix B.1: `P_2 := ‖ℝP²‖₂`, the family `A_2` of fibres of the truncation map, `a_2`, and `f_2 : S³ ≃ A_2(a_2)` by uniqueness of the (1-connected, 1-truncated) factorization |
deps: B1, B2 |
status: done

B4 | The pushouts `M(2,b,4)` for `b ∈ {2,3}`, giving `A` and `C`; `K ≃ W'` and the pushout presentation `A ≃ K ⊔_{T²} S¹` |
deps: none |
status: done

Note (B4, P1): `M(p,q,r)` is the one-step pushout over `(T + T) + T`; the three successive fillings are `third-filling-finite-Seifert-type`. P1 is the two-span lemma for arbitrary pushout cocones, to be iterated at each use; finite coproducts are nested binary coproducts.

P1 | Pushouts over coproducts of spans: for a finite family of spans `X ← Sᵢ → Yᵢ` with common left corner, the pushout of `X ← ∐ Sᵢ → ∐ Yᵢ` is obtained by attaching the `Yᵢ` one at a time, compatibly with the inclusions; then define `M(p,q,r)` as the one-step pushout over three tori and re-base the results of B4 on it |
deps: none |
status: done

B5a | Cover, Steps 1–2: the family `Q : C → 𝒰` of three-element sets, glued by the identity permutation at the base point of each torus; the total space of a family of finite sets on the circle is a sum of circles; by flattening, `Σ C Q` is the pushout of `W̃ × S¹`, five tori and five circles, with its projection to the defining pushout of `C` as a map of spans |
deps: B4, P1 |
status: done

W1 | A finite wedge of circles is a 1-type, by encode–decode over reduced words, using that finite types have decidable equality (Kraus–Altenkirch); hence a finite wedge of circles times a circle is a 1-type |
deps: none |
status: done

B5b | Cover, Step 3: the universal property of a wedge of circles and basis changes; cancellation of a filling `[1,1]` against a generator; the two cancellations `A₀`, `B₀`, leaving three fillings on a wedge of two circles times a circle |
deps: B5a, W1 |
status: done

Note (B5b): both tori are cancelled at once. A shear turns the two fillings
`[1,1]` into the product of the circle with the span that attaches two disks to
the graph, so the result is `U × S¹` for the graph `U` with these disks
attached, and the inclusion is `(w , t) ↦ (q w , χ w · t)`. The basis change is
used to show that `U` is a wedge of two circles. The inclusion of the three
remaining circles is the original one up to a homotopy.

B5 | Cover, Step 4: basis change to `U , V`, removal of windings by torus shears, change of trivialization `(w,t) ↦ (w, t − χ(w))`; hence `θ : A ≃ Σ C Q` and the three-sheeted cover `p := pr₁ ∘ θ : A → C` (Yang, Thm. 2.3, case O), together with the homotopy `p ∘ i₃ᴬ ~ i₃ᶜ` on the third filling circles |
deps: B5b |
status: done

Note (B5a, B5b, B5): paper proof in `DifferenceArgument.md`, Appendix B.2, "Deriving the cover in item 1", with the sign and base point choices of Answer B. The homotopy on the third filling circle is carried through every move (Answer A1).

B10 | The circle bundle `q : A → ℝP²` (Answer A2): the family of pointed circles with monodromy inversion on the circle, the pointed charts `τ_u`, and the gluing `v ↦ 4u + τ_u⁻¹(v)`; the total space of this family over the circle, which is equivalent to `K`, is a 1-type; maps from the torus into a 1-type with the same pair of loops are homotopic; the total space is `K ⊔_{T²} S¹`, hence `A`; `q` is constant on the third filling circle |
deps: B1, B4 |
status: done

B7 | Simple connectedness of `E := ℝP² ⊔_A C` (Answer A1), stated for maps into 1-types: every map from `E` into a 1-type `D` is null-homotopic, because `q` is a 0-connected map and a map from `C` into a 1-type is null-homotopic if it is on the third filling circle, by the homotopies of B5 and B10 |
deps: B5, B10 |
status: done

Note (B7): no presentation of a fundamental group and no image of a generator under `p` or `q` is used. The file imports B11 for the 0-connectedness of the fibers of `q`.

B11 | `π₂ A = 0`, hence `‖A‖₂ ≃ ‖A‖₁` (Answer A4): the fibre equivalences `Ω M ≃ fib(∂)`, `Ω² M ≃ fib(Ω∂)`, `Ω B ≃ fib(i)` for a pointed map; `π₂ S² ≅ ℤ` from the Hopf map; `Ω² c` is an equivalence; `r⁸ = 1` in `Ω A` |
deps: B1, B2, B10 |
status: done

Note (B7, B11): these replace the Seifert–van Kampen theorem and the long exact sequence of homotopy groups, which are no longer layers. B11 uses only that `π₂ S² → ℤ` has trivial kernel, not that it is an isomorphism.

B8 | Glue the families: `P_3 := ‖ℝP²‖₂ ⊔_{‖A‖₁} ‖C‖₁`, the family `A_3` with `E_3 ≃ ℝP² ⊔_A C`, `ι : P_2 → P_3`, the restriction equivalences `r_p`, and `a_3`, `f_3`, `b_3` |
deps: B3, B5, B10, B11 |
status: done

E1 | The pointed mapping theorem (Answer A3): for a pointed `(n−1)`-connected `n`-type `X` and a pointed `n`-type `Y`, iterated looping is an equivalence `(X →∗ Y) ≃ Hom(Ωⁿ X, Ωⁿ Y)`, with independent universe levels |
deps: none |
status: done

E2 | Eilenberg–Mac Lane spaces (Answer A3): `K(G,1)` as torsors and `K(G,n+1) := ‖Σ K(G,n)‖ₙ₊₁`; `Ω K(G,n+1) ≃∗ K(G,n)`; functoriality in `G` and its compatibility with looping; recognition of pointed `(n−1)`-connected `n`-types |
deps: E1 |
status: done

Note (E1, E2): port from Coq-HoTT upstream `master`, `theories/Homotopy/EMSpace.v` (`EilenbergMacLane`, `equiv_g_pi_n_em`, `pequiv_loops_em_em`, `em_fmap_loops_natural`, `equiv_fmap_pi_pmap`, `equiv_em_fmap`, `pequiv_em_connected_truncated`).

H1 | Cohomology `Hᵏ(X; G) := ‖X → K(G,k)‖₀` with coefficient and space functoriality; the Mayer–Vietoris sequence of a pushout, with the connecting map `w ↦ (0,0,w)`, its additivity and its naturality in the coefficients and in maps of spans; the splitting `Hᵏ(X × S¹) ≅ Hᵏ(X) × Hᵏ⁻¹(X)`, natural in `X` and `G` (Answer A6) |
deps: E2 |
status: done

H2 | Appendix B.4: the table of `H¹, H², H³` (and vanishing for `k ≥ 4`) of `ℝP²`, `A`, `C`, naturally in `G` |
deps: B4, B5a, H1, P1 |
status: done

Note (H2, H3): both use the one-step pushouts, for `M(2,b,4)` and for the cover.

H3 | Appendix B.5: the map on `K(ℤ,2)` induced by doubling is 1-truncated, so `H²(E;ℤ) = 0`; the restriction maps `d_1`, `d_2` are given by integer matrices of odd determinant and `d_3` is invertible when `3 : G → G` is, by the restrictions to the five tori of the cover; hence `H²(E_3) = H³(E_3) = H⁴(E_3) = 0` for such `G` |
deps: B5, B7, B8, H2 |
status: done

H4 | The section property `D_n` for families of `(n−1)`-connected types (projectivity for `(n−1)`-connected types): the pushout rule, contractible types, coproducts, circles, products with `S¹`, and `D_4(E_3)` |
deps: B4, B8 |
status: done

B9 | Appendix B.6: for `3`-local `Z`, evaluation `(E_3 → Z) → Z` at `b_3` is an equivalence, in every universe; the fibers of the units of the truncations of `3`-local types are recognized as Eilenberg–Mac Lane spaces by E2 |
deps: M1, B7, E2, H3, H4 |
status: done

### Steps 3–7: the difference operation

S3 | Step 3: for a family `B` of `m`-local types over `E_m` (pulled back from `E_3` when `m = 2`), evaluation `((b : E_m) → B b) → B b_m` is an equivalence |
deps: M3, B3, B7, B8, B9 |
status: done

S4 | Step 4: for `n = 0, 1, 2`, evaluation of the first section is an equivalence `𝒮ⁿ ≃ (Fⁿ → F)` on compatible pairs of sections |
deps: T3, S3 |
status: done

S5 | Step 5: the difference `D : F × F → F` with `D(e,y) = y` and `D(x,x) = e` |
deps: S4 |
status: done

S6 | Step 6: the extension `D_3` on `T_3` and the third law `D(D(x,y),D(x,z)) = D(y,z)` |
deps: T1, S5 |
status: done

S7 | Step 7: any `D` on a connected pointed type satisfying (∗) yields a unital associative multiplication; apply it to `F` and make the unit laws coherent |
deps: S6 |
status: done

## Outline step 4: the imaginaroid laws on S³ (`Imaginaroid.md`)

I1 | Part 1: the negations `n_k` on spheres and meridian reflection `R_k`; `n_2` is an involution, `n_2 ~ R_2`, and conjugation is homotopic to `ΣR_2` |
deps: none |
status: done

I2 | Part 2: the inverse laws `xx* = 1` and `x R_3(x) = 1` for the multiplication of S7 |
deps: D1, D2, S7, I1 |
status: done

I3 | Parts 3–4: uniqueness of right inverses, right negation `x(-y) = -(xy)` and `(xy)* = y*x*`; `S²` is an associative imaginaroid |
deps: C1, I2 |
status: done

## Outline steps 5–7: conclusion

F1 | `S³ * S³` is a noncoherent H-space (apply C2 to I3), and so is `S⁷` by transport along J2 |
deps: J2, C2, I3 |
status: done

F2 | The final theorem, in its own documented file: a closed term of `coherent-unital-mul-Pointed-Type (sphere-Pointed-Type 7)` |
deps: F1 |
status: done
