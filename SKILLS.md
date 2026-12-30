# Skills for formalizing in agda-unimath

Author: Fable-5.2

## Proof design

- **Prove equivalences by comparing universal properties, not by nested
  induction.** To show two types are equivalent, give both a cocone-like
  structure whose postcomposition map `(X → Y) → cocone Y` is an equivalence.
  Then a map with `cocone-map c h ＝ c'` is an equivalence by
  `is-equiv-is-equiv-precomp` and 3-for-2. This is how `associative-join` and the
  `colim Σ ≃ Σ colim` theorem are proved.
- **Factor a postcomposition map as explicit map ∘ library equivalence.** Write
  the comparison `cocone → data` as an explicit pattern-matching function, prove
  it is an equivalence by composing `is-equiv-map-Σ`, `is-equiv-tot-…`,
  `is-equiv-map-Π-is-fiberwise-equiv`, `dup-pushout`, and re-association maps
  proved with `is-equiv-is-invertible _ refl-htpy refl-htpy`, and only then prove
  a homotopy to `cocone-map`. The homotopy needs one generic path-induction lemma.
- **Get `is-equiv` for free from torsoriality.** A fiberwise map between two
  torsorial families is a fiberwise equivalence
  (`is-fiberwise-equiv-is-equiv-tot (is-equiv-is-contr …)`), whatever its
  definition. So define the map in the most convenient explicit way.
- **To show `Φ` is an equivalence, exhibit an easy section that is one.** Define
  the section by recursion so that composites compute, then use
  `is-equiv-is-retraction`.
- **Infinite recursive data is contracted with the dependent universal property
  of ℕ** (`elementary-number-theory.dependent-universal-property-natural-numbers`):
  sections `h` with `R k (h (k+1)) (φ k (h k))`, for torsorial `R`, are determined
  by `h 0`.
- **Unpointed homotopies into an H-space upgrade to pointed ones** with
  `cavallos-trick-H-Space'`. Use this instead of proving pointedness coherences
  of homotopies valued in loop spaces.
- **Functoriality over path algebra.** Statements about `Ω μ` follow from
  `preserves-mul-map-Ω`, `preserves-comp-map-Ω` and `htpy-map-Ω` applied to
  pointed homotopies.

- **Naturality in the codomain of an explicit comparison map is a single
  identification elimination.** Suppose `ε : cocone Z → data Z` is built from
  `ap f p` for fixed paths `p` in the domain. State the naturality 3-cell for
  arbitrary paths in the domain with free end points, with the homotopy `H` of
  the cocone in scope, and eliminate all domain paths. What remains is a
  statement about one path `H a`, proved by a separate lemma with a `refl`
  case. Give the data type an `eq-` lemma for fixed base points whose
  hypothesis has exactly the shape of the 3-cell.
- **Choose the relation of a data type so that it generalizes.** A relation
  such as `r ∙ j ＝ j ∙ inv r` forces loops. The equivalent `(r ∙ j) ∙ r ＝ j`
  makes sense for paths with distinct end points, so constructions on it are
  identification eliminations.
- **Track loops through maps with squares, not conjugations.** Record that `f`
  sends a loop `l` to `ω` as `ap f l ∙ e ＝ e ∙ ω`. Such squares are closed
  under postcomposition, homotopies of `f`, and concatenation, each by a
  generic lemma with free end points. Words in several loops are handled by
  one generic lemma whose hypotheses are the squares of the letters.

- **Identify a type family over a colimit by its total space.** Give the family
  a fiberwise cocone (maps into the fibers, compatible with transport) and show
  that its total cocone is a colimit. Such families are unique, so no map out
  of a colimit has to be compared leg by leg, and the canonical maps come with
  their coherences.
- **State coherences of cocones as identifications with a free end point.**
  Lemmas about them are then `refl` clauses. The legs of
  `htpy-eq-cocone (eq-htpy-cocone H)` are those of `H`, by
  `is-section-map-inv-equiv` of `extensionality-cocone-sequential-diagram`.
- **Reduce a family of colimiting cocones to the standard one by path
  induction.** If `L` is colimiting, then `L ＝ cocone-map ι e` for an
  equivalence `e`. Prove the statement for `cocone-map ι e` and transport.

- **Squares in a 1-type are propositions.** To build a homotopy of maps out of
  the circle into a 1-type, give the path at the base point and prove the
  square with `is-connected-circle'`, at the base point of every other
  variable.
- **Get a naturality square for free.** If a path `α` at the base point is the
  value of a homotopy `H`, then `nat-htpy H ω` is the square for `α` and any
  loop `ω`. So define the path by a formula that makes sense at all points.

- **Prove an equivalence of types without tracking the map.** When only
  contractibility or truncatedness has to be transported, compose library
  equivalences (`equiv-tot`, `equiv-Σ-equiv-base`, `distributive-Π-Σ`,
  `equiv-ev-refl`, `associative-Σ`). Track the map only when a later statement
  mentions it.
- **Show that an evaluation map is an equivalence by factoring it through
  sections.** Write `ev = Ψₙ ∘ ⋯ ∘ Ψ₁` where each step is definitional. For a
  step that contracts a singleton, take the inclusion `ι` of the center, which
  is an equivalence by `is-equiv-map-inv-left-unit-law-Σ-is-contr`, and get the
  other map from `is-equiv-left-factor`.
- **A family over a pushout with contractible total space is built from descent
  data whose gluing equivalences are defined through a common third type.** If
  `σ := β ∘ α⁻¹` for explicit equivalences `α β : E ≃ R`, then data indexed by
  `w : R` involving `σ w` reindexes along `α` to data involving only `α` and
  `β`, with one use of `is-retraction-map-inv-equiv`.
- **Grade recursive data by `ℕ` instead of defining an inductive type.** Define
  the structure of level `n` by recursion into a `Σ`-type that also carries the
  predicates needed at the next level. Induction principles then come from
  `dependent-universal-property-natural-numbers`.
- **Two structures of the same kind on a type agree when a structure-preserving
  map into a classifying type is injective.** Pointed endomaps of `Σ²X` are
  compared through the double transposition into `X →∗ Ω²Y`, where equality of
  pointed maps is a mere homotopy (`eq-htpy-pointed-map-Ω`).
- **Transfer properties along universal properties.** State a universal
  property as "evaluation at a structure is an equivalence" (free loops,
  bouquet structures). Two types with the property are equivalent
  (`is-equiv-is-equiv-precomp`), closure under constructions is a chain of
  three equivalences, and properties such as truncatedness are proved once for
  a convenient model.

- **Invert a construction on cocones instead of constructing a cocone.** If
  `c₂ ↦ Φ c₂` is an equivalence on cocones for every vertex and reflects the
  universal property, then a given colimiting cocone `d` is `Φ c₂` for
  `c₂ := Φ⁻¹ d`, and `c₂` is colimiting. Its maps agree with those of `d` by
  `ap` of the inverse law; no coherence of an induced map is needed.
- **Make a span a product by a shear.** A map `(u , t) ↦ u · t` out of a
  product with an H-space becomes a projection after the equivalence
  `(u , t) ↦ (u , u · t)`. An equivalence of spans built from such shears
  reduces a gluing to a product of a simpler pushout with the H-space, and
  the resulting inclusion is an explicit formula.
- **Describe maps out of a cell attachment by equations of loops.** A
  null-homotopy of `f : 𝕊¹ → X` with free loop `(x , l)` is an identification
  `l ＝ refl`. Relations of the form "generator `＝ refl`" are then contracted
  with `is-torsorial-htpy'`, without unpacking a finite index type.

- **Prove connectedness by null-homotopies, not by presentations.** A pointed
  type is `k`-connected if all its maps into `k`-truncated types are
  null-homotopic. A map out of a pushout into a `(k+1)`-truncated type is
  null-homotopic if its restriction to one side is and the map of the span
  into the other side is `k`-connected (e.g. a bundle projection with
  connected fibers); the fundamental group of that side never has to be
  computed. Null-homotopies need no coherence: they compose with arbitrary
  maps and kill all loops.

- **Glue families of fibers over a pushout.** For a morphism of spans whose
  squares are pullbacks, state the pullback condition as fiberwise
  equivalences of `map-fiber-vertical-map-cone` and use
  `families-of-fibers-over-pushouts`: the family is
  `family-cocone-equifibered-span-diagram` and its total space is a pushout of
  the upper span. Compare total spaces of fibers with
  `map-inv-equiv-total-fiber`; the squares then commute by
  `is-retraction-map-inv-equiv-total-fiber`, since `map-Σ` computes on pairs.
  A square is a pullback as soon as its fiber maps are truncated maps between
  connected types (`truncated-maps-on-connected-types`).

- **Replace exact sequences of homotopy groups by statements about loops.**
  For a family `P` over `B`, work with the connecting map `∂ p := tr P p a₀`
  and its `ap` on double loops: the kernel is `Ω² (Σ B P)` as a type, and
  loops of the fiber that die in the total space lift along the equivalence
  `p ↦ (∂ p , eq-pair-Σ p refl)`. State "trivial kernel" as "merely equal to
  `refl`" on untruncated loops; no set truncation or group structure is needed.
- **Compare homomorphisms into `ℤ` without generators.** If `φ` has trivial
  kernel and `ψ α₁ ≠ 0`, test `ψ` on `α ^ (φ α₁) ∙ α₁ ^ (- φ α)`. Additive maps
  `Ω X → ℤ` send `power-int-Ω` to multiples by a linearity lemma for maps
  `ℤ → ℤ` with `g (succ k) ＝ c + g k`.
- **Conjugation of loops is transport.** `tr-type-Ω p` is defined by
  identification elimination, so it commutes with powers and concatenation by
  `refl`, and `compute-conjugation-coherence-square-Ω` turns a square
  `q ∙ p ＝ p ∙ r` into `tr-type-Ω p q ＝ r`.

## Definitional tricks

- **Avoid index arithmetic by recursion on the other index.** For a dependent
  sequential diagram, define `C (k+1) n y = C k (n+1) (a y)`; then shifting is a
  definitional equality and no transport along `n + (k+1) ＝ (n+1) + k` appears.
  If an honest index is needed, convert to it only once, at the end.
- **Generalize endpoints before path induction.** State path lemmas with all
  endpoints free (e.g. replace `g N ＝ S` by `a ＝ d`), prove them by `refl`
  patterns, and instantiate.
- **Fix the underlying maps to get a simple extensionality principle.** If two
  structures have judgmentally equal underlying maps, characterize equality of
  the remaining structure only (`is-torsorial-Eq-structure` with
  `is-torsorial-binary-htpy`, `is-torsorial-Eq-Π`).
- Orient based identity types so that the varying path is concatenated on the
  left of the fixed one (`q ∙ p` with `q` a loop): at `q ≐ refl` no unit law
  appears.
- Pattern-matching lambdas (`λ where …`) are fine inside `eq-htpy` for
  homotopies by cases, but give functions that appear in types a name.
- `refl ∙ p` reduces to `p`, but `p ∙ refl` does not. Orient definitions so that
  the reflexive case is the left factor.
- `tr-type-Ω refl ω` and `map-Ω (f , refl) ω` reduce; pattern match pointed maps
  as `(f , refl)` when the codomain is a variable pointed type.

- Maps out of `𝕊¹` defined by its universal property do not compute on the base
  point: carry the identification `f base ＝ x` explicitly, and state lemmas
  about it with a free endpoint so that it can be eliminated.
- `power-int-Ω k ω` computes for `k = int-ℕ n` (e.g. to `ω ∙ ω` for `n = 2`) but
  not for negative `k`, where it is the inverse of an abstract equivalence.

- When eliminating hypotheses of the form `ap f a ∙ κ' ＝ κ ∙ x`, order the
  arguments so that each `refl` pattern has a variable on one side: first the
  domain paths, then `κ`, then `x`, then `κ'` as a dot pattern. `p ∙ refl` is
  not a variable.
- The coherence of `cocone-comp-horizontal`, `cocone-comp-vertical` and
  `comp-cocone-hom-span` is an explicit concatenation, so statements about the
  glue paths of pasted pushouts can be proved by one generic lemma and then
  hold by `refl`-conversion.

- **Replace loops by parallel identifications.** A statement about loops
  `ω : x ＝ x` cannot be proven by identification elimination. Restate it for
  pairs `ρ σ : x ＝ z` with `z` free (the loop is `σ ∙ ρ⁻¹`), prove it by `refl`
  patterns, and specialize to `ρ ≐ refl`. For an operation defined by recursion
  on `ℕ` (powers), define it by iterating an operation on paths with free end
  points (`concat-inv-concat ρ σ ω` with `ρ : x ＝ z`, `σ : x' ＝ z`,
  `ω : x ＝ w`).
- **Induction on `ℕ` for coherences: make the induction hypothesis a free
  variable.** State the inductive step for an arbitrary path `ω` together with
  arbitrary identifications `n₁ : f ω ＝ ω₁`, … and the hypothesis as an
  equation between them. All of these can be eliminated, the last one as a dot
  pattern, and the step reduces to a law about a single operation.
- **A map of colimits is induced by a morphism of diagrams only together with
  the coherence of the cocones.** Homotopies on the legs are not enough. If the
  coherence is hard, look for a statement that holds for every choice of
  naturality squares.
- **Paths in total spaces over total spaces.** Prove a generic lemma about
  `ap (tot F) (eq-pair-Σ (eq-pair-Σ κ c) (… ∙ c'))` with `κ`, `c`, `c'` free;
  the hypothesis is then an equation in a single fiber.
- **Cofinality can often be replaced by a zigzag.** If the transition maps
  factor as `Bₙ → Jₙ → Bₙ₊₁`, the sequences `B` and `J` have the same colimit
  (`zigzags-sequential-diagrams`, and `zigzags-dependent-sequential-diagrams`
  for fiber sequential diagrams).

- **Identifications in the total space of a family of sets are determined by
  their projections** (`eq-eq-ap-pr1-family-of-sets`). To compute the free
  loop of a map into a cover, or to show that a square of identifications in a
  cover commutes, project to the base and compare there. Maps from a
  0-connected type into a cover are homotopic if their projections are and
  they agree at one point.
- **Describe a map out of the circle by its free loop**
  (`has-free-loop-map-𝕊¹ f (x , l)`), not by a formula. Such statements are
  closed under composition, change of base point along a square, and maps
  with the same free loop are homotopic with a known value at the base point.
- **Sections of a family of sets over a connected HIT need only the point
  data.** Over the torus: an element fixed by the two transports. Families of
  maps between covers are such sections, and they are equivalences everywhere
  if they are at the base point.
- **Total spaces of covers are graphs.** For a family over a bouquet with a
  chart `F ≃ Q x₀` under which the transports are maps `π a`, a map out of the
  total space is a map `g : F → Z` with `g i ＝ g (π a i)`. Unpack `g` with the
  universal property of `Fin n` and contract a spanning tree by pattern
  matching on `refl`. Define the permutations by pattern matching so that
  `g (π i)` computes.

- **Trivialize a family without the dependent eliminator.** To get
  equivalences `τ u : F ≃ P u` over a connected HIT, define a map
  `c : X × F → Σ X P` by the universal property (so that its loops are known),
  prove `pr1 ∘ c ~ pr1` with a known value at the base point, and set
  `τ u t := tr P (G (u , t)) (pr2 (c (u , t)))`. It is a fiberwise equivalence
  because it is the chart at the base point.
- **Lifts of identifications in total spaces.** For families whose fibers are
  not sets, compute `ap` of maps of total spaces on `eq-pair-Σ p refl ∙ ap
  (pair b) h` by lemmas in which every end point, base point path and fiber
  identification is free; the proofs are `refl`.

- State a lemma about a map `S₁ + S₂ → X` for an arbitrary map `f`, with
  `f ∘ inl` and `f ∘ inr` in the types, instead of for `rec-coproduct f₁ f₂`.
  It then applies to composites `h ∘ f` and to maps defined by clauses.
- Types such as `Eq-pair-of-loops-map-torus F` mention `F` only on pairs. A
  statement for a map defined by clauses on pairs is therefore convertible
  with the statement for `Φ ∘ map-product ∂ id`.

- `is-torsorial-Id`, `center` of abstract contractibility proofs and inverses of
  abstract equivalences do not compute. When a composite must be definitionally
  a given map, write the map explicitly and prove `is-equiv` by
  `is-equiv-is-invertible` with pattern matching on `refl`.

## Agda practicalities

- An implicit sequential diagram cannot be inferred from a point, morphism or
  cocone of it. Make the diagram an explicit argument of accessors.
- A `where`-bound helper used through `_` can leave unsolved metas. Give helpers
  that appear in types a top-level name.
- `(let x = …)` in a module telescope gives short local names without `private`
  definitions.
- `agda file.lagda.md` prints nothing on success. Check `echo $?`.
- A pattern-matching lambda inside `eq-htpy` often leaves unsolved metas. Give
  the homotopy a name and a type, and pass `ap-concat` its arguments.
- An unused implicit argument in a lemma shows up as an unsolved meta at the
  call site.
- A command over 120 s is moved to the background by the harness. Do not start
  a second Agda on the same files while it runs.
- `universal-property-sequential-colimit` lives in `UUω`, so `tr` does not
  apply to it. Transport it with a function defined by a `refl` clause.
- `--lossy-unification` often turns a check of minutes into seconds when a
  file applies lemmas with many implicit cocones and diagrams. Try it as soon
  as one check is slow.
- `agda … | tail` shows nothing until Agda exits. To find a slow declaration,
  truncate a copy of the file and replace proof terms by holes.
- Decisions `is-decidable (x ＝ y)` are handled by a helper function taking the
  decision as an argument; lemmas about it match on the decision, never on
  `p : y ＝ y`. Transport along `p` and use that the remaining data is a
  proposition.
- New modules must be added, in alphabetical order, to the namespace file (e.g.
  `src/synthetic-homotopy-theory.lagda.md`), and new citations to
  `references.bib`.
- `scripts/remove_unused_imports_fast.py` and `scripts/fix_imports.py` (run
  from `agda-unimath/` with file arguments) clean up the imports of new
  modules. Use the first rather than `remove_unused_imports.py`, which
  re-checks the file once per import.
- A lemma placed in an anonymous module inherits all its implicit parameters;
  if it does not mention one of them, every use leaves an unsolved meta. Keep
  such lemmas outside the module.
- To compare pointed maps out of an `n`-connected type into an
  `(n+1)`-truncated type, compare their maps on `(n+1)`-fold loops
  (`eq-pointed-map-htpy-map-Ω-pointed-map-iterated-loop-space'`). State
  functoriality of iterated looping as identifications of pointed maps
  (`eq-pointed-htpy` once), so that the induction is a single `ap`.
- Two pointed maps with homotopic underlying maps have the same action on
  loops when loops of the codomain commute
  (`htpy-map-Ω-htpy-commutative-concat`). Use it for naturality of maps on
  loop spaces of function types; no pointed homotopy is needed.
- To compute a map defined through the inverse of an equivalence `e`, prove
  the equation after applying `e` and transpose with
  `map-eq-transpose-equiv` or `map-eq-transpose-equiv-inv`.
- `map-Ω (F , refl)` is `ap F` by definition. Statements quantified over a
  pointed map `φ` reduce to this by matching `φ` with `(φ , refl)`; the
  codomain must then be a variable pointed type.
- `preserves-mul-map-Ω f` takes the two loops as implicit arguments; give them
  when it is used under `ap-binary`.
- `pr1` leaves the type family of its domain unsolved in
  `map-product h id`; write `id {A = …}`.
- Before naming a new definition, search the library for the name
  (`grep -rn "^ *name :" src`): it may already exist with the same meaning.

- `coherence-square-maps top left right bottom` is `bottom ∘ left ~ right ∘ top`.
  In `comp-cocone-hom-span f g f' g' i j k`, the squares are therefore
  `i ∘ f' ~ f ∘ k` and `g ∘ k ~ j ∘ g'`.
- An equivalence of spans of tori is checked loop by loop: compare the two
  sides of each square by `htpy-Eq-pair-of-loops-map-torus` in a 1-type, and
  correct a pair of loops with `transposed-shear-torus`. Sums of closed
  integers in `power-int-Ω` compute, so `power-int-add-Ω` needs no further
  rewriting.
- Statements about set truncations: prove the statement for representatives
  with constructed data, then descend. Give every map a `compute-…` lemma on
  `unit-trunc-Set`; pass `{B = λ _ → …}` to
  `apply-twice-dependent-universal-property-trunc-Set'`. For mere existence,
  put the construction of the witness in a separate lemma taking the
  untruncated identification and apply `map-trunc-Prop` to
  `apply-effectiveness-unit-trunc-Set`; building the witness inside the
  eliminator made the check run for more than 25 minutes.
- When heads differ, the conversion check reduces both sides fully. A wrapper
  applied to canonical arguments such as `zero-Ab` of a cohomology group can
  then run for minutes. Make the wrapper `opaque`, with a `compute-… = refl`
  lemma in the same `opaque` block, and rewrite along that lemma. `abstract`
  does not help inside other `abstract` blocks of the same file.
- Build an element of a Σ-type whose last component has a large dependent type
  with a `where`-helper defined by copatterns (`pr1 (H w α) = …`), not with
  `( a , b , proof)`. Give wrappers curried arguments instead of matching on
  nested tuples.
- Linear algebra over an arbitrary abelian group: state the maps as tuples of
  integer linear expressions
  (`group-theory.integer-linear-expressions-abelian-groups`), compute the
  matrices outside Agda, and certify each matrix identity by a coefficient
  identity that holds by `refl`.
- A type that lives in a higher universe than its expected type (for example
  an Eilenberg–Mac Lane space of `A : Ab l`, which lies in `UU (lsuc l)`) can
  make Agda run without a verdict instead of reporting a level error. State
  Σ-types and module parameters over such types with explicit levels.
- Do not bind large terms with `let` in a module telescope, and do not leave
  large arguments as `_`. Prove the statement for variables with hypotheses,
  then instantiate it in a short lemma.
- `λ where` with a tuple pattern under `apply-universal-property-trunc-Prop`
  with the proposition given as `trunc-Prop _` ran for more than 9 minutes;
  a typed `where`-helper passed to `map-trunc-Prop` checks in seconds.
- Generate repetitive proof text with a script that substitutes placeholders
  such as `«E»`; Python f-strings clash with Agda braces. Substitute only
  single-line text, and wrap long lines afterwards.
- Read off a natural transformation between powers of `H¹(𝕊¹ ; G)` from one
  coefficient group: every element is the image of the generator of `ℤ` (or
  of `ℤ/2` if it has order two) under a homomorphism, so naturality in `G`
  reduces the general case to integer multiples of the generator.
- To move a property of loops across `Ω ║Z║ₖ₊₁ ≃ ║Ω Z║ₖ`, use that
  `map-effectiveness-trunc` sends `unit-trunc p` to `ap unit-trunc p`
  (`foundation/action-on-identifications-units-of-truncations`) and prove the
  square by truncation induction; `map-Ω (unit-trunc , refl)` is
  `ap unit-trunc`.
- A statement "merely P" about a map into a truncation `║W║ₖ` at an arbitrary
  point reduces to points `unit-trunc w` by
  `function-dependent-universal-property-trunc` into
  `truncated-type-Prop k (function-Prop … (trunc-Prop …))`.
- Obstruction theory without Postnikov towers: prove "every map from `X` into
  a `k`-truncated type of a class closed under truncations and fibers is
  merely null-homotopic" by induction on `k`, through the fiber of
  `unit-trunc`, which is an Eilenberg–Mac Lane space.
- An induction over `k < n` with hypotheses indexed by `leq-ℕ (succ-ℕ k) n`
  needs only `preserves-leq-succ-ℕ` and `refl-leq-ℕ`; the instances for a
  numeral `n` are clauses for `k = 0, …, n − 1`.
- "Two extensions with the same restriction agree" and "every map extends" are
  both read off from one statement: restriction is an equivalence on a standard
  pullback of mapping types. Obtain it by pasting with the square
  `cone-pullback-hom f g` of `is-orthogonal-pullback-condition`; orthogonality
  to `g` follows from locality of domain and codomain and passes to base
  changes of `g` (`is-orthogonal-pullback-condition-right-base-change`).
- A type family over `X` whose composite into `║UU║₁` is constant lifts to the
  simply connected cover of the universe; if maps from `X` into that cover are
  constant, the family is constant and sections reduce to maps
  (`is-equiv-ev-point-lift-simply-connected-cover-universe`).
- `htpy-eq` is in `foundation.function-extensionality-axiom`, `_·r_` in
  `foundation.whiskering-homotopies-composition`, `is-equiv-is-contr` in
  `foundation.equivalences-contractible-types`.

