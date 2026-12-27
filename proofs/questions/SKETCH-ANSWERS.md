# Answers to the sketch questions

**Author:** Astra-6.3

These are paper proofs for [Appendix B](../DifferenceArgument.md#appendix-b-constructing-the-families-of-step-2).
I use the circle, pushouts, truncations, function extensionality and univalence
as in [the HoTT Book](https://homotopytypetheory.org/book/). Products of paths
are read from left to right. All images and assertions of surjectivity use
mere existence. The calculations below need neither choice nor resizing.

## A1. Simple connectedness of $E=R\sqcup_A C$

**Yes, prove the evaluation statement for every 1-type.** It suffices to
retain one extra homotopy from the construction of $\theta$. Write
$i_3^A,i_3^C$ for the inclusions of the third filling circles. Keep

$$
p\,i_3^A\simeq i_3^C.
\tag{1}
$$

An unpointed homotopy suffices. The bundle construction in A2 gives
$q\,i_3^A\simeq\mathrm{const}$.

### Why (1) survives the changes of coordinates

In the five-torus pushout let $i_{C_0}$ denote the core over the fixed
sheet $0$ of the third permutation. Its projection is the degree-one
cover of the third core of $C$. Choose the positive circle coordinate
on it. In the two cancellations, only the cores $A_0,B_0$ are removed.
The equivalences on the remaining pushouts use the identity on each
remaining right vertex. In Step 4 the reordering is $(C_1,A_2,C_0)$,
the graph changes act on the left vertex, and the torus shears act on the
overlaps. Thus $\theta i_3^A\simeq i_{C_0}$.

For a precise way to retain this homotopy, carry the inclusion of the
distinguished right vertex through each move. For a map of spans use the
right inclusion computation of the induced pushout map. For pasting use
the outer right inclusion, attaching the distinguished circle last.
If an equivalence $e$ runs backwards, turn $e i\simeq i'$ into
$e^{-1}i'\simeq i$ by its inverse law. This also applies to the equivalence
between successive and simultaneous fillings. Composing gives (1).
Lines 824–826 concern the calculation in degree three only.

### Presentations and maps

Use $X,Y,Z$ for the positive core generators of $C$, $x,y,z$ for those
of $A$, and $h$ for the regular circle in either presentation. Use the
glue paths at the torus base points to bring all cores to the graph point.
The presentations are

$$
\begin{aligned}
\pi_1 R&=\langle t\mid t^2=1\rangle,\\
\pi_1 C&=\langle X,Y,Z,h\mid X^2=Y^3=Z^4=XYZ=h\rangle,\\
\pi_1 A&=\langle x,y,z,h\mid x^2=y^2=z^4=xyz=h\rangle\\
       &\cong\langle j,r\mid jrj^{-1}=r^{-1},\ j^2=r^4\rangle .
\end{aligned}
$$

Indeed, for maps into a pointed 1-type the first two rows of the filling
data identify the graph loops with the first two cores. The last row gives
$(XY)^{-1}=Z^{-3}$ and $h=Z^4$, hence $XYZ=h$. The commutations with
$h$ follow from the power relations. The same proof works for $A$.
The change in B4 gives $x=j$, $y=jr^{-1}$, $z=r$, $h=j^2$.
Thus the fiber generator is the third core $z$, while the regular
circle is $z^4$.

Here are the based formulas with the tree $a_0,b'_0$, root $0$, and the
sign convention in B below. Put $s=YXY^{-1}$. Then

$$
\begin{array}{c|cccc}
 &x=j&y&z=r&h\\ \hline
 q_*&t&t&1&1\\
 p_*& Z^{-1}s&s&Z&h .
\end{array}
$$

To check the second row, take tree paths from the root to the starting
sheets and return along inverse tree paths. The surviving letters
$u=\xi_3,v=\xi_4$ project to $YXY^{-1}$ and $Y^2X^{-1}$.
The latter equals $Y^{-1}X=Z$ since $X^2=Y^3=XYZ$.
Both cancellations preserve $u,v,h$. The final graph generators in the
old coordinates are $v^{-1}u^{-1}h,u$, by the inverse of the shear in B.
Now $s^2=h$, giving the displayed images of $x,y$. Also
$z=(xy)^{-1}h$ projects to $Z$. Different base point paths can conjugate
the formulas. The proof using (1) avoids making those choices.

### Contract the pointed mapping type

Fix a 1-type $D$ and $d:D$. Point $E$ at the image of a point of $A$
on the $R$ side. A pointed map out of $E$ is equivalently pointed maps
$f:R\to_*D$, $g:C\to_*D$ and a pointed homotopy $fq\simeq_*gp$.
Indeed the value of the gluing homotopy at the chosen point supplies the
pointing on $g$. Introducing that pointing with its defining equation
adds a contractible singleton.

For a connected source and a 1-type target the pointed mapping type is
a set. Two pointed homotopies agree at the point and hence everywhere,
since equality of their values is a proposition. All three sources here
are connected by their pushout descriptions. The loop presentations above
compute the pointed mapping types directly. For each filling, eliminate
the value at the core point against the path given by the gluing homotopy
there. The remaining pointed torus homotopy amounts to equality on its
two loops, with propositional commutation conditions. This derives the
presentations without a group presentation theorem. To read them as
group universal properties one can take $D$ to be the type of torsors
of a group as in A3.

Restrict the compatibility to the third core. By (1) the image of $Z$
is trivial, since a conjugate of the identity is the identity. In the
loop group of $D$ we now have

$$
X^2=XY,\qquad X=Y,\qquad Y^2=Y^3,\qquad Y=1.
$$

Thus $g$ is pointed constant. Compatibility on $j$ gives $f_*(t)=1$,
so $f$ is pointed constant too. The compatibility proof is a proposition.
This contracts the fiber of evaluation at $d$ and is also the calculation
showing the amalgam is trivial. Take $D=\|E\|_1$ and apply the result to
the truncation map. Truncation induction extends its constancy to a
contraction of $\|E\|_1$. This replaces the use of van Kampen in B6–B7.

## A2. The gluing for the circle bundle

Write $R=S^1\sqcup_{S^1}\mathbf 1$ with left leg $d_2(u)=2u$.
On the left take the family **of pointed circles** $D$ with monodromy
pointed inversion $I$. Circle recursion into pointed types gives both
the family and its zero section. On the cap take $S^1$. Write $K$ for
the total space on the left, $j$ for the section loop and $r$ for the
positive fiber loop. Circle flattening identifies this description with
the inversion mapping torus, including those loops.

First construct pointed charts $\tau_u:S^1\simeq_* D(2u)$.
At zero take the identity in the chosen fiber coordinate. The dependent
circle eliminator asks for the return of this chart after transport.
Transport postcomposes it with $I^2$. Use $I^2=_{\!*}\mathrm{id}$,
which follows by comparing the generating loops as pointed maps to
the circle. This choice keeps the zero section fixed along the entire
attaching circle. In particular it rules out an unnoticed winding of
the origin.

Now glue from the left fiber to the cap by the **unpointed** equivalence

$$
\gamma_u(v)=4u+\tau_u^{-1}(v).
$$

Translation is an equivalence. Univalence and pushout recursion define
the family on $R$. In the flattening lemma use the overlap coordinate
$(u,t)\mapsto(u,\tau_u(t))$. The two legs are

$$
(u,t)\longmapsto (2u,\tau_u(t))\in K,\qquad
(u,t)\longmapsto 4u+t\in S^1 .
$$

On $t=0$ the left map is the zero section after $d_2$, so its first loop
is $j^2$. On $u=0$ it is the fiber inclusion, giving $r$. The pointed
charts give the same base point comparison on both axes. Since $K$ is a
1-type (a family of 1-types over a 1-type), these data identify the left
map with the one in B4. The right map is $[4,1]$ by the inverse law of
the chart. The integer $4$ is prescribed by the B4 shear of $[-3,4]$.
It appears exactly once, in $\gamma$.

Compose the resulting equivalence from $A$ to the total space with the
projection to obtain $q$. Keep the comparisons on $K$ and on the cap
circle. They give $q_*(j)=t$, $q_*(r)=1$ and the constant restriction
on the third core. The pushout square identifies the two positive fiber
generators after transport along its base point glue. This is the
degree-two cofiber version of [Yang, §2.3, (9)–(10)](https://github.com/wxkj99/s3-delooping/blob/c4ccb444a1ad64c5da33dfc77bd44dc16941a978/docs/s3-delooping-paper.pdf).

## A3. Coefficient spaces and maps for H1

**Porting reference.** Coq-HoTT, already listed in [AGENTS.md](AGENTS.md),
formalizes all four facts in upstream
[`Homotopy/EMSpace.v`](https://github.com/HoTT/Coq-HoTT/blob/master/theories/Homotopy/EMSpace.v).
Use upstream `master` for the mapping theorem and functoriality, which
are missing from the local checkout at `a1cb9c7c`.

| Fact | Coq-HoTT declaration |
|---|---|
| Construction and top homotopy group | `EilenbergMacLane`, `equiv_g_pi_n_em` |
| Looping and naturality in the coefficients | `pequiv_loops_em_em`, `em_fmap_loops_natural` |
| Pointed mapping theorem (2) and its specialization to EM spaces | `equiv_fmap_pi_pmap`, `equiv_em_fmap` |
| Recognition | `pequiv_em_connected_truncated` |

**Use the pointed mapping theorem first, then choose models for the
coefficient spaces.** This lets the cohomology calculation apply directly
to the actual truncated covers in part 6. It also supplies the coefficient
maps in parts 4 and 5. The following is a specialization of
[Wärn, Lemma 9, Corollaries 11–12 and §4.1](https://arxiv.org/pdf/2301.03685).

### The mapping theorem

Say $X$ has degree $n\ge1$ if it is pointed, $(n-1)$-connected and
$n$-truncated. For such $X$ and any pointed $n$-type $Y$, prove that
iterated looping gives an equivalence

$$
(X\to_*Y)\simeq
\operatorname{Hom}_{\rm Grp}(\Omega^n X,\Omega^n Y).
\tag{2}
$$

Here the iterated loop types are already sets. A useful elementary bound
is that pointed maps from a $(k-1)$-connected type to a $k$-type form a
set, including $k=0$. Indeed, equality between two pointed homotopies
is a section of a family of $(k-2)$-types with prescribed value at
the point. Such sections are contractible by connected elimination
along the point inclusion, which is $(k-2)$-connected.

For the induction step, fix $\alpha:\Omega X\to_*\Omega Y$. Write $*$ for
the respective base points. For $a:X$ consider

$$
P(a)=\sum_{b:Y}\sum_{h:(a=*)\to(b=*)}
      \prod_{p:a=*}\bigl(\alpha=D(h,p)\bigr),\qquad
D(h,p)(q)=h(p)^{-1}h(pq).
$$

Use the unit and inverse paths to point $D(h,p)$, and take equality of
**pointed** maps. The fiber of looping at $\alpha$ is equivalent to
$\prod_a P(a)$. To see this, collect the $b$'s into $F:X\to Y$.
Path induction on $(a,p)$ identifies the family of $h$'s with a single
path $e:F(*)=*$, with inverse $h_a(p)=\mathrm{ap}_F(p)e$.
The last family of equations reduces by the same induction to
$\alpha=\Omega(F,e)$. Indeed $D(h_*,1)$ sends $q$ to
$e^{-1}\mathrm{ap}_F(q)e$ up to the unit laws.

For this comparison and the next one, equality of underlying maps
into a loop space suffices for equality of pointed maps. Given a
homotopy $H:f\sim g$, write $c:f(*)=g(*)$ for the path prescribed
by the pointings. Move $H(*)^{-1}c$ to a loop $b$ at the identity
using the pointing $g(*)=1$. At $x$, append to $H(x)$ the action
of left multiplication by $g(x)$ on $b$, changing endpoints along
the right unit path. At the point the appended path is $H(*)^{-1}c$.
This last calculation is path induction on $y=1$ for a variable loop
$y$ and a self-path of $y$, using that left multiplication by $1$
is the identity and the right unit path at $1$ is reflexivity.

At $a=*$, insert the singleton of $e:b=*$ with $h(1)=e$ and eliminate
$b$ against $e$, retaining $h$ as a pointed map on loops.
The equation at $1$ says $\alpha=h$ by the unit laws.
All these equations are propositions by the bound above applied to
$\Omega X,\Omega Y$. Thus $P(*)$ is a proposition equivalent to

$$
\prod_{p:\Omega X} \bigl(\alpha=D(\alpha,p)\bigr).
$$

In detail, the equation at $1$ puts $h$ in a singleton, and the remaining
condition on that singleton is propositional. For $n\ge2$ it holds at
$1$ and hence everywhere by connectedness of $\Omega X$. For $n=1$
it says precisely $\alpha(pq)=\alpha(p)\alpha(q)$, since $\Omega Y$
is a set. Connectedness of $X$ extends propositionality of $P$ from the
point to all $a$, and then any inhabitant at the point gives a section
by mere paths. Thus looping is an equivalence for $n\ge2$ and in degree
one it identifies the maps with homomorphisms. Iteration proves (2).

### Operations, recognition and construction

For degree $n$ types with abelian top group, (2) on finite products
realizes addition, zero and negation as pointed maps. All group laws
hold as pointed homotopies by applying (2) to the two sides. In particular
translations are equivalences. Likewise every coefficient homomorphism
has a unique pointed realization with the specified action. Identity,
composition, compatibility with addition and compatibility with looping
follow by comparing top loop maps. An isomorphism gives an equivalence
by realizing its inverse. This proves recognition as soon as a model
exists. In degree one the abelian hypothesis is needed for addition.
Use the resulting operations pointwise before taking set truncation.

For part 6, apply (2) to each actual $k$-truncation of the current
$(k-1)$-connected cover. Its $k$-fold loops are the set truncation
of the original $k$-fold loops. Indeed each earlier cover was the
fiber of a map to a type of truncation level below $k$, whose $k$-fold
loops are contractible. The identity on this group realizes the desired
pointed equivalence to $K(\pi_k Z,k)$.

Here is a construction that uses only ordinary type formers and
univalence.

1. Take $K(G,0)=G$ and $K(G,1)$ to be the type of sets with a left
   $G$-action merely equivariantly equivalent to the regular action,
   pointed by that action. By univalence a path is an equivariant
   equivalence (transport the action along the underlying equivalence,
   then use function extensionality). These form a set, and the mere
   equivalence gives connectedness. Regular equivariant automorphisms
   are right multiplications, determined by the image of $1$. With our
   path convention their group is $G$.
2. Given $X=K(G,n)$ for $n\ge1$, form the type $T$ of $(n-1)$-connected
   $n$-types $Y$ with a family of group isomorphisms
   $m_y:G\cong\Omega^n(Y,y)$ for all $y:Y$. Point it by $X$ with its
   marking transported to each $x$ by translation by $x$, using the
   right unit path to point the translation. At zero the marking is the
   original one by the pointed left unit law.
3. By univalence paths from the marked $X$ to a marked $Y$ are
   equivalences respecting these markings. Evaluation at zero maps
   this path type to $Y$. Its fiber at $y$ is the type of pointed
   equivalences carrying the marking at zero to $m_y$. Indeed agreement
   at zero suffices for agreement everywhere, since each condition is
   an equality in a set and $X$ is connected. This fiber is contractible
   by (2) applied to the prescribed isomorphism. Hence the path type
   is equivalent to $Y$. As $Y$ is merely inhabited, $T$ is connected.
   Taking $Y=X$ gives $\Omega T\simeq_*X$, so $T$ is $n$-connected
   and $(n+1)$-truncated. This supplies the next model.

For a uniform universe in positive degrees, keep the torsor model in
the successor universe of $G$ and use
$K(G,n+1)=\|\Sigma X\|_{n+1}$, with $\Sigma$ denoting suspension.
The larger $T$ in step 2 is only an auxiliary proof of the loop formula.
Indeed the map $\|\Sigma X\|_{n+1}\to_*T$ adjoint to
$X\simeq_*\Omega T$ induces equivalences on pointed maps into every
$(n+1)$-type $B$. Under suspension adjunction and truncation this is
exactly looping $(T\to_*B)\to(\Omega T\to_*\Omega B)$ followed by
precomposition with $X\simeq_*\Omega T$. The looping step above applies
since $n+1\ge2$. Test with the two endpoints to get the inverse laws.
This keeps the recursion at one level. State (2) with independent source
and target universes, so the same proof compares these models with the
truncations in part 6. No identification of universes is required.

### Doubling and the change of coefficients

Put $L=K(\mathbb Z,2)$ and $F=\mathrm{fib}_0(2:L\to L)$.
It is connected. For $(x,p):F$ merely bring $x$ to zero using
connectedness of $L$, then merely bring the resulting loop to reflexivity
using connectedness of $\Omega L$. Looping the fiber gives
$\Omega F\simeq\mathrm{fib}_0(2:\Omega L\to\Omega L)$.
The latter is a set since doubling is injective on
$\Omega^2L=\mathbb Z$. Explicitly, two paths in this fiber with the
same endpoints project to paths whose doubles agree, so they agree
by injectivity on loops, and the remaining proofs are propositions.

The boundary $\mathbb Z\to\Omega F$ sends a double loop to the
corresponding point over zero in that fiber. It is a homomorphism
because it loops $\Omega L\to F$, $p\mapsto(0,p)$.
It is surjective by connectedness of $\Omega L$. Two such points
agree exactly when their labels differ by $2k$, by the path rule
for the fiber. Thus $\Omega F\cong\mathbb Z/2$, and (2) gives
$F\simeq_*K(\mathbb Z/2,1)$.

For $X=R,A,C$, projection from $F$ induces a natural pointed bijection
$\beta_X:H^1(X;\mathbb Z/2)\to H^2(X;\mathbb Z)$.
Indeed a lift of $f:X\to L$ is a path $2f=0$. Such a path merely
exists by the table in part 4. Any two choices differ by a loop at
zero in $X\to L$, whose component lies in $H^1(X;\mathbb Z)=0$.
This proves injectivity too, by first transporting along a mere equality
of the projected representatives. All these eliminations have
propositional goals.

Even this pointed bijection suffices. If $q^*u=p^*v$ integrally,
apply the inverse bijections and use naturality to get the degree-one
equality modulo two. Its kernel is zero by A1. So integral $d_2$ is
injective and hence bijective between two four-element sets. This avoids
a separate additivity proof for $\beta$. For both $d_1$ and $d_2$,
fix the same integer row and column operations for every coefficient
group in part 4. All maps then commute with coefficient homomorphisms
by (2) and the gluing calculation in A6. Apply $1\mapsto g$ from
$\mathbb Z/2$ for $2g=0$, or from $\mathbb Z$ for $[g]\in G/2G$,
to recover the two columns as in part 5. Use quotient induction for
the latter equality. The binary inverse matrix acts on any group
killed by two.

## A4. Vanishing of $\pi_2 A$

**Use the Hopf map from B2 and two calculations with fibers.** This
adds B2 to the dependencies of this route to B7. It avoids developing
a general long exact sequence. Work at the fiber point of the bundle
in A2. All assertions of vanishing transfer to any point by connectedness
and propositional elimination.

For a pointed map $P:M\to B$ with fiber $F$ and inclusion $i:F\to M$,
write $\partial:\Omega B\to F$ for $p\mapsto(m_0,p)$ in fiber coordinates,
taking the pointing of $P$ to be reflexive by path induction. Then

$$
\Omega M\simeq\mathrm{fib}_*(\partial),\qquad
\Omega^2 M\simeq\mathrm{fib}_*(\Omega\partial),\qquad
\Omega B\simeq\mathrm{fib}_*(i).
$$

For the first equivalence a path $(m_0,p)=(m_0,1)$ is a loop $a$ in
$M$ with $\mathrm{ap}_P(a)=p$. Sum over $p$. The second follows by
looping a fiber, and the third by eliminating the path $m=m_0$.
In the third equivalence the projection to $F$ is $\partial$.
Consequently a loop $b:\Omega F$ equipped with $\Omega i(b)=1$
gives a preimage under $\Omega\partial$, by looping the third
equivalence. These are equivalences of pointed types with the indicated
maps, prior to taking components.

1. Apply this to $S^3\to S^2$ with $F\simeq_* S^1$. The homomorphism
   on components induced by $\Omega\partial:\Omega^2S^2\to\mathbb Z$
   is surjective since $\Omega S^3$ is connected. Its kernel is zero
   since the fiber at zero is $\Omega^2S^3$, connected by
   2-connectedness of $S^3$. Here the target is a set, so a class
   mapping to zero merely has a representative in the actual fiber.
   This proves $\pi_2 S^2\cong\mathbb Z$.
2. A set-fibered map induces an embedding on path types. Indeed the
   fiber of its action on paths over a given path is an identity type
   in a fiber. Thus $\Omega c$ is an embedding and $\Omega^2c$ is an
   equivalence. This gives $\pi_2 R\cong\mathbb Z$ at the image point.
   To use it at another point it suffices to have this isomorphism
   merely, since injectivity below is a proposition and $R$ is connected.
3. Apply the same fiber calculations to $q$. Here $i$ is the actual
   inclusion of the circle fiber. Using the cap coordinate, the pushout
   square gives $j^2=r^4$ and identifies $r$ with the image of the
   positive generator. Conjugate by $j$ and use inversion to get
   $r^4=r^{-4}$. Hence $r^8=1$ **as a path of loops**, already by
   the square and the inversion relation. A relation in $\pi_1$ would
   also suffice under mere existence. Therefore $8$ belongs to the
   image of $\pi_2 R\to\mathbb Z$ induced by $\Omega\partial$.
   After choosing the mere isomorphism in step 2 inside the proof of
   injectivity, this homomorphism is multiplication by a nonzero integer
   and hence injective.
4. Its kernel identifies with $\pi_2 A$.
   For any $f:U\to S$ with $S$ a set, the set truncation of
   $\mathrm{fib}_s(f)$ is the fiber of $\|U\|_0\to S$ at $s$.
   The inverse sends $(|u|,e)$ to $|(u,e)|$ by dependent truncation
   elimination, and both laws follow by induction. Apply this to
   $\Omega\partial$ and the second fiber equivalence.

For B8 the comparison $\|A\|_2\to\|A\|_1$ is now an equivalence.
Indeed double loops in $\|A\|_2$ are set truncations of double loops
in $A$, hence contractible at every point. By path induction this
makes the path types sets, so the 2-truncation is already a 1-type.

## A5. The double cover

**Yes. Any $c:S^2\to R$ with set fibers suffices for B3 and A4.**
No compatibility between its coordinates and those of $q$ is used.
The principal bundle plan in [PROGRESS.md](PROGRESS.md) gives the
stronger two-sheeted statement.

In the notation there, transport on $D_c(t)=(\mathrm{Fin}\,2=\kappa(t))$
postcomposes by the swap. At the base point the two automorphisms of
$\mathrm{Fin}\,2$ are interchanged. A free map from the total circle
cover to $Z$ is two points with paths in both directions. Eliminating
the second point against the first path leaves one point with one loop.
The concatenation projects to two positive turns. This gives the
degree-two chart with its projection homotopy. Over the resulting
cofiber use the seam $p'\mapsto p'p^{-1}$ at $(t,p)$, with cap fiber
$(\mathrm{Fin}\,2=\mathrm{Fin}\,2)$ in the type of two-element sets.
In the flattened span the coordinate
change $((t,p),p')\mapsto((t,p'),p'p^{-1})$ has inverse recovering
$p=g^{-1}p'$ from $g=p'p^{-1}$. Both legs become projections, so
the total space is $S^1*\mathrm{Fin}\,2\simeq S^2$. The family has
two-element fibers by pushout induction into that proposition.

## A6. Naturality in degree three

**Yes. Compute the target of the pullback in the five-torus presentation.**
Write $\widetilde C=\sum_{c:C}Q(c)$ and $P:\widetilde C\to C$.
Then $p^*=\theta^*P^*$. The first factor $\theta^*$ is an isomorphism.
There is no need to identify its sign relative to the three-torus
coordinates for $A$.

### The connecting map and its naturality

For a pushout $M=L\sqcup_S N$ and $K=K(G,k)$, represent a map to $K$
by $(a,b,H)$ with $H:a f\sim b g$ oriented from left to right.
Define $\delta_M$ by sending $w:S\to\Omega K$ to $(0,0,w)$ and taking
components. This description gives the needed exact sequence directly.

- A pair of classes lies in the kernel of the difference precisely
  when there merely is a gluing homotopy.
- A class restricting to zero on both vertices can merely be transported
  along paths from its two restrictions to zero. What remains is a loop
  on the overlap.
- An identification of $(0,0,w)$ with $(0,0,1)$ is a pair of loops
  $\alpha,\beta$ at the two zero maps satisfying
  $(\alpha f)^{-1}w(\beta g)=1$, by transport in the gluing equation.
  Thus the kernel of $\delta_M$ is the image of the previous difference.

These statements descend to sets by truncation induction. Addition of
two glued zero maps applies the pointed addition on $K$ to the two glue
loops. On loops this is concatenation by interchange and the pointed
unit laws, so $\delta_M$ is additive. Postcomposition with a pointed
coefficient map applies its loop map to the glue, giving coefficient
naturality.

For a map of spans from the primed diagram to this one, let $s:S'\to S$
be the overlap map and $m:M'\to M$ the induced map. Retain the two
commuting homotopies and the computation of $m$ on glue. Precomposing
$(a,b,H)$ pastes the first commuting homotopy under $a$, the path
$H(s(-))$, and the other commuting homotopy under $b$ in reverse
(with both squares oriented toward the unprimed legs). For $a=b=0$
the outside paths are constant by path induction. Hence

$$
m^*\delta_M([w])=\delta_{M'}([w\circ s]).
$$

This works for any specified squares. When using flattening, take the
projection as a map of pushouts with this glue computation. In total
space coordinates the glue is a pair path over the original glue,
so applying the projection recovers that path. When changing charts,
compose the resulting maps of spans with their squares.

### The torus coordinate

Curry in the **second** variable. Evaluation at zero and the generating
loop identify $S^1\to K$ with $\sum_{x:K}(x=x)$. Trivialize this loop
family by applying translation by $-x$ and changing base point along
$-x+x=0$. Each fiber map is an equivalence. Normalize its value at zero
to the identity using the pointed unit law, or postcompose every fiber
map with the inverse of the one at zero. Thus for $k\ge1$ we obtain

$$
H^k(X\times S^1;G)\cong H^k(X;G)\times H^{k-1}(X;G).
$$

Precomposition by $l\times\mathrm{id}$ acts by $(l^*,l^*)$, since the
whole free-loop comparison is applied pointwise on $X$. For additivity
and coefficient naturality, compare the fiber maps for a pointed map
$K\to K'$ between degree $k$ types. In the trivializations they give
a function $K\to(\Omega K\to\Omega K')$. Its target is a $(k-1)$-type,
so it is constant at its value at zero, namely the loop map. Apply this
also to addition with source $K\times K$ and the product trivialization.
This proves the claimed group splitting. Only maps preserving the second
circle in this way are needed for the covering calculation.

For $k=2$ and $X=S^1$ the first summand vanishes and the second is
$G$, by the circle universal property. A degree-$\ell$ map on $X$
acts by multiplication by $\ell$ on this last group. In the order
$(A_0,A_2,B_0,C_0,C_1)$ the full overlap pullback is therefore

$$
(a,b,c)\longmapsto(2a,a,3b,c,2c).
$$

In particular the zero coordinates are equal to zero in cohomology.
Judgmental equality of chart formulas is unnecessary. At the map level
one may take constant representatives on the two zero components.

The two degree-two restriction matrices in the sketch have images
equal to the kernels of summation. For the five rows, a tuple
$(t_1,\ldots,t_5)$ of sum zero has preimage
$(t_1,-t_4,t_2,t_3+t_4)$ under the displayed matrix at line 1060.
The vertex groups in degree three vanish, so the connecting maps
identify both cokernels with degree-three cohomology. It follows that

$$
P^*\delta_C(0,g,0)=\delta_{\widetilde C}(0,0,3g,0,0).
$$

With the five-torus coordinate transported along $\theta$ this is
exactly the formula for $p^*$. Thus $d_3=-p^*$ is invertible whenever
multiplication by three on $G$ is invertible.

## B. Two coordinate choices

- **Lines 800–803.** Use $(w,t)\mapsto(w,t-\chi(w))$ from the old
  vertex to the new one, with $\chi(U)=1,\chi(V)=0$ on generators.
  The windings are $(-1,0,1)$. Applying $s-dk$ to the rows
  $[-1,2],[1,2],[1,4]$ gives $[1,2],[1,2],[-3,4]$. The inverse
  coordinate change has a plus sign. Thus the new generators expressed
  in old coordinates are $Uh,V$, as used in A1 and in
  [Yang, Theorem 2.3, case O](https://github.com/wxkj99/s3-delooping/blob/c4ccb444a1ad64c5da33dfc77bd44dc16941a978/docs/s3-delooping-paper.pdf).
- **Lines 716–727.** Choose the identity permutation at the torus
  base point in the given sheet labels, using univalence. The two
  monodromy equalities are exactly its naturality squares. For a
  1-type target these squares are propositions. They suffice by circle
  induction twice, and the homotopy with that prescribed value is
  unique by connectedness of the torus. Leaving the value free can
  introduce nonidentity permutations centralizing both monodromies.
