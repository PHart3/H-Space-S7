# An associative multiplication on $S^3$ in seven steps

**Author:** Astra-6.3

**Goal.** Put $F\coloneqq S^3$ with base point $e:F$.
We seek a multiplication with unit $e$ and a term of
$\prod_{x,y,z:F}((xy)z=x(yz))$.
First construct $D:F\times F\to F$ satisfying

$$
D(e,y)=y,\qquad D(x,x)=e,\qquad D(D(x,y),D(x,z))=D(y,z). \tag{*}
$$

We will then define $xy$ as the unique solution $w:F$ of $D(x,w)=y$.

## Step 1. Express $F$ as a pullback.

Call $Z$ $m$-local if $q\mapsto q^m$ is an equivalence on each
$z=z$ for $z:Z$. For every positive integer $m$, let $\deg_m:F\to F$ be the double
suspension $\Sigma^2(z\mapsto z^m)$ of the circle power map, taking $\deg_1\coloneqq\mathsf{id}_F$.
For $m\in\{3,2,6\}$, let $\eta_m:F\to T_m$ be the first inclusion into the sequential colimit
of $F\xrightarrow{\deg_m}F\xrightarrow{\deg_m}\cdots$.
To show that $T_m$ is $m$-local, we first compute its loop type.

### Why $\Omega(\deg_m)(q)=q^m$.

Let $\mu$ be the pointed unital Buchholtz–Rijke multiplication on $F$
(see [their paper](https://arxiv.org/abs/1610.01134) for the construction
of $\mu$). For $k\in\{1,3\}$, the operation induced by $\Omega^k\mu$ preserves 
loop concatenation in the two inputs jointly. Hence, writing it as $\star$
and the constant loop as $1$, interchange and the pointed unit laws give

$$
p\star q=(p\cdot1)\star(1\cdot q)
=(p\star1)\cdot(1\star q)=p\cdot q.
$$

Reversing the order of the two pairs also gives $q\cdot p$.

Under $(F\to_* F)\simeq(S^1\to_*\Omega^2 F)\simeq\Omega^3 F$,
precomposition by $\deg_m$ takes a loop to its $m$th power, since the
circle map sends the generating loop to its $m$th power. By naturality
in the target, pointwise multiplication by $\mu$ corresponds to $\star$.
Thus, applied to $\mathsf{id}_F$, both power operations agree. This gives
$\deg_m=P_m^\mu$ in the pointed mapping type, without truncation,
where $P_m^\mu$ uses a fixed parenthesization. Loop this identification
and apply the single-loop calculation. No associativity of $\mu$ is used.

### Why $T_m$ is $m$-local.

Looping commutes with sequential colimits
([Sojakova et al., Corollary 7.5](https://www.cs.cornell.edu/~ks858/papers/sequential_colimits_homotopy.pdf)). Thus the calculation
above gives the first equivalence below, where $P_k(q)\coloneqq q^k$.

$$
\begin{aligned}
\Omega T_m
&\simeq\operatorname{colim}\bigl(\Omega F\xrightarrow{P_m}\Omega F
\xrightarrow{P_m}\Omega F\xrightarrow{P_m}\cdots\bigr)\\
&\simeq\operatorname{colim}\bigl(\Omega F\xrightarrow{P_m}\Omega F
\xrightarrow{P_{m^2}}\Omega F\xrightarrow{P_{m^3}}\cdots\bigr).
\end{aligned}
$$

The second equivalence uses *cofinality*, which we assume without
proof. Restricting a sequence to strictly increasing, unbounded indices
preserves its colimit. Here the indices $0,1,3,6,10,\ldots$ group
$1,2,3,4,\ldots$ successive power maps into each new transition.
The second sequence is precisely the one in
[Christensen et al., Theorem 4.20](https://arxiv.org/abs/1807.04155)
for $X\coloneqq F$ and the constant sequence $S(n)\coloneqq m$.
Its colimit is $m$-local, so $P_m$ is an equivalence on $\Omega^2 T_m$.

Since all stages are simply connected, so is $T_m$ by
[Sojakova et al., Corollary 7.7(3)](https://www.cs.cornell.edu/~ks858/papers/sequential_colimits_homotopy.pdf). Thus $\Omega T_m$ is
connected. Hence $P_m$ on $\Omega T_m$ is an equivalence if its loop
map is. By interchange (spelled out in Step 3), that loop map is exactly
$P_m$ on $\Omega^2 T_m$. This proves $m$-locality of $T_m$.

### Form the pullback.

For $m$-local $Z$, precomposition with $\deg_m$ is an equivalence
on $F\to Z$ by suspension adjunction. Thus the colimit property gives
$(T_m\to Z)\simeq(F\to Z)$ by restriction along $\eta_m$.
Since $T_{6}$ is both $3$- and $2$-local, we obtain
$j_i:T_i\to T_{6}$ and $\alpha_i:j_i\circ\eta_i\sim\eta_{6}$
for $i\in\{3,2\}$. By arithmetic fracture (proved in Appendix A),

$$
F\simeq\sum_{u:T_3}\sum_{v:T_{2}}\bigl(j_3(u)=j_{2}(v)\bigr),
\qquad x\longmapsto
\bigl(\eta_3(x),\eta_{2}(x),\alpha_3(x)\cdot\alpha_{2}(x)^{-1}\bigr).
$$

## Step 2. Choose two families.

For $i\in\{2,3\}$ write $E_i\coloneqq\sum_{p:P_i}A_i(p)$.
Put $P_2\coloneqq\lVert \mathbb{RP}^2\rVert_{2}$ and let $A_2$ be the fibres of
$\mathbb{RP}^2\to P_2$, so $E_2\simeq\mathbb{RP}^2$.
Appendix B constructs a pushout $P_3$ with inclusion $\iota:P_2\to P_3$
and a family $A_3$ with $E_3$ simply connected. The restriction
equivalences $r_p:A_2(p)\simeq A_3(\iota p)$ give a map

$$
E_2\to E_3,\qquad (p,x)\longmapsto(\iota p,r_p(x)).
$$

Appendix B supplies $a_2:P_2$ and $f_2:F\simeq A_2(a_2)$.
Take $a_3\coloneqq\iota a_2$, $f_3\coloneqq r_{a_2}\circ f_2$ and
$b_i\coloneqq(a_i,f_i(e))$. Thus the map above takes $b_2$ to $b_3$.
Appendix B proves that evaluation $(E_i\to Z)\to Z$ at $b_i$ is an
equivalence for every $i$-local $Z$, including in larger universes.

## Step 3. Extend sections from the base point.

Fix $m\in\{2,3\}$, write $E\coloneqq E_m$, $b_0\coloneqq b_m$, and let
$B:E\to\mathcal{U}$ have $m$-local fibres. Put $Y\coloneqq B(b_0)$.
At index $2$ suppose also that $B$ is pulled back from a family on $E_3$.
We claim that

$$
\mathsf{ev}_{b_0}:\Bigl(\prod_{b:E}B(b)\Bigr)\longrightarrow Y,
\qquad s\longmapsto s(b_0)
$$

is an equivalence. We prove this by showing that $B$ is homotopic to the
constant family with value $Y$.

*Lift the family.* Consider the simply connected cover of $\mathcal{U}$ at $Y$,

$$
C\coloneqq\sum_{X:\mathcal{U}}\bigl(|X|_1=|Y|_1\bigr),
\qquad c_0\coloneqq(Y,\mathsf{refl}_{|Y|_1}).
$$

For $m=3$, the map $b\mapsto |B(b)|_1$ factors through the contractible
type $\lVert E\rVert_{1}$. At index $2$, it factors through $\lVert E_3\rVert_{1}$
by the pullback hypothesis. In either case we obtain
$h_b:|B(b)|_1=|Y|_1$, giving a lift $\widetilde B(b)\coloneqq (B(b),h_b)$ to $C$.

### Show that $C$ is $m$-local.

Since $C$ is connected, it suffices to check $P_m(q)\coloneqq q^m$
on $\Omega(C,c_0)$. This loop type is connected, so it suffices to
show that $\Omega P_m$ is an equivalence.

Write $r\coloneqq\mathsf{refl}_{c_0}$ and let $\alpha,\beta:r=r$.
Concatenation $\mu(p,q)\coloneqq p\cdot q$ of loops in $C$ induces
horizontal composition of double loops. The Eckmann–Hilton argument shows that this agrees with ordinary path
concatenation of double loops

$$
\mathsf{ap}_2(\mu,\alpha,\beta)
=\mathsf{ap}_{\mu(-,r)}(\alpha)\cdot\mathsf{ap}_{\mu(r,-)}(\beta)
=\alpha\cdot\beta.
$$

The first equality varies one input at a time. The second uses naturality of the
unit laws at $r$. Thus $\Omega P_2(\alpha)=\alpha\cdot\alpha$.
With the recursion $P_1\equiv\mathsf{id}$ and $P_{n+1}(q)\equiv P_n(q)\cdot q$ for $n\ge1$, the same calculation gives
$\Omega P_{n+1}(\alpha)=\Omega P_n(\alpha)\cdot\alpha$, hence
$\Omega P_m(\alpha)=\alpha^m$ by induction.

To check that this power map is an equivalence, use

$$
\Omega^2(C,c_0)\simeq\Omega^2(\mathcal{U},Y)
\simeq(\mathsf{idEquiv}_Y=\mathsf{idEquiv}_Y)
\simeq\prod_{y:Y}(y=y).
$$

The first equivalence holds because the base $\lVert \mathcal{U}\rVert_{1}$ has
contractible double loops. The others use univalence and function
extensionality.

A double loop thus gives a family $f$ assigning to each
$y:Y$ a loop $f(y):y=y$. Loop maps preserve concatenation, as does
evaluation at $y$. Thus $\alpha\mapsto\alpha^m$ corresponds to the map

$$
\Bigl(\prod_{y:Y}(y=y)\Bigr)\longrightarrow
\Bigl(\prod_{y:Y}(y=y)\Bigr),\qquad f\longmapsto\bigl(y\mapsto f(y)^m\bigr).
$$

For each $y:Y$, the map $p\mapsto p^m$ on $y=y$ has an inverse
$R_y$ by $m$-locality of $Y$. Hence the displayed map has inverse
$g\mapsto\bigl(y\mapsto R_y(g(y))\bigr)$. This proves that $C$ is $m$-local.

### First apply Step 2 to $C$.

Evaluation $(E\to C)\to C$ is an equivalence with right inverse
$\mathsf{const}$, hence $\mathsf{const}\circ\mathsf{ev}_{b_0}\sim\mathsf{id}$.
At $\widetilde B$ this gives $\widetilde B(b_0)=\widetilde B(b)$.
Reversing and taking first projections yields $B(b)=B(b_0)\equiv Y$.
Function extensionality now gives an identification
$p:B=(\lambda b.\,Y)$ of families.

### Then apply Step 2 to $Y$.

For any family $D:E\to\mathcal{U}$, let $Q(D)$ assert that
$s\mapsto s(b_0)$ from $\prod_{b:E}D(b)$ to $D(b_0)$ is an equivalence.
For the constant family, $Q(\lambda b.\,Y)$ says precisely that
$(E\to Y)\to Y$ given by $f\mapsto f(b_0)$ is an equivalence.
Step 2 proves this since $Y$ is $m$-local.
Transporting this proof along $p^{-1}$ gives $Q(B)$, as required.

## Step 4. Evaluate compatible pairs of sections.

For $n=0,1,2$ put

$$
S_i^n(Z)\coloneqq\prod_{(p,x):E_i}\bigl(A_i(p)^n\to Z\bigr),
\qquad \mathsf{ev}_i(s)(\vec y)\coloneqq s_{a_i}(f_i(e),f_i(\vec y)),
$$

where $f_i$ acts coordinatewise and $S_i^0(Z)\simeq(E_i\to Z)$.
Restriction $R:S_3^n(Z)\to S_2^n(Z)$ sends $t$ to
$(p,x,\vec y)\mapsto t_{\iota p}(r_p(x),r_p(\vec y))$.
Evaluation commutes with $R$ by the choice of $f_3$, and with
postcomposition, denoted by $*$. Put

$$
\mathcal S^n\coloneqq S_2^n(F)\times_{S_2^n(T_3)}S_3^n(T_3)
\qquad\text{along }(\eta_3)_*\text{ and }R.
$$

For compatible pairs $(s,t,h)$, where $h:(\eta_3)_*s=R(t)$, we claim
$(s,t,h)\mapsto\mathsf{ev}_2(s)$ is an equivalence $\mathcal S^n\simeq(F^n\to F)$.
Thus it suffices to compare the first sections at $b_2$.

*Proof.* Since $S_2^n(-)$ preserves pullbacks by function
extensionality, Step 1 expresses $S_2^n(F)$ as a pullback over
$S_2^n(T_6)$ with projections $(\eta_3)_*,(\eta_2)_*$.
Pasting with the defining pullback of $\mathcal S^n$ gives

$$
\mathcal S^n\simeq S_2^n(T_2)\times_{S_2^n(T_6)}S_3^n(T_3)
\qquad\text{along }(j_2)_*\text{ and }(j_3)_*\circ R.
$$

Step 3 applies to all three entries since function types into local targets
are local, $T_6$ is $2$-local and the families on $E_2$ pull back via $r_p$.
Thus evaluation gives an equivalence to

$$
(F^n\to T_2)\times_{(F^n\to T_6)}(F^n\to T_3)\simeq(F^n\to F).
$$

### Why is this map evaluation of the first section?

Fix $(s,t,h)$ and put $f\coloneqq\mathsf{ev}_2(s)$, $g\coloneqq\mathsf{ev}_3(t)$.
Evaluating the compatibility path gives
$\beta\coloneqq\mathsf{ap}_{\mathsf{ev}_2}(h):\eta_3\circ f=g$.
Compare two points of the last pullback, writing the $T_2$ coordinate first.

$$
\begin{array}{ll}
\text{Fracture applied to } f
& (\eta_2\circ f,\ \eta_3\circ f,\ p),\\
\text{Pasting followed by evaluation}
& (\eta_2\circ f,\ g,\ p\cdot\mathsf{ap}_{(j_3)_*}(\beta)).
\end{array}
$$

Indeed, $p$ runs from $j_2\circ\eta_2\circ f$ to $j_3\circ\eta_3\circ f$.
Pasting appends the image of $h$ under postcomposition by $j_3$.
After evaluation this is precisely the path from $j_3\circ\eta_3\circ f$
to $j_3\circ g$ induced by $\beta$.

The two triples are equal by path induction on $\beta$, varying $g$.
For reflexivity the last path is $p\cdot\mathsf{refl}=p$, and the first
two coordinates agree. Thus inverse fracture takes the second triple
to $f$, as claimed.

## Step 5. Construct the difference and prove the unit and diagonal laws.

By Step 4 at $n=1$, extend $\mathsf{id}_F$ to a pair $(d,t,h)$.
Thus for $p:P_2$ and $x,y:A_2(p)$ we have

$$
h_p(x,y):\eta_3(d_p(x,y))=t_{\iota p}(r_p(x),r_p(y)).
$$

Put $D(x,y)\coloneqq d_{a_2}(f_2(x),f_2(y))$ for $x,y:F$.
The prescribed value gives $D(e,y)=y$.
At $n=0$ the sections $d_p(x,x)$ and $t_p(x,x)$ on their respective
spaces form a pair by $h$ on the diagonal. Compare it with the constant
pair $(e,\eta_3(e))$. At $b_2$ the comparison is $D(e,e)=e$.
Step 4 therefore equates the pairs, giving $D(x,x)=e$.

## Step 6. Prove the third law.

We want $D(D(x,y),D(x,z))=D(y,z)$. For $x=e$ this follows from
$D(e,-)=\mathsf{id}_F$. To reach every $x$, view each side as a family of
binary functions of $y,z$ indexed by $(p,x):E_i$. Once we make each
side a compatible pair in $\mathcal S^2$, Step 4 reduces the proof to $x=e$.

### Lift the outer difference.

We can apply $D$ to the values of $d_p$ in $F$. For the values of
$t_p$ we need an operation on $T_3$. Since $F\to T_3$ and $T_3$ are
$3$-local, Step 1 extends $\eta_3\circ D$ along $\eta_3$ in each variable, giving

$$
D_3:T_3\times T_3\to T_3,\qquad
c(u,v):\eta_3(D(u,v))=D_3(\eta_3(u),\eta_3(v)).
$$

### Build the two pairs.

Each row below gives two sections. In column $E_i$ take
$(p,x):E_i$ and $y,z:A_i(p)$.

$$
\begin{array}{c|cc}
& E_2 & E_3\\ \hline
\text{left side} & D(d_p(x,y),d_p(x,z)) & D_3(t_p(x,y),t_p(x,z))\\
\text{right side} & d_p(y,z) & t_p(y,z)
\end{array}
$$

For each row we must show that applying $\eta_3$ to the first section
gives the restriction of the second. For the left side, write
$x'\coloneqq r_p(x)$, $y'\coloneqq r_p(y)$, $z'\coloneqq r_p(z)$. Then

$$
\begin{aligned}
\eta_3(D(d_p(x,y),d_p(x,z)))
&=D_3(\eta_3(d_p(x,y)),\eta_3(d_p(x,z))) &&\text{by }c\\
&=D_3(t_{\iota p}(x',y'),t_{\iota p}(x',z')) &&\text{by }h_p(x,y),h_p(x,z).
\end{aligned}
$$

The right side ignores $x$, so its compatibility is exactly
$h_p(y,z):\eta_3(d_p(y,z))=t_{\iota p}(y',z')$.

### Compare the pairs.

Evaluate the $E_2$ column at $b_2=(a_2,f_2(e))$. The two values agree since
$D(D(e,y),D(e,z))=D(y,z)$ by the unit law. Function extensionality
gives equality of the two binary functions. By Step 4 this lifts to a
path between the pairs. Projecting to their $E_2$ sections gives

$$
D(d_p(x,y),d_p(x,z))=d_p(y,z)
\qquad (p:P_2,\ x,y,z:A_2(p)).
$$

Taking $p=a_2$ and substituting $f_2(x),f_2(y),f_2(z)$ for the
three inputs gives the desired law for all $x,y,z:F$.

## Step 7. Recover multiplication.

Assuming $(*)$, put $L_x\coloneqq D(x,-)$. Since $L_e=\mathsf{id}_F$ and $F$ is connected,
each $L_x$ is an equivalence. Define $xy\coloneqq L_x^{-1}(y)$.
The first two laws give both units. The third says
$L_{L_x(t)}\circ L_x=L_t$. Taking $t\coloneqq xy$ and using $L_x(xy)=y$
gives $L_{xy}=L_y\circ L_x$. Thus
$(xy)z\equiv L_{xy}^{-1}(z)=L_x^{-1}(L_y^{-1}(z))\equiv x(yz)$.

## Appendix A. Arithmetic fracture for the three telescopes

We apply the stagewise pullback argument of
[Scoccola, Lemma 5.2 and Theorem 5.4](https://arxiv.org/abs/1903.03245)
directly to the three telescopes. Step 1 shows that
$\Omega(\deg_m)$ is the $m$th power map for every positive $m$ and that
loop concatenation on $G\coloneqq\Omega F$ is commutative up to homotopy.

### 1. Take pullbacks stage by stage.

At stage $k\ge0$ put $a\coloneqq 3^k$ and $b\coloneqq 2^k$. Let $B_k$ be the
pullback of the top row. The vertical maps induce $t_k:B_k\to B_{k+1}$.

$$
\begin{array}{ccccc}
F & \xrightarrow{\deg_b} & F & \xleftarrow{\deg_a} & F \\
{\scriptstyle\deg_3}\downarrow && {\scriptstyle\deg_6}\downarrow && {\scriptstyle\deg_2}\downarrow \\
F & \xrightarrow{\deg_{2b}} & F & \xleftarrow{\deg_{3a}} & F
\end{array}
$$

Use the pointed homotopies $\deg_u\circ\deg_v\sim\deg_{uv}$ obtained
by suspending the circle power laws twice. The composites in the left
square have degree $6b$, those in the right square degree $6a$.
Thus we have pointed squares and pointed maps of pullbacks.

### 2. Every transition is an equivalence.

Each $B_k$ is connected since it lies over the connected type $F\times F$
with fibres path types in the simply connected type $F$.
It therefore suffices to show that $\Omega t_k$ is an equivalence.
Looping preserves pullbacks, so in additive notation we have

$$
\Omega B_k\simeq\sum_{u,v:G}(bu=av)
\simeq\sum_{u,v:G}(bu-av=0).
$$

The last equivalence translates both sides by $-av$. Under these
identifications $\Omega t_k$ sends the two coordinates to $3u,2v$.

For any integers $r,s$ with $ra+sb=1$, the map

$$
\Omega B_k\longrightarrow G,\qquad (u,v,p)\longmapsto ru+sv
$$

is an equivalence. Indeed, the matrices

$$
\begin{pmatrix}r&s\\ b&-a\end{pmatrix}
\qquad\text{and}\qquad
\begin{pmatrix}a&s\\ b&-r\end{pmatrix}
$$

act on $G\times G$ by mutually inverse maps. Multiplying them out uses
only the group laws for loop concatenation and the commutativity from
Step 1, all up to homotopy. The first matrix has second coordinate
$bu-av$, so it induces an equivalence on fibres over zero from
$\Omega B_k$ to the fibre of the second projection, which is $G$.

Now choose $r',s'$ with $r'(3a)+s'(2b)=1$, possible since $3a$
and $2b$ are coprime. Composing $\Omega t_k$ with the equivalence at
stage $k+1$ for $r',s'$ gives

$$
(u,v,p)\longmapsto r'(3u)+s'(2v)=(3r')u+(2s')v.
$$

This is the equivalence at stage $k$ for $3r',2s'$.
Thus $\Omega t_k$ is an equivalence, independently of the action on $p$.

### 3. Identify the map in Step 1.

The horizontal maps induce $v_i:T_i\to T_6$ for $i=3,2$.
Both start with the identity, giving computation paths
$\gamma_i:v_i\circ\eta_i\sim\eta_6$.
Since every $t_k$ is an equivalence, so is the inclusion of $B_0$
into the colimit. Sequential colimits commute with pullbacks, in the sense
that the canonical map from the colimit of the stagewise pullbacks to the
pullback of the colimits is an equivalence. This is not stated in
[Sojakova et al.](https://www.cs.cornell.edu/~ks858/papers/sequential_colimits_homotopy.pdf), but follows from their results:

1. A stagewise pullback of $f_n:A_n\to C_n$ and $g_n:B_n\to C_n$ is the total
   space of the sequence $E_n(a,b)\coloneqq(f_n a=g_n b)$ fibred over the
   product sequence $A\times B$. Theorem 5.1 gives
   $\operatorname{colim}_n\sum_{(a,b)}E_n(a,b)\simeq\sum_{z:(A\times B)_\infty}E_\infty(z)$,
   and $(A\times B)_\infty\simeq A_\infty\times B_\infty$ by Theorem 5.1 for a
   constant fibred sequence.
2. Lemma 7.1 computes $E_\infty(\iota(n,(a,b)))$ as the colimit of
   $k\mapsto(f(a^{+k})=g(b^{+k}))$.
3. Theorem 7.4 computes $\iota(n,f a)=\iota(n,g b)$ as the colimit of
   $k\mapsto((f a)^{+k}=(g b)^{+k})$.
4. The sequences in 2 and 3 agree by naturality of $f$ and $g$, so
   $E_\infty(x,y)\simeq(f_\infty x=g_\infty y)$.

The resulting equivalence must be identified with the canonical map, on the
inclusions and on their coherences. We obtain

$$
F\xrightarrow{\ x\mapsto(x,x,\mathsf{refl}_x)\ }B_0
\longrightarrow\operatorname{colim}_k B_k
\longrightarrow T_3\times_{T_6}T_2.
$$

The comparison on stage zero sends $(x,y,p)$ to the pair
$(\eta_3(x),\eta_2(y))$ with path
$\gamma_3(x)\cdot\mathsf{ap}_{\eta_6}(p)\cdot\gamma_2(y)^{-1}$.
Thus the composite is

$$
x\longmapsto
(\eta_3(x),\eta_2(x),\gamma_3(x)\cdot\gamma_2(x)^{-1}).
$$

Finally $\sum_{v:T_i\to T_6}(v\circ\eta_i\sim\eta_6)$ is contractible.
It is the fibre over $\eta_6$ of the restriction equivalence of Step 1,
since $T_6$ is $i$-local. Transporting along
$(v_i,\gamma_i)=(j_i,\alpha_i)$ for both indices gives exactly the
equivalence claimed there.

## Appendix B. Constructing the families of Step 2

The three-sheeted construction is due to
[Yang, §2](https://github.com/wxkj99/s3-delooping/blob/c4ccb444a1ad64c5da33dfc77bd44dc16941a978/docs/s3-delooping-paper.pdf), which is the paper
for Yang's open-source [formalization](https://github.com/wxkj99/s3-delooping/tree/main).

### 1. The family at 2.

Put $R\coloneqq \mathbb{RP}^2$,
$N\coloneqq \lVert R\rVert_{2}$, and let $B:N\to\mathcal{U}$ be the family of fibres of
the truncation map $R\to N$. Its total space is equivalent to $R$.

Let $h:S^3\to S^2$ be the complex Hopf map, $c:S^2\to R$ the
double cover, $r_0\coloneqq c(h(e))$ and $n_0\coloneqq|r_0|_2$.
The base point factors as $\mathbf{1}\xrightarrow{e} S^3\xrightarrow{c\circ h}R$.
The first map is $1$-connected since $S^3$ is $2$-connected.
The second is $1$-truncated since $h$ has circle fibres and $c$
has set fibres. By uniqueness of such factorizations
([HoTT Book, Theorem 7.6.6](https://hott.github.io/book/hott-online-82-g578b85c.pdf)),
$S^3$ is equivalent to the $1$-image of $r_0$. Explicitly,

$$
S^3\simeq\sum_{r:R}\lVert r_0=r\rVert_{1}
\simeq\sum_{r:R}(|r|_2=n_0)\equiv B(n_0),
$$

where the second equivalence uses path inversion and the identity types
of the $2$-truncation.

Take $P_2\coloneqq N$, $A_2\coloneqq B$, $a_2\coloneqq n_0$. For any $2$-local $Z$,
evaluation $(R\to Z)\to Z$ is an equivalence. Indeed $R$ is the
cofibre of the degree-two circle map, so a pointed map to $Z$ is a
loop $u$ together with $u^2=1$. These data form a contractible type.

### 2. Extend this family to the indices 3 and 6.

Let $W\coloneqq S^1\vee S^1$ with generating loops $a,b'$.
For $b\in\{2,3\}$, define $M(2,b,4)$ as the pushout of

$$
W\times S^1 \xleftarrow{f}\coprod_{i=1}^3 T^2
\xrightarrow{g}\coprod_{i=1}^3 S^1,\qquad
f(i,u,t)\coloneqq(\partial_i(u),t),\quad g(i,u,t)\coloneqq(i,s_i u+n_i t).
$$

The pointed maps $\partial_i:S^1\to W$ send the generating loop to
$a,b',(ab')^{-1}$, respectively. Each torus maps to its own circle
on the right by $[s_i,n_i]$, with rows $[1,2],[1,b],[-3,4]$ in additive circle notation.

Equivalently, $M(2,b,4)$ is obtained by attaching the three circles to
$M_0\coloneqq W\times S^1$ one at a time: for $i=1,2,3$, let $M_i$ be the
pushout of

$$
M_{i-1} \xleftarrow{f_i} T^2\xrightarrow{g_i} S^1,\qquad
f_i(u,t)\coloneqq(\partial_i(u),t),\quad g_i(u,t)\coloneqq s_i u+n_i t,
$$

where $f_i$ is followed by the inclusion $M_0\to M_{i-1}$. Then
$M(2,b,4)\simeq M_3$. The successive form lets pushout pasting apply directly,
and is used to derive the pushout in item 2 and the cover in item 1 below.
The single span is used in parts 4 and 5, where all tori enter one
Mayer–Vietoris sequence on the same footing. The equivalence of the two forms
is the following lemma: for a finite family of spans
$X\xleftarrow{f_i}S_i\xrightarrow{g_i}Y_i$ with common left corner, the pushout
of $X\leftarrow\coprod_i S_i\rightarrow\coprod_i Y_i$ is obtained by attaching
the $Y_i$ to $X$ one at a time.

*Proof for two spans.* Let
$X\xleftarrow{f_1}S_1\xrightarrow{g_1}Y_1$ and
$X\xleftarrow{f_2}S_2\xrightarrow{g_2}Y_2$ be given. Put
$P\coloneqq X\sqcup_{S_1}Y_1$ with inclusions $i:X\to P$ and $j_1:Y_1\to P$,
and $Q\coloneqq P\sqcup_{S_2}Y_2$ along $i\circ f_2$ and $g_2$, with
inclusions $k:P\to Q$ and $j_2:Y_2\to Q$. We claim that $Q$ is the pushout of

$$
X\xleftarrow{[f_1,f_2]}S_1+S_2\xrightarrow{g_1+g_2}Y_1+Y_2
$$

with inclusions $k\circ i$ and $[k\circ j_1,j_2]$. Fix a type $Z$.
A cocone under this span with vertex $Z$ consists of $x:X\to Z$,
$y:Y_1+Y_2\to Z$ and a homotopy $x\circ[f_1,f_2]\sim y\circ(g_1+g_2)$.
By the universal property of coproducts, for functions and for dependent
functions, this is the same as

$$
x,\qquad y_1:Y_1\to Z,\qquad y_2:Y_2\to Z,\qquad
H_1:x\circ f_1\sim y_1\circ g_1,\qquad H_2:x\circ f_2\sim y_2\circ g_2 .
$$

Here $(x,y_1,H_1)$ is a cocone under the first span. By the universal
property of $P$ it is a map $h:P\to Z$ with $h\circ i=x$. The remaining data
$(y_2,H_2)$, with $H_2:h\circ i\circ f_2\sim y_2\circ g_2$, makes
$(h,y_2,H_2)$ a cocone under the second span, hence a map $Q\to Z$ by the
universal property of $Q$. The composite equivalence sends $m:Q\to Z$ to the
composite of $m$ with the stated cocone, so that cocone is a pushout.

*Finite families.* Use induction on the number $n$ of spans. The sum over
$n+1$ indices is the sum over the first $n$ plus one more summand, so the
case of two spans applies. For $n=0$ the pushout of
$X\leftarrow\emptyset\rightarrow\emptyset$ is $X$.

By construction the equivalence commutes with the inclusions of $X$ and of
each $Y_i$.

Put $A\coloneqq M(2,2,4)$ and $C\coloneqq M(2,3,4)$. In the span
$R\xleftarrow{q} A\xrightarrow{p} C$,
$q$ is a twisted circle bundle and $p$ a three-sheeted cover.

*Facts used from Yang, §2 (case O).* We list the machinery for each.

1. $p:A\to C$ is a three-sheeted cover (Theorem 2.3).
   Its construction uses permutations of three sheets, pushout flattening,
   graph contractions and changes of circle coordinates.

2. $q:A\to R$ is a circle bundle (Yang, §2.3, equation (9)).
   Its construction uses univalence, pushout flattening and the universal
   property of the inversion mapping torus $K\coloneqq \operatorname{hcoeq}(\mathsf{id}_{S^1},t\mapsto -t)$.
   Its total space has the pushout presentation

   $$
   A\simeq K\sqcup_{T^2} S^1,\qquad
   K\xleftarrow{(j^2,r)}T^2\xrightarrow{[4,1]}S^1 .
   $$

   Here $j$ is the base loop lifted at zero in $K$ and $r$ the fibre
   generator. The left map sends the two torus generators to $j^2,r$,
   and the right map sends $(u,t)$ to $4u+t$.

3. $R\sqcup_A C$ is simply connected (Proposition 2.10).
   Use Favonia–Shulman van Kampen and the images of the generators under $p,q$.

4. For degree three in part 5 we need the *map of pushouts*
   underlying $p$ (Theorem 2.3). Keep the projection when flattening
   the family in item 1 over the defining pushout of $C$.
   The loops $a,b'$ permute the sheets by $(0\,1),(0\,2\,1)$,
   respectively, and the second circle acts trivially.

   - A cycle of length $\ell$ gives the degree-$\ell$ circle cover
     by circle flattening and contracting $\ell-1$ edges.
     Thus the three boundary tori lift in degrees $(2,1),(3),(1,2)$
     on the first factor and by the identity on the second.
     The lifted cores are circles, so their $H^2$ vanishes.

   - Flattening presents the cover of $W$ as a HIT. Its vertices are
     point constructors $v_i$ over the wedge point, one per sheet. Its edges
     are path constructors lifting $a,b'$ from each $v_i$.

     $$
     \begin{array}{lll}
     a_0:v_0=v_1 & a_1:v_1=v_0 & a_2:v_2=v_2\\
     b'_0:v_0=v_2 & b'_1:v_1=v_0 & b'_2:v_2=v_1
     \end{array}
     $$

     Contracting $a_0,b'_0$ by pushout pasting leaves one point and
     the four generating loops used in part 5.

#### Deriving the pushout in item 2.

First attach only the first two circles in the definition of $A$.
Since products preserve pushouts, $W\times S^1$ is two tori glued
along the circle of the second factor, with loop $h$.
Each attachment replaces one torus by a circle via $[1,2]$.
Thus pushout pasting gives

$$
W'\coloneqq S^1_x\sqcup_{S^1_h}S^1_y,\qquad
h\mapsto x^2,\quad h\mapsto y^2 .
$$

Here $x,y$ are the images of $a,b'$. Hence the last torus maps to
$W'$ by the loops $((xy)^{-1},h)$.

For any type $Z$, the universal properties give

$$
\begin{aligned}
(W'\to Z)&\simeq\sum_{z:Z}\sum_{x,y:z=z}(x^2=y^2),\\
(K\to Z)&\simeq\sum_{z:Z}\sum_{j,r:z=z}(jr=r^{-1}j).
\end{aligned}
$$

Indeed a map from $K$ is a map $f:S^1\to Z$ with a homotopy
$f(t)=f(-t)$ for all $t$. The homotopy at zero is the loop $j$,
and naturality along the circle generator with image $r$ gives the relation.

Substitute $x\coloneqq j,\ y\coloneqq jr^{-1}$, with inverse
$j\coloneqq x,\ r\coloneqq y^{-1}x$. Cancelling the initial $j$ in
$j^2=jr^{-1}jr^{-1}$ and multiplying on the right by $r$
gives $jr=r^{-1}j$ by equivalences of path types.
Write $\Phi_Z:(K\to Z)\simeq(W'\to Z)$ for this substitution,
using the reverse direction of the relation equivalence.

#### Recover the equivalence of types.

Put $u\coloneqq\Phi_K(\mathsf{id}_K):W'\to K$. We need only

$$
\Phi_Z(f)=f\circ u\qquad(f:K\to Z).
$$

To see this, compare the data for maps out of $W'$ above.
Postcomposition applies $f$ to the point, $\mathsf{ap}_f$ to the
loops and the induced action on paths to the proof of the relation.
This commutes with the substitution, including the proof component,
by the laws for $\mathsf{ap}_f$ on inverses, concatenation and
whiskering. These laws follow by path induction with variable endpoints.

Take $v\coloneqq\Phi_{W'}^{-1}(\mathsf{id}_{W'})$. Then
$v\circ u=\Phi_{W'}(v)=\mathsf{id}_{W'}$. Hence

$$
\Phi_K(u\circ v)=(u\circ v)\circ u\equiv u\circ(v\circ u)
=u\equiv\Phi_K(\mathsf{id}_K).
$$

Since $\Phi_K$ is an equivalence, $u\circ v=\mathsf{id}_K$.
Thus $u$ gives $W'\simeq K$, carrying $x,y$ to $j,jr^{-1}$.

The last torus now has left loops $(rj^{-2},j^2)$ and right map
$[-3,4]$. Precompose both legs by the torus equivalence
$(u,v)\mapsto(v,u+v)$. The left loops become $(j^2,r)$,
and the right map sends $(u,v)$ to $-3v+4(u+v)=4u+v$.
Both targets are $1$-types, since flattening exhibits $K$ as the total space of a
circle family over a circle. Agreement at the base point and on the
two generators therefore suffices. The coherence for their commutation
is automatic.

#### Deriving the cover in item 1.

We write out Yang's Theorem 2.3 in case O. Write $[s,d]$ for a filling whose
torus has left loops $(w,h)$, with $w$ a word in the graph and $h$ the loop
of the second circle, and whose right map is $(u,t)\mapsto su+dt$. If the left
loops are $(wh^k,h)$ we say that the filling has *winding* $k$.

**Step 1. The family.** Let $Q_W:W\to\mathcal U$ be the family of
three-element sets with fibre $\{0,1,2\}$ at the wedge point and transport
$(0\,1)$ along $a$ and $(0\,2\,1)$ along $b'$. On $W\times S^1$ take
$Q_W\circ\mathsf{pr}_1$. On the three filling circles take the families with
fibre $\{0,1,2\}$ and transport $(0\,1)$, $(0\,2\,1)$ and $(1\,2)$ along the
generator; the last is the permutation of $(ab')^{-1}$. To glue, we must
identify, on each torus, the pullbacks along $f_i$ and $g_i$. Both are maps
from the torus into the type of three-element sets, which is a $1$-type. So it
suffices to compare the two permutations along the generators: along $u$ they
are $g_i$ and $g_i^{s_i}$, along $t$ they are the identity and $g_i^{n_i}$.
These agree since $g_i$ has order dividing $n_i$ and $s_i\equiv1$ modulo that
order. This defines $Q:C\to\mathcal U$.

**Step 2. Flattening.** The total space of a family of finite sets on the
circle is a sum of circles, one for each cycle of the transport permutation,
and a cycle of length $\ell$ covers the circle with degree $\ell$. Hence:

- Over $W\times S^1$ the total space is $\widetilde W\times S^1$, where
  $\widetilde W$ is the graph of item 4. Contracting $a_0,b'_0$ makes it a
  wedge of four circles $\xi_1,\xi_2,\xi_3,\xi_4$, the lifts of
  $a^2,\ ab',\ b'ab'^{-1},\ b'^2a^{-1}$.
- Over the $i$th torus the total space is a sum of tori, one for each cycle
  of $g_i$, mapping down by $(u,t)\mapsto(\ell u,t)$.
- Over the $i$th filling circle it is a sum of circles, one for each cycle.
- A lifted torus maps to its lifted circle by $[s_i,n_i/\ell]$, since
  $s_i\ell u+n_it=\ell\,(s_iu+(n_i/\ell)t)$.

The cycles are $(0\,1),(2)$ for $\partial_1$, $(0\,2\,1)$ for $\partial_2$ and
$(0),(1\,2)$ for $\partial_3$. Following each boundary loop around its cycle
gives the five fillings, all with winding $0$:

$$
\begin{array}{c|ccccc}
&A_0&A_2&B_0&C_0&C_1\\ \hline
w&\xi_1&\xi_3&\xi_4\xi_2&\xi_2^{-1}&\xi_4^{-1}\xi_3^{-1}\xi_1^{-1}\\
{[s,d]}&[1,1]&[1,2]&[1,1]&[-3,4]&[-3,2]
\end{array}
$$

By pushout flattening, $\sum_{c:C}Q(c)$ is the pushout of
$\widetilde W\times S^1$, these five tori and five circles. By the splitting
lemma of this part it is obtained by attaching the five circles one at a time,
in any order. This presentation, with its projection to the defining pushout
of $C$, is the map of pushouts used in part 5.

**Step 3. Two cancellations.** Suppose a filling $[1,d]$ has $w$ equal to a
generator $\xi$ of the wedge, with winding $0$. Write the graph as
$\widetilde W'\vee S^1_\xi$. Since products preserve pushouts, the graph times
the circle is $\widetilde W'\times S^1$ and the torus $S^1_\xi\times S^1$ glued
along the circle of the second factor, and the torus of the filling maps
identically onto this torus. By pushout pasting, as in the derivation of
$W'$ above, the filling replaces the torus by the filling circle, glued to
$\widetilde W'\times S^1$ along $t\mapsto dt$. For $d=1$ this map is an
equivalence, so the result is $\widetilde W'\times S^1$. The inclusion of the
torus becomes $(u,t)\mapsto u+t$ into the second circle, so $\xi$ is sent to
$h$ in every other boundary word.

- $A_0$ has $w=\xi_1$ and $d=1$. Cancel it. This substitutes $\xi_1=h$.
- $B_0$ has $w=\xi_4\xi_2$ and $d=1$. First change the basis of the wedge,
  replacing the generator $\xi_2$ by $\xi_2'\coloneqq\xi_4\xi_2$. This is a
  self-equivalence of the wedge, since a map out of a wedge of circles is a
  tuple of loops and the substitution $\xi_2=\xi_4^{-1}\xi_2'$ is its inverse.
  Now cancel. This substitutes $\xi_2=\xi_4^{-1}h$.

Put $u\coloneqq\xi_3$ and $v\coloneqq\xi_4$. Since $h$ commutes with the graph
loops, the three remaining fillings on $(S^1_u\vee S^1_v)\times S^1$ are

$$
\begin{array}{c|ccc}
&A_2&C_0&C_1\\ \hline
w&u&v&v^{-1}u^{-1}\\
k&0&-1&-1\\
{[s,d]}&[1,2]&[-3,4]&[-3,2]
\end{array}
$$

**Step 4. Normalize.** Three moves bring this to the definition of $M(2,2,4)$.

1. *Change the basis.* Put $U\coloneqq v^{-1}u^{-1}$ and $V\coloneqq u$, with
   inverse $u=V$, $v=V^{-1}U^{-1}$. In the order $(C_1,A_2,C_0)$ the words
   become $U,\ V,\ (UV)^{-1}$, the boundary words of the pants graph.
2. *Remove the windings.* Precompose both legs of a torus with winding $k$ by
   the equivalence $(u,t)\mapsto(u,t-ku)$. The left loops become $(w,h)$ and
   the row becomes $[s-dk,d]$. The rows are now $[-1,2],[1,2],[1,4]$.
3. *Change the trivialization.* Let $\chi:W\to S^1$ send $U$ to the generator
   and $V$ to zero. The self-equivalence $(w,t)\mapsto(w,t+\chi(w))$ of
   $W\times S^1$ gives the three boundary words the windings $1,0,-1$.
   Removing them as in move 2 gives the rows $[1,2],[1,2],[-3,4]$.

These are the rows of $M(2,2,4)$. Composing the equivalences gives
$\theta:A\simeq\sum_{c:C}Q(c)$, and $p\coloneqq\mathsf{pr}_1\circ\theta$.

**What this uses.** Steps 3 and 4 use only moves that appear in the
derivation of item 2: products preserve pushouts, pushout pasting, a pushout
along an equivalence, and precomposing both legs of a span by an equivalence.
In each move the two legs of the new span must be identified with given maps
into $1$-types (a graph times a circle, or a circle), so agreement on the base
point and the generating loops suffices. New ingredients are the splitting
lemma, the universal property of a wedge of circles, the total space of a
family of finite sets on the circle, and the fact that a graph is a $1$-type.

The last fact boils down to showing that a finite wedge of circles is a
$1$-type: a finite graph is a finite wedge of circles after contracting a
spanning tree, and products of $1$-types are $1$-types. A wedge of circles
indexed by a set with decidable equality is a $1$-type by
[Kraus and Altenkirch](https://arxiv.org/abs/1805.02069), and finite types
have decidable equality.

Part 5 computes $H^3$ of the cover in the presentation of Step 2, before any
cancellation. So $\theta$ is needed only to know that the cover is $A$; the
computation of $p^*$ does not have to be carried through Steps 3 and 4.

#### Why $\pi_2 A=0$.

Write $j,r$ also for their images in $\pi_1 A$.
Inversion gives $jrj^{-1}=r^{-1}$. In the pushout of item 2,
Favonia–Shulman van Kampen identifies $r$ with the generator
of the right circle and $j^2$ with its fourth power. Thus $j^2=r^4$.
Conjugating by $j$ gives $j^2=r^{-4}$, hence $r^8=1$.

Since $\pi_2 S^1=0$, the homotopy exact sequence of $q$ gives

$$
0\longrightarrow\pi_2 A\longrightarrow\pi_2 R
\xrightarrow{\partial}\mathbb{Z}\xrightarrow{1\mapsto r}\pi_1 A .
$$

Exactness puts $8$ in the image of $\partial$.
The double cover $S^2\to R$ gives $\pi_2 R\cong\pi_2 S^2\cong\mathbb{Z}$.
Thus $\partial$ is multiplication by an integer dividing $8$, hence
injective. Exactness now gives $\pi_2 A=0$.

*Glue the families.* Define $P_3$ below. Flattening gives the first equivalence.

$$
E_3\simeq R\sqcup_A C,\qquad
P_3\coloneqq N\sqcup_{\lVert A\rVert_{1}}\lVert C\rVert_{1}.
$$

Both squares between the spans are pullbacks. Indeed, for a map $f:X\to Y$
with $n$-truncated fibres, the classifier extends along $Y\to\lVert Y\rVert_{n+1}$
since the universe of $n$-types is an $(n+1)$-type. The total space
of the extended family is an $(n+1)$-type. The map to it from $X$
is the pullback of $Y\to\lVert Y\rVert_{n+1}$, hence $(n+1)$-connected.
It therefore exhibits the total space as $\lVert X\rVert_{n+1}$.
Use $n\coloneqq 0$ for $p$, and $n\coloneqq 1$
for $q$ with $\lVert A\rVert_{2}\simeq\lVert A\rVert_{1}$.
Thus the families of fibres glue over $P_3$ to a family $A_3$
with total space $E_3$ by flattening. Its restriction to $N$ is $B$.

Take $\iota:N\to P_3$ to be the pushout inclusion and use the
equivalence at $n_0$ from part 1 for $f_2$. Part 1 also gives evaluation
at $2$. It remains to prove evaluation at $3$.

### 3. What Mayer–Vietoris must prove.

Write $E\coloneqq E_3$. Sending a point to the constant map is a right
inverse to evaluation. For the other inverse law we need each $f:E\to Z$
to be homotopic to the constant map at $f(b_0)$, uniformly in $f$.

Here is how part 6 reduces this goal to three cohomology calculations.

1. **Reduce to mere existence.** It suffices to show that every
   map from $E$ to any $3$-local type is merely nullhomotopic.
   Applying this once to $x\mapsto(f\mapsto f(x))$ gives the required
   homotopy for all $f$ under a single propositional truncation.
   We can eliminate it since being an equivalence is a proposition.

2. **Truncate the target.** For $Z$ $3$-local and $f:E\to Z$, first seek a
   nullhomotopy in $\lVert Z\rVert_{4}$. This gives, for each $x:E$, a
   term of $\lVert f(x)=f(b_0)\rVert_{3}$. The family of lifts to actual
   paths has $3$-connected fibres. Part 6 uses $E\simeq R\sqcup_A C$.
   Under propositional truncation, choose sections over $R$ and $C$.
   To glue them, we need a section over $A$ of the family of paths
   between their restrictions after transport. These path types are
   $2$-connected, which suffices by the bound for $A$ proved there.

3. **Start in the simply connected cover.** Since $E$ is
   simply connected, the composite $E\to Z\to\lVert Z\rVert_{4}$ lifts to
   the simply connected cover of $\lVert Z\rVert_{4}$, based at $|f(b_0)|_4$.

4. **Lift three more times.** Write $Y$ for this cover and
   $\widetilde f:E\to Y$ for the lift. Compose with the truncation map
   $Y\to\lVert Y\rVert_{2}$. The target is a simply connected $2$-type
   with second homotopy group $\pi_2 Z$, since neither truncation nor
   passage to the simply connected cover changes $\pi_2$ here.
   Thus $\lVert Y\rVert_{2}\simeq K(\pi_2 Z,2)$, and
   $x\mapsto|\widetilde f(x)|_2$ represents a class in $H^2(E;\pi_2 Z)$. If the class vanishes,
   we can merely choose a nullhomotopy, which lifts the map to the fibre
   over the base point. This fibre is $2$-connected. Repeat in degrees
   $3$ and $4$. The last fibre is both $4$-connected and a $4$-type,
   hence contractible. Projecting back gives the desired nullhomotopy.

Since $Z$ is $3$-local, multiplication by $3$ is invertible on
each coefficient group $\pi_k Z$.
For any abelian group $G$ put
$H^k(X;G)\coloneqq\lVert X\to K(G,k)\rVert_{0}$ and write $H^k(X)\coloneqq H^k(X;G)$.
In positive degrees on connected types this agrees with reduced cohomology.
We want $H^2(E)=H^3(E)=H^4(E)=0$ when $3:G\to G$ is invertible.
Only the last calculation in part 5 needs this hypothesis.

For the pushout $E\simeq R\sqcup_A C$ put

$$
V^k\coloneqq H^k(R)\oplus H^k(C),\qquad
d_k:V^k\to H^k(A),\qquad (u,v)\mapsto q^*u-p^*v.
$$

A pair of maps on $R,C$ glues precisely when we give a homotopy
between its two restrictions to $A$. The
synthetic Mayer–Vietoris sequence (see [Cavallo, Section 4.5](https://ecavallo.net/works/thesis15.pdf))
records both the agreement and the choice of homotopy. (See [here](https://github.com/awswan/HoTT-Agda/blob/agda-2.6.1-compatible/theorems/cohomology/MayerVietoris.agda)
for an Agda formalization of Cavallo's core construction.) Its relevant part is

$$
V^{k-1}\xrightarrow{d_{k-1}} H^{k-1}(A)
\xrightarrow{\delta} H^k(E)\xrightarrow{\mathrm{res}}V^k
\xrightarrow{d_k} H^k(A).
$$

Indeed, mapping the pushout into $K(G,k)$ gives the fibre over zero
of the difference of restrictions on mapping types. Take the exact sequence
of this fibre and use $\Omega K(G,k)\simeq K(G,k-1)$ for the loop terms.
In particular $\delta$ glues two zero maps using a loop on the overlap.

For example, if $d_2$ is injective, every class in $H^2(E)$
restricts to zero on both sides, so it comes from $H^1(A)$ by
$\delta$. If $d_1$ is surjective, $\delta$ is zero. Hence
$H^2(E)=0$. The same argument gives all three goals.

$$
\begin{array}{c|cc}
\text{goal}&\text{surjective}&\text{injective}\\ \hline
H^2(E)=0&d_1&d_2\\
H^3(E)=0&d_2&d_3\\
H^4(E)=0&d_3&d_4\quad(V^4=0)
\end{array}
$$

### 4. Compute the groups on the two sides and the overlap.

Put $G[2]\coloneqq \ker(2:G\to G)$. We claim

$$
\begin{array}{c|ccc}
&R&A&C\\ \hline
H^1&G[2]&G[2]^2&G[2]\\
H^2&G/2G&(G/2G)^2&G/2G\\
H^3&0&G&G
\end{array}
\qquad H^{k}=0\quad(k\ge4)
$$

on these three types. The column for $R$ follows from the cofibre sequence
of the degree-two circle map. For $M\coloneqq M(2,b,4)$ apply Mayer–Vietoris
again, now to the three tori in part 2. The degree-zero restriction
difference is onto since the three filling circles are separate. Thus

$$
0\to H^1(M)\to G^6\xrightarrow{L}G^6\to H^2(M)
\to G^2\xrightarrow{D}G^3\to H^3(M)\to0 .
$$

Indeed the wedge times a circle contributes $G^3,G^2$ in degrees
$1,2$, the three cores contribute $G^3,0$, and the tori contribute
$G^6,G^3$. To see the degree-two coordinates, curry a map from
$X\times S^1$ into $K(G,2)$. A free loop in this type splits as its
value and a loop translated to zero. Thus the extra summand is $H^1(X)$,
naturally in $X$. The same splitting gives vanishing in higher degrees.

In these coordinates $D(u,v)=(u,v,-u-v)$, by the three boundary words.
It is injective with cokernel $G$ by summation. Hence $H^2(M)\cong \mathrm{coker}\,L$.
Writing $u,v,h$ for the two wedge coordinates and the circle coordinate,
and $x,y,z$ for the cores, the two restrictions on each torus give

$$
L(u,v,h,x,y,z)=(u-x,h-2x,\ v-y,h-by,\ -u-v+3z,h-4z).
$$

Eliminate $u,v,h$ by unit pivots. The remaining rows, up to sign, are
$2x-by,\,2x-4z,\,x+y-3z$. Solving the last relation for $y$ and substituting $3z-x$ leaves the matrix

$$
\begin{pmatrix}2+b&-3b\\2&-4\end{pmatrix}.
$$

For $b\in\{2,3\}$ its Smith diagonals are $(2,2),(1,2)$, respectively.
These integer row and column operations work for every $G$ and commute
with coefficient maps. Taking kernel and cokernel gives the table.

### 5. Compute the restriction maps.

We now compute $d_k$ in the coordinates of part 4.

#### Degree one.

Simple connectedness of $E$ gives $H^1(E;G)=0$, so exactness
makes $d_1$ injective. With coefficients in $\mathbb{Z}/2$ both sides have four elements,
so it is an isomorphism. For any $G$, the coordinates in part 4
make $d_1$ a natural map $G[2]^2\to G[2]^2$.
Each coordinate generator at $\mathbb{Z}/2$ can be sent to any element of
$G[2]$ by a coefficient homomorphism. Thus the same invertible
binary matrix works for every $G$.

#### Degree two.

First use integral coefficients. The fibre of doubling on
$K(\mathbb{Z},2)$ is $K(\mathbb{Z}/2,1)$ by the homotopy exact sequence.
Mapping $X$ into this fibre sequence and taking components gives

$$
H^1(X;\mathbb{Z})\longrightarrow H^1(X;\mathbb{Z}/2)
\xrightarrow{\beta_X} H^2(X;\mathbb{Z})
\xrightarrow{2} H^2(X;\mathbb{Z}).
$$

For each of $R,A,C$ the first group vanishes and the last arrow is zero
by part 4. Hence $\beta_X$ is an isomorphism. It commutes with
restriction along $q,p$, so $d_2$ over $\mathbb{Z}$ is an isomorphism
by degree one over $\mathbb{Z}/2$.

For arbitrary $G$, part 4 gives $d_2:(G/2G)^2\to(G/2G)^2$
naturally in $G$. Its value on a coordinate containing $[g]$
is obtained from the corresponding integral column by applying
$\mathbb{Z}\to G,\ 1\mapsto g$. Thus the same invertible matrix acts on
$(G/2G)^2$. This step uses no universal coefficient theorem.

#### Degree three.

Only $p^*:H^3(C)\to H^3(A)$ occurs, up to sign.
In the graph of part 2, item 4, label the $a$-edges from sheets
$1,2$ by $\xi_1,\xi_3$, and the $b'$-edges from $1,2$ by
$\xi_2,\xi_4$, respectively. Follow each boundary loop once around
each orbit, omitting the contracted edges. In the order of the degrees
in item 4 the resulting words are

$$
\xi_1,\quad \xi_3,\quad \xi_4\xi_2,\quad \xi_2^{-1},
\quad \xi_4^{-1}\xi_3^{-1}\xi_1^{-1}.
$$

For example, $b'$ visits $0,2,1,0$, giving $\xi_4\xi_2$
after the first edge is contracted.
Take exponent sums as in part 4. The analogue of $D$ sends $(a,b,c,d)$ to
$(a,c,d+b,-b,-d-c-a)$. Its image is exactly the kernel of summation,
so summing the five coordinates again identifies the cokernel with $G$.

To compute $p^*$, it suffices to track the second boundary torus of $C$.
Indeed, summation identifies the cokernel for $C$ with $G$, so
every $g:G$ is represented by $(0,g,0)$. This torus lifts to a
single torus, the third in the list above. Its covering map
$(u,t)\mapsto(3u,t)$ acts by multiplication by $3$ on $H^2(T^2)$
by the splitting in part 4. The other coordinates remain zero.
By naturality of the Mayer–Vietoris connecting maps,

$$
p^*\bigl(\delta_C(0,g,0)\bigr)=\delta_A(0,0,3g,0,0).
$$

Summing the five coordinates gives $3g$.
Thus $d_3$ is invertible whenever $3:G\to G$ is. Part 3 now gives all three vanishings.

### 6. Pass from cohomology to evaluation.

Let $Z$ be $3$-local and $f:E\to Z$. Point $Z$ at $f(b_0)$.
We first show that $f$ is merely homotopic to the constant map at this point.

#### Truncate the target.

The map to $\lVert Z\rVert_{4}$ lifts to its simply connected cover since
$E$ is simply connected. For $k\in\{2,3,4\}$ in turn, project the current
$(k-1)$-connected cover to its $k$-truncation $K(\pi_k Z,k)$.
Multiplication by $3$ on $\pi_k Z$ is invertible by looping the
cube map on loops (Step 3). Thus the composite from $E$ is merely
null by part 3. Under propositional truncation choose the nullhomotopy
and lift to the fibre over the base point. The final
cover is contractible. This gives a mere nullhomotopy in $\lVert Z\rVert_{4}$.

#### Lift the nullhomotopy.

Write $D_n(X)$ if every family of $(n-1)$-connected types on $X$
merely has a section. For $n\ge1$,

$$
D_n(X),\quad D_n(Y),\quad D_{n-1}(W)
\quad\Longrightarrow\quad D_n(X\sqcup_W Y).
$$

Indeed, under propositional truncation choose sections on both sides.
Their agreement on $W$ is a section of a family of $(n-2)$-connected
identity types. Choose it and use pushout induction.

Finite sets satisfy $D_0$, and finite sums preserve each bound.
The circle and its twofold wedge satisfy $D_1$ by the rule above,
using $S^1\simeq \mathbf1\sqcup_{S^0}\mathbf1$.
Taking the product of this last pushout with $X$ shows that
$D_1(X)$ implies $D_2(X\times S^1)$. Hence the pieces in part 2
give $D_3(A),D_3(C)$, and the cofibre presentation gives $D_2(R)$.
Bounds can always be increased, so the outer pushout gives $D_4(E)$.

The nullhomotopy after truncation is a section of
$x\mapsto\lVert f(x)=f(b_0)\rVert_{3}$. The fibres of the maps from the
actual path types to these truncations are $3$-connected.
Thus $D_4(E)$ gives a mere lift to an actual nullhomotopy.

#### Remove the propositional truncation.

Apply mere constancy to $x\mapsto(f\mapsto f(x))$ with local target
$(E\to Z)\to Z$. By function extensionality this gives, merely,
$\mathsf{id}_{E\to Z}\sim\mathsf{const}\circ\mathsf{ev}_{b_0}$.
The other inverse law holds by definition. Eliminate the truncation
into the proposition that evaluation is an equivalence.
