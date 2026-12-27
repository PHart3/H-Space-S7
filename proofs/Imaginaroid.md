# The imaginaroid laws on $S^3$

**Author:** Astra-6.3

Put $X\coloneqq S^3\equiv\Sigma S^2$. Take the associative multiplication
of [An associative multiplication on $S^3$ in seven steps](DifferenceArgument.md), with
unit $1$ at the north pole. Make its unit laws agree at $1$ using
Agda-UniMath's `coherent-unit-laws-unit-laws`. This leaves the
multiplication unchanged.

## 1. Involutive negation on $S^2$.

Let $R_k:S^k\to S^k$ exchange the poles and reverse each meridian.
Starting with the transposition $n_0$ of $S^0$, define $n_{k+1}$
to exchange the poles and send the meridian at $a$ to the reverse
meridian at $n_k(a)$. Thus

$$
n_{k+1}\sim R_{k+1}\circ\Sigma n_k,\qquad
x^*\coloneqq(\Sigma n_2)(x),\qquad -x\coloneqq n_3(x).
$$

Negation on a suspension induced by an involution is again an involution
(`is-involution-negation-suspension`).
Applying this twice gives $n_2\circ n_2\sim\mathsf{id}$.
On the circle, $n_1$ swaps and reverses the two meridians. Taking the
reverse of one meridian at the north pole and the other meridian at the
south pole gives $n_1\sim\mathsf{id}$, so
$n_2\sim R_2$ and conjugation is homotopic to $\Sigma R_2$.

## 2. The inverse law $xx^*=1$.

We first explain how reflection acts under the pointed adjunction

$$
(\Sigma B\to_*Y)\simeq(B\to_*\Omega Y).
$$

For $b_0:B$, point reflection by the inverse of the meridian at $b_0$.
Write $p_b$ for the image of the meridian at $b$ under a pointed map,
starting at the base point of $Y$. Its adjoint sends $b$ to
$p_b p_{b_0}^{-1}$. Precomposing by reflection gives
$p_{b_0}p_b^{-1}$, the inverse loop. The pointings agree by path
induction on $p_{b_0}$ with variable endpoint.

Apply the adjunction twice to obtain

$$
(X\to_*X)\simeq(S^2\to_*\Omega X)\simeq(S^1\to_*\Omega^2 X).
$$

Precomposition by $\Sigma R_2$ becomes precomposition by $R_2$
in the middle, hence pointwise inversion on the right.
Precomposition by $R_3$ also gives inversion there. Indeed, it first
inverts loops in $\Omega X$. Loop the pointed law $p\,p^{-1}=1$
on $\Omega X$. By interchange this gives
$\alpha\cdot\Omega(\mathsf{inv})(\alpha)=1$ for each double loop
$\alpha$, so $\Omega(\mathsf{inv})$ is inversion.

Pointwise multiplication on the left becomes pointwise concatenation
on the right. By naturality it acts by $\Omega^2\mu$, where $\mu$
is our multiplication, and interchange with the pointed unit laws
identifies this with concatenation (Step 1 of the multiplication proof).
Thus multiplying $\mathsf{id}_X$ pointwise by either $\Sigma R_2$ or $R_3$
gives the constant map at $1$. Using part 1, we obtain

$$
xx^*=1,\qquad xR_3(x)=1.
$$

## 3. Right negation $x(-y)=-(xy)$.

Right inverses are unique. Indeed, conjugation is involutive by part 1,
so applying the inverse law to $y^*$ gives $y^*y=1$.
If $yz=1$, associativity gives

$$
z=(y^*y)z=y^*(yz)=y^*.
$$

Taking $z\coloneqq R_3(y)$ gives $R_3(y)=y^*$.
Since negation is reflection after conjugation, we have
a path $H(y):{-y}=y$ via $-y=R_3(y^*)=(y^*)^*=y$.
Apply left multiplication by $x$ to $H(y)$, then reverse $H(xy)$ to obtain

$$
x(-y)\xrightarrow{\ \mathsf{ap}_{\mu(x,-)}(H(y))\ }xy
\xrightarrow{\ H(xy)^{-1}\ }-(xy).
$$

## 4. Conjugation $(xy)^*=y^*x^*$.

Associativity and part 2 give $(xy)(y^*x^*)=x(yy^*)x^*=1$.
By uniqueness of the right inverse of $xy$, we obtain $(xy)^*=y^*x^*$.

Thus $S^2$ with $n_2$ and the given multiplication on its suspension
is an associative Cayley–Dickson imaginaroid.
