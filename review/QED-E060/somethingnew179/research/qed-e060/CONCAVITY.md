# Strict concavity in the maximum hypothesis for random 5-regular graphs

Díaz, Kaporis, Kemkes, Kirousis, Pérez and Wormald reduce the
3-colourability question to their Maximum Hypothesis. In §7 they
test one of the ingredients numerically, the concavity of the
logarithm of each local factor in (7.11) when the overlap is fixed.
The following certificate proves this concavity on the whole factor
domain and supplies the affine bounds used in the
[global maximum certificate](GLOBAL_PEAK.md).
[The Maximum Hypothesis and numerical test](https://users.monash.edu.au/~nwormald/papers/3col.pdf#page=28) ·
[Related second-moment analysis](https://doi.org/10.1016/j.aim.2009.08.006)

## The covariance inequality

Let $S$ be the 36 vectors $s$ of four nonnegative integers
of sum 5 whose two-by-two arrangements meet every row and column.
Put $w_s=5!/\prod_i s_i!$ and $\Phi(x)=\sum_s w_s x^s$.
For $x>0$, use the distribution with probabilities $w_s x^s/\Phi(x)$.
Write $v=\mathbb E_xs$, $C=\operatorname{Cov}_x(s)$, and
$B=\operatorname{diag}(v)-vv^\top/5$.

On the subspace $T=\{z:\sum_i z_i=0\}$, the matrices $C$ and
$B$ are positive definite. The support includes the four
permutations of $(2,1,1,1)$, whose differences span $T$.
Also $C\mathbf1=B\mathbf1=0$. Put
$N_i=\sum_s s_i w_s x^s$ and $N_{ij}=\sum_s s_i s_j w_s x^s$.
Direct substitution gives the polynomial matrix
$$
 M_{ij}(x)=5\Phi(x)^2(2B-C)_{ij}
          =10\delta_{ij}\Phi(x)N_i-5\Phi(x)N_{ij}+3N_iN_j.
$$
The first three leading principal minors have respectively 154,
949 and 2,766 strictly positive coefficients, and no negative
coefficients. The exact integer convolution in the accompanying
checker verifies these counts. Each minor is therefore positive
when $x>0$. Sylvester's criterion applied to the first three
rows and columns gives positivity on vectors with fourth coordinate
zero. Since $M\mathbf1=0$, it also gives positivity on $T$.
In particular $C<2B$ as quadratic forms on $T$.

## From covariance to concavity

Fix the total mass of a factor to one, so its variables sum to
5. Write $q=\log x$ coordinatewise. The Jacobian of the mean map
$q\mapsto\nabla_q\log\Phi(e^q)$ is $C$. Its image is the
relative interior of $\operatorname{conv}(S)$. For any mean in
this interior, minimizing $\log\Phi(e^q)-v\cdot q$ on $T$
is coercive, since the support has a positive margin in every
direction from $v$. The unique minimizer has the required mean.

For such $v$, the logarithm of the normalized local factor is
$$
 g(v)=\tfrac12\sum_i v_i\log v_i+\log\Phi(x)-v\cdot\log x,
 \qquad \mathbb E_xs=v.
$$
This is the factor in (7.11) after using a common scale for $x$
with $\Phi(x)=1$. Its Hessian as a quadratic form on $T$ is
$\frac12\operatorname{diag}(1/v_i)-C^{-1}$, by differentiation
of the Legendre transform. For $z\in T$,
$B\operatorname{diag}(1/v_i)z=z$, so the inverse of $B$ on
$T$ has the quadratic form $\operatorname{diag}(1/v_i)$.
The strict inequality $C<2B$ gives $C^{-1}>\frac12 B^{-1}$.
Thus $g$ is strictly concave in the relative interior. Its
continuous extension is concave on the closed domain. A factor
with any fixed positive mass $n$ is concave as well, since its
logarithm is $n g(m/n)+\frac32 n\log n$.

Run the exact coefficient check from this directory.

```sh
python3 check_concavity.py
```

## Upper bounds for the overlap objective

For a positive reference $x$, set
$b_i=\frac12\log(\mathbb E_xs_i)-\log x_i$.
The tangent inequality gives
$$
  g(v)\le \log\Phi(x)+\sum_i v_i b_i.
$$
Index the nine colour pairs by $i$. An edge $ij$ is allowed
when both colours differ. Choose a separate positive reference
$x^{(i)}$ with four coordinates for the four neighbours of each
$i$, and let $b_{ij}$ be its corresponding slope. If numbers
$y_i$ satisfy $y_i+y_j\ge b_{ij}+b_{ji}$ for each allowed
edge, symmetry of $m_{ij}$ and $\sum_j m_{ij}=5 n_i$ give
$$
 \log F(n)\le \sum_i n_i\big(\log\Phi(x^{(i)})+5y_i\big)
                    +\tfrac32\sum_i n_i\log n_i.
$$
This upper bound is convex as a function of the overlaps. Its
maximum on any overlap polytope is at a vertex. The references
may be chosen numerically, then rounded to positive rationals.
Only the dual inequalities and the final bound require certified
logarithms. This avoids solving the implicit equations at any
point of the verified polytope.
