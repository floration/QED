# An explicit neighborhood of the uniform maximizer

Let $n$ be the matrix of nine overlaps in the Díaz et al.
formulation. Let $m$ have one coordinate per allowed undirected
edge between color pairs, with $m_{ij}=m_{ji}$. Write
$n_i=\frac15\sum_j m_{ij}$ and $v_i=(m_{ij}/n_i)_j$, a row
vector of total 5. For the function $g$ of [the local factor
certificate](CONCAVITY.md), the log objective is
$$
 f(m)=\sum_i n_i g(v_i)+\tfrac32\sum_i n_i\log n_i .
$$
The uniform point has $n_i^0=1/9$, $m_{ij}^0=5/36$, and
$v^0=(5/4,5/4,5/4,5/4)$. This note proves that $F(n)<F(n^0)$
for every $n\ne n^0$ with $\max_i|n_i-n_i^0|\le10^{-7}$.

## The Hessian at the uniform point

Let $u$ be an edge-coordinate direction preserving the overlap
row and column sums. Write $d_i=\frac15\sum_j u_{ij}$ and
$z_i=(u_{ij})_j-v^0 d_i$. With $C_0$ the spectrum covariance at
uniform reference and $A_0=C_0^{-1}-\frac25 I$ on the row
tangent space, the negative Hessian is
$$
 -D^2f(m^0)[u,u]=9\sum_i z_i^\top A_0 z_i
                        -\tfrac{27}{2}\sum_i d_i^2.
$$
The first derivative at the uniform point vanishes on these
directions because all edge coordinates have the same derivative
and their sum is fixed. The rational checker verifies that the
displayed quadratic form is greater than $\frac25\|u\|_2^2$ for
nonzero $u$. It forms a basis for the 13-dimensional tangent
space by row reduction and checks the pivots of the shifted matrix
by symmetric elimination. To compute the inverse-covariance form
on a vector of zero sum, it uses the first three components and
the inverse of the three-by-three principal submatrix of $C_0$.
The checker also gives the three nonzero covariance eigenvalues
$11/12,11/12,229/180$.

```sh
python3 check_local_peak.py
```

## Uniform bounds on a ball in the edge variables

Suppose $\|m-m^0\|_2\le10^{-5}$. Every edge deviation is at most
$10^{-5}$. Consequently $|n_i-1/9|\le8\cdot10^{-6}$,
$|1/n_i-9|<10^{-3}$, and $\|v_i-v^0\|_2<4\cdot10^{-4}$.
The last bound uses that $v^0(n_i-n_i^0)$, in each component,
is the average edge deviation at $i$. This ball lies in the
interior of all local spectrum domains. For instance, the four
distributions supported on individual permutations of $(2,1,1,1)$
have a tetrahedral mean domain around $v^0$, and all coordinates
of $v_i$ exceed 1.

Let $q$ be the log-reference vector for any such mean, centered
to have sum zero. In the region $\|q\|_2\le1/2000$, the weights
of the spectrum distribution relative to their uniform-reference
values lie between $e^{-1/200}$ and $e^{1/200}$, since
$\|s-t\|_2\le10$ for any two spectra. The covariance has the
same bounds relative to $C_0$, by expressing a variance as the
minimum quadratic error over constants. If the norm of the
log-reference for $v_i$ were at least $1/2000$, the mean
deviation in its radial direction would be at least
$(11/12)e^{-1/200}/2000>4\cdot10^{-4}$, by integrating the
covariance along the first $1/2000$ of that ray. The radial mean
is nondecreasing along the remainder of the ray. This proves that
the log-reference is in the indicated ball.

Thus $A_i=C_i^{-1}-\frac12\operatorname{diag}(1/v_{ij})$ differs
from $A_0$ by less than $0.007$ in operator norm on the row
tangent space. Indeed the inverse covariance difference is at
most $(e^{1/200}-1)\cdot12/11<0.006$, and the change in
$\frac12\operatorname{diag}(1/v_{ij})$ is less than $0.001$.
Also $\|A_0\|<0.7$. For a unit edge-coordinate direction, put
$w_i=(v_i-v^0)d_i$. By Cauchy–Schwarz, $\|d\|_2<0.6$ and
$\|w\|_2<0.00024$. The stacked vector $z$ has norm at most
$\sqrt2$, since it is obtained by subtracting the mean in
each row and each edge occurs in two rows. The negative Hessian
at $m$ is
$$
  \sum_i n_i^{-1}(z_i-w_i)^\top A_i(z_i-w_i)
                           -\tfrac32\sum_i n_i^{-1}d_i^2 .
$$
Its difference from the uniform form in a unit direction is
less than
$$
  2(9.001\cdot0.007+0.001\cdot0.7)
   +9.001\cdot0.707(2\cdot1.415\cdot0.00024+0.00024^2)
   +\tfrac32\cdot0.001\cdot0.6^2 < 0.135.
$$
The negative Hessian consequently lies between $1/4$ and $14$
on unit directions in this ball. The upper bound follows directly
from $9.001\cdot0.707(1.415+0.00024)^2<14$, after dropping the
negative entropy contribution.

## Excluding all edge distributions over nearby overlaps

Fix $h=n-n^0$ with $\|h\|_\infty\le10^{-7}$. Since the
overlap perturbation has zero row and column sums, the adjacency
matrix of allowed color-pair edges sends $h$ to $h$. The
point $m^*_{ij}=m^0_{ij}+h_i+h_j$ is therefore feasible for
$n$ and satisfies $\|m^*-m^0\|_2^2=5\|h\|_2^2\le45\cdot10^{-14}$.
The Hessian bounds and vanishing first derivative imply
$$
 f(m^*)\ge f(m^0)-7\cdot45\cdot10^{-14},\qquad
 f(m)\le f(m^0)-\tfrac18\cdot10^{-10}
       \quad\text{if }\|m-m^0\|_2=10^{-5}.
$$
The first lower bound exceeds the second upper bound. On the
fixed-overlap fiber, $f$ is concave by the local factor proof.
Any feasible $m$ outside the ball is separated from $m^*$
by a point on the sphere and therefore has lower value than
$m^*$. Inside the ball, strict concavity and stationarity show
that only $m^0$ can attain $f(m^0)$. This proves the claimed
explicit neighborhood bound.
