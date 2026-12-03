# The maximum hypothesis of Díaz et al.

Hypothesis 1.1 in Díaz, Kaporis, Kemkes, Kirousis, Pérez and
Wormald asks whether the four-variable overlap objective has its
unique global maximum at the uniform overlap. The proof below
certifies that maximum and its uniqueness. By their Theorem 1.1,
a uniformly random labelled simple 5-regular graph has chromatic
number 3 with probability tending to 1 as the even vertex count
tends to infinity. [Díaz et al., 2009](https://doi.org/10.1002/jgt.20369) ·
[Full text, §§1 and 7](https://users.monash.edu.au/~nwormald/papers/3col.pdf) ·
[Kemkes, Pérez-Giménez and Wormald, 2010](https://doi.org/10.1016/j.aim.2009.08.006) ·
[Prove2Me QED-E060](https://prove2.me/missions/QED-E060%3A%20Is%20a%20random%205-regular%20graph%203-colourable%3F)

## The nine overlaps reduce to one simplex

The overlap matrix has nonnegative entries and all row and column
sums equal to $1/3$. By the Birkhoff theorem it is a convex
combination of the six permutation matrices scaled by $1/3$.
The sum of the three even permutation vertices equals the sum of
the three odd ones. Subtract the smallest even weight from all
even weights and add it to all odd weights. This leaves the
overlap matrix unchanged and preserves nonnegativity.

Each permutation vertex has a feasible spectrum array. At a
nonzero color pair, its two nonzero neighbors occupy opposite
positions in the local two-by-two array. Give equal mass to the
spectra with counts 2 and 3 along those positions and counts 3
and 2. Each of the two resulting edge masses is $5/6$, so the
array is symmetric in the required edge masses. Convex mixtures
give feasibility for every overlap in the domain.

The objective is invariant under row and column permutations and
transpose. These operations realize independent permutations
of the three even and the three odd vertices. To see this, write
the even permutations as $r^i$ and the odds as $r^i s$, with
$r=(123)$, $s=(12)$. Left and right multiplication by $r$
act on the two index triples by shifts $(1,1)$ and $(1,-1)$.
These generate independent shifts. Transpose, which inverts the
permutation, reverses the even indices and fixes the odds.
Conjugation by $s$ reverses both, so one can reverse each triple
independently. The objective invariance follows directly from
(7.3)–(7.6) by relabelling color pairs and the rows and columns of
their spectra.

We may therefore sort the even and odd weights separately as
$0\le a\le b$ and $0\le c\le d\le e$, respectively. The
sorted region is the simplex with vertices given by uniform
weights on the following subsets of permutation vertices.

| Even triple | Odd triple |
| --- | --- |
| Last two | |
| Last one | |
| | All three |
| | Last two |
| | Last one |

Indeed, the coefficients of these five vertices in a convex
combination are $2a,b-a,3c,2(d-c),e-d$. They sum to one.

## Strict upper bounds on a simplex

For fixed overlap $n$, the spectra in (7.6) may be optimized
independently at each color pair after the symmetric edge masses
$m$ have been fixed. With $d_s=n_i p_s$ and
$v_i=\mathbb E_p s=(m_{ij}/n_i)_j$, the spectrum entropy
contribution is $n_i\sum_s p_s\log(w_s/p_s)-n_i\log n_i$.
Its maximum over distributions with mean $v_i$ is given by the
exponential family in [the concavity proof](CONCAVITY.md). Including
the powers of the edge masses in (7.6) gives the objective in
[the explicit local proof](LOCAL_PEAK.md). Values at zero masses
follow by continuity, or by mixing the feasible spectral variables
with the uniform array and taking limits in (7.6).

Choose an arbitrary positive reference at each color pair and
rescale it to a vector $X_i$ of positive integers. Let
$P_i=\Phi(X_i)$ and $N_{ij}$ be its unnormalized first moment
for the edge to neighbor $j$. A sufficient condition for the
affine-envelope estimate in the concavity proof, with coefficients
$a_i=(5W_i-3\log P_i)/2$, is
$$
 W_i+W_j\ge \log N_{ij}+\log N_{ji}
                   -2\log X_{ij}-2\log X_{ji}
$$
for every allowed edge. The verifier rounds the right-hand side
upward, chooses a tentative $W$, increases every entry by half
the largest shortfall rounded upward, then checks every inequality.
For the given reference this gives
$$
 \log F(n)\le \sum_i n_i a_i+\tfrac32\sum_i n_i\log n_i.
$$
The right-hand side is convex. The strict comparison with the
uniform value therefore needs to hold only at every vertex of
the current simplex. The uniform value used in the comparison is
$\log900+\frac52\log(5/4)-\frac32\log9$.

The checker starts with the sorted simplex and exact integer vertex
coordinates over denominator 6 for the permutation weights. An
edge bisection replaces one endpoint with its midpoint in each
child. The two children cover the parent. Coordinates remain exact
integers over a common denominator after doubling. Each leaf is
accepted by a strict envelope at all five vertices, or because all
its vertices satisfy the bounds in the local proof. The latter
condition allows the unique equality at the uniform point. The
algorithm succeeds only once the stack of simplices is empty.

The numerical optimizer supplies references. Its floating-point
values determine neither the upper bounds nor the covering. In
particular, the checker computes each partition polynomial and
first moment as integers at the exact binary rational references
returned by the optimizer. Every comparison uses fixed-point
logarithm bounds and integer arithmetic. An optimizer failure only
requires retaining the previous envelope or subdividing further.

## The logarithm enclosure

For a positive integer $a$, use $a=2^k r$ with
$1\le r<2$, and set $z=(r-1)/(r+1)$. For $\log 2$ use
$z=1/3$. In either case,
$$
 \log\frac{1+z}{1-z}=2\sum_{j=0}^{47}\frac{z^{2j+1}}{2j+1}+R,
 \qquad 0\le R\le \frac{2(1/3)^{97}}{97(1-1/9)}<10^{-45}.
$$
The integer computation uses scale $T=10^{45}$. It rounds
$Tz$ down to $a_0$, rounds $a_0^2/T$ down,
and successively rounds down each scaled product by that square to
obtain lower bounds on the scaled odd powers. The squared
value has error less than $1+2/3<2$ in scaled units. If an
odd power has error at most two, the next error is bounded by
$1+(1/9)\cdot2+(1/3)\cdot2<2$, so all odd powers have error
less than two. The floor after division by $2j+1$ adds less
than one. The total log error is thus less than $6\cdot48+1$
units at scale $T$. Add the enclosure of $k\log2$ and round
outward to scale $10^{34}$. Differences of integer logarithms
then enclose the logarithms of positive rational overlaps.

## Reproduction

Run the following commands with Python and NumPy from this directory.

```sh
python3 check_concavity.py
python3 check_local_peak.py
python3 certify_global.py
```

The completed run visited 95,317 simplices. It certified 47,245
leaves by strict upper envelopes and 414 by the explicit local
proof. The maximum subdivision depth was 95.
[Run transcript](CERTIFICATION.log)

The stored archive includes the exact integer inputs for the Lean checker.
From the project root, run the checker with these commands.

```sh
lake build Solutions.QEDE060.CoverCheck
gzip -dc research/qed-e060/GLOBAL_COVER.jsonl.gz |
  lake env lean --run research/qed-e060/ReplayCover.lean
```

The Lean evaluation completed in 26 minutes 46 seconds on arm64 macOS and
reported 47,658 splits, 47,245 strict leaves and 414 local leaves. The
separate kernel replay assembles a theorem from independently checked
portions of the same archive. [Kernel replay](../../docs/verification.md)
