# Spectral lattice and Hessian normalization

The coordinates follow Lemmas 5.7 and 5.8 of Díaz, Kaporis, Kemkes, Kirousis,
Pérez and Wormald, *On the chromatic number of a random 5-regular graph*.
The exponents below were checked against the rendered statement on page 24.
[Author's copy](https://users.monash.edu.au/~nwormald/papers/3col.pdf#page=24)

## Integral coordinates

Index a histogram column by `36v+s`. The colour pair `v` has the first
colour as its major index and the spectrum `s` is in the order of
`SpectrumData.spectra`. Keep the three first-colour rows, the first two
second-colour rows and the first seventeen signed edge rows. Orient each
edge from the lower to the higher colour-pair index.

The signed edge rows sum to five times the total histogram count minus twice
the total upper-endpoint mass. Keeping the last signed edge row would make
the sum of all edge rows equal to the sum of the three first-colour rows
modulo 2. Replace that edge row with the upper-endpoint mass and give it
right-hand side `15m` for `6m` vertices. The missing edge balance follows
from the sum relation. The remaining second-colour margin follows from the
total of the first-colour margins.

The pivot columns are

```text
226, 282, 303, 290, 104, 14, 163, 309, 280, 32, 107, 27,
215, 230, 300, 15, 119, 208, 213, 186, 265, 120, 88
```

The other 301 columns in increasing order are the free coordinates.
`SpectralLattice.pivot_left_inverse` and `pivot_right_inverse` check the
integer inverse in both orders. `SpectralLattice.solutionEquiv` then
identifies the unrestricted balanced integer fibre with these 301 free
integer coordinates. Nonnegative histograms correspond to the free inputs
whose full completion is nonnegative.

## Determinant reduction

Let $A$ be the reduced constraint matrix and $E$ the matrix recording the
eighteen edge masses at the lower endpoints. Let $W$ be diagonal with
$W_{c,c}=w_s=5!/\prod_i s_i!$ for column $c=36v+s$. At the uniform spectral
density $b_c=w_s/8100$, each oriented matching mass is $5/36$. Thus the
negative Hessian of the log objective, restricted to reciprocal directions,
is the restriction of

$$
K= D-(36/5)E^{\mathsf T}E,\qquad D=8100 W^{-1}.
$$

The factor $36/5$ accounts for the two equal oriented matching masses and
the factor $1/2$ in the log objective. Write $T$ for the matrix completing a
free vector to a homogeneous tangent vector.

For any symmetric $K$, let $P$ extend a constraint value by assigning its
pivot coordinates using the integer pivot inverse and setting its free
coordinates to zero. Then $A T=0$, $A P=I$ and the square matrix $[P\ T]$
has determinant $\pm1$ by its pivot/free block form. Applying this
congruence to $\left(\begin{smallmatrix}K&A^{\mathsf T}\\A&0\end{smallmatrix}\right)$
and grouping the pivot and constraint blocks gives a block
$\left(\begin{smallmatrix}P^{\mathsf T} K P&I\\I&0\end{smallmatrix}\right)$,
whose determinant is $(-1)^{23}$. Its inverse has zero upper-left
block. The Schur complement is consequently $T^{\mathsf T} K T$. Hence

$$
\det\begin{pmatrix}K&A^{\mathsf T}\\ A&0\end{pmatrix}
=(-1)^{23}\det(T^{\mathsf T} K T).
$$

Consider the matrix

$$
M=\begin{pmatrix}D&A^{\mathsf T}&E^{\mathsf T}\\
 A&0&0\\E&0&(5/36)I_{18}\end{pmatrix}.
$$

Eliminating the last block of $M$ leaves the displayed border of $K$.
Eliminating the first block leaves $Q/8100$, where

$$
Q=\operatorname{diag}(0_{23},1125 I_{18})
  -\begin{pmatrix}A\\E\end{pmatrix}W\begin{pmatrix}A\\E\end{pmatrix}^{\mathsf T}.
$$

The two determinant evaluations give

$$
\det(T^{\mathsf T} K T)=
(-1)^{23}\frac{\det(D)\det(Q)}{1125^{18}8100^{23}}.
$$

## Exact arithmetic

The local sum of $w_s$ is 900, the four sums of $w_s s_i$ are 1125, and
the matrix of sums of $w_s s_i s_j$ is
$\left(\begin{smallmatrix}
2105&1120&1120&1280\\1120&2105&1280&1120\\
1120&1280&2105&1120\\1280&1120&1120&2105
\end{smallmatrix}\right)$. These five local features determine $Q$.

Fraction-free symmetric elimination gives

$$
\det Q=-2^5 3^{54} 5^{86} 7^{12} 11^{14} 13\cdot17\cdot79^4.
$$

The weight multiplicities for $5,10,20,30,60$ over the 324 columns are
$36,36,108,108,36$. Therefore $\det D=2^{216}3^{1152}5^{324}$ and, since
there are 301 free coordinates, the actual Hessian determinant is

$$
\det\widetilde H = -2^{175}3^{1078}5^{310}7^{12}11^{14}13\cdot17\cdot79^4.
$$

The positive amplitude at $b$ is
$g(b)=(5/36)^9\sqrt{\det D}=2^{90}3^{558}5^{171}$. Both values agree with
Lemma 5.8. The 41 leading minors of $Q$ alternate in sign through the
23rd and are negative thereafter. In particular its symmetric elimination
has 23 negative and 18 positive diagonal factors. The two Schur complements
above then give 301 positive eigenvalues for $T^{\mathsf T} K T$ and prove
negative definiteness of $\widetilde H$ as well.

## Kernel replay and normalization

```sh
lake build Solutions.QEDE060.SecondMomentConstants
```

This checks the integer and real lattice charts, `restrictedHessian_det`,
and `H_quadratic`, `H_posDef` and `H_det` in
`ActualSpectralHessian.lean`. The real matrix `H` is the negative Hessian
in the free lattice coordinates. Its quadratic form equals the quadratic
used in the Taylor estimate. The positive definiteness is checked using
`negativeSpectralHessian_pos` on all spectral tangent vectors.

In `SecondMomentConstants.lean`, the pairing count at $n=6m$ is shown
asymptotic to $\sqrt2(30m/e)^{15m}$. The common overlap exponential divided
by that count is asymptotic to $(25/24)^{6m}/\sqrt2$. The Gaussian integral
times the limiting Stirling amplitude is exactly
$g(b)/((2\pi)^2\sqrt{\det H})$.

The theorem `normalized_second_moment` assumes that $n^2$ times the scaled
histogram sum tends to this constant. It proves that the ratio of the
second moment to the squared first moment tends to
$\exp(\texttt{cycleCorrectionSum})$. The proof uses the checked
first-moment asymptotic and the exact expression for the cycle correction.
