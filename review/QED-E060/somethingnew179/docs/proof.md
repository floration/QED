# Three-colourability of random 5-regular graphs

Let $G_n$ be uniform over the labelled simple 5-regular graphs on $[n]$. As $n$ tends to infinity through even integers,

$$
\Pr(G_n\text{ admits a proper }3\text{-colouring})\longrightarrow 1.
$$

The proof follows the second-moment and small-subgraph conditioning approach of Díaz, Kaporis, Kemkes, Kirousis, Pérez and Wormald. Their Theorem 1.1 uses a hypothesis on the global maximum of an overlap objective. The proof here establishes that maximum with a finite certificate and verifies the probabilistic argument in Lean. [Díaz et al., J. Graph Theory 61 (2009), 157–191](https://doi.org/10.1002/jgt.20369), [author copy](https://users.monash.edu.au/~nwormald/papers/3col.pdf), [formal statement](../Solutions/QEDE060/Model.lean)

## The configuration model and first moment

Give each vertex five labelled half-edges and match the $5n$ half-edges uniformly in pairs. A matched pair gives an edge between its two vertices. Every labelled simple 5-regular graph arises from exactly $(5!)^n$ matchings, so conditioning on simplicity gives the desired uniform model. Simplicity is the event that there are neither loops nor pairs of parallel edges. These two counts converge jointly to independent Poisson variables of means 2 and 4, so the probability of simplicity tends to $e^{-6}$. It suffices to show that the probability of a simple configuration with no proper 3-colouring tends to zero. [Pairing counts](../Solutions/QEDE060/Pairings.lean), [simplicity limit](../Solutions/QEDE060/EvenConfigurationLimits.lean)

Set $N=6m$ for the moment calculations. Let $Y$ count balanced locally rainbow colourings of the configuration on $N$ vertices. The three colour classes each have size $N/3$, and each vertex sees both other colours among its neighbours. Fix the classes and choose, at each vertex, the slots whose mates lie in the next colour class in cyclic order. The choices have generating polynomial $P(z)=(1+z)^5-1-z^5$. In each class exactly $5N/6$ half-edges must go forward. The corresponding forward and backward slots between each pair of classes can then be matched arbitrarily. With $T_N=(5N)!/(2^{5N/2}(5N/2)!)$ and $C_N=[z^{5N/6}]P(z)^{N/3}$, the exact count and its asymptotic are

$$
\mathbb E Y
=\frac{N!}{((N/3)!)^3}\frac{C_N^3((5N/6)!)^3}{T_N}
\sim \frac{135\sqrt{5}}{11\pi\sqrt{11}\,N}\left(\frac{25}{24}\right)^{N/2}.
$$

The coefficient estimate follows from Fourier inversion and a Gaussian limit near the origin. Stirling's formula yields the displayed constant. [Exact count](../Solutions/QEDE060/BalancedFirstMoment.lean), [coefficient limit](../Solutions/QEDE060/FirstMomentCoefficientAsymptotic.lean), [first-moment asymptotic](../Solutions/QEDE060/FirstMomentAsymptotic.lean)

## The overlap maximum

To count $Y^2$, label a vertex by its ordered colour pair $p$ and by its spectrum $s$, the numbers of its five neighbours in the four colour-pair classes that differ from $p$ in both coordinates. There are 36 allowed spectra. Each satisfies the two rainbow conditions, one for each colouring. Write $h_{p,s}$ for the multiplicities and $w_s=5!/\prod_i s_i!$. A feasible histogram has balanced colour margins and reciprocal half-edge counts $M_{pq}=M_{qp}$. Its contribution to $T_N\mathbb E Y^2$ is

$$
\frac{N!}{\prod_{p,s}h_{p,s}!}
\prod_{p,s}w_s^{h_{p,s}}\prod_{\{p,q\}}M_{pq}!,
$$

where the last product runs over unordered compatible colour pairs. The factors count assignments of labels to vertices, assignments of the slots at each vertex, and bijections between the two half-edge sets of each type. Normalize by putting $d_{p,s}=h_{p,s}/N$, $x_p=\sum_s d_{p,s}$, and $e_{pq}=M_{pq}/N$. The exponential dependence on the histogram is governed by

$$
f(d)=\sum_{p,s}d_{p,s}\log\frac{w_s}{d_{p,s}}
      +\frac12\sum_{p,q} e_{pq}\log e_{pq},
$$

with continuous values at zero. The matrix $x$ has row and column sums $1/3$. Maximizing $f$ over feasible arrays with given $x$ defines the logarithmic overlap objective of Díaz et al. The uniform spectrum array is $d^*_{p,s}=w_s/8100$, with $x_p^*=1/9$ and $e_{pq}^*=5/36$ on compatible pairs. [Histogram count](../Solutions/QEDE060/BalancedSecondMoment.lean), [exponent](../Solutions/QEDE060/HistogramObjective.lean), [overlap objective](../Solutions/QEDE060/OverlapObjective.lean)

The cover begins with the entire overlap domain modulo colour symmetry. By the Birkhoff theorem, each $x$ is a convex combination of the six permutation matrices scaled by $1/3$. The sums of the three even and the three odd vertices agree. Shifting the corresponding weights therefore makes at least one even weight zero while preserving nonnegativity and $x$. Row permutations, column permutations, and transposition allow the weights within each parity class to be sorted independently. The resulting sorted weights form the image of a single four-dimensional simplex. Every overlap has a representative in that simplex, and the objective is invariant under the symmetries used to obtain it. [Simplex reduction](../Solutions/QEDE060/OverlapSimplex.lean), [symmetry](../Solutions/QEDE060/OverlapSymmetry.lean)

For each strict leaf the certificate supplies a positive reference vector for each colour pair and rational potentials. Write $\Phi(u)=\sum_s w_s\prod_i u_i^{s_i}$. Concavity of $z\mapsto\Phi(\sqrt{z_1},\ldots,\sqrt{z_4})^{2/5}$ on the positive orthant gives a tangent inequality. Combining it with the entropy bound and the potential inequalities checked on each compatible edge gives an upper bound valid for every spectrum array over $x$ of the form

$$
f(d)\le \sum_p a_p x_p+\frac32\sum_p x_p\log x_p.
$$

This bound is convex as a function of $x$. An upper bound strictly below $f(d^*)$ at the five vertices of a leaf therefore holds throughout that leaf, including its boundary. All vertex and potential comparisons use outward-rounded logarithm enclosures and exact integer arithmetic. [Partition concavity](../Solutions/QEDE060/FactorConcavity.lean), [tangent bound](../Solutions/QEDE060/FactorTangent.lean), [vertex checks](../Solutions/QEDE060/VertexCertificate.lean)

The other leaves lie in the neighbourhood $\max_p|x_p-1/9|\le10^{-7}$, as checked at their vertices. There a quantitative Gibbs bound gives strict quadratic loss for nonuniform edge masses near $e^*$. For a point farther away in the same overlap fibre, a segment from an explicit feasible affine witness crosses the boundary of the edge neighbourhood. The concave upper bound along that segment gives strict loss there as well. At uniform edge masses, equality in the entropy bound singles out $d^*$. These estimates control all feasible spectra above the near-uniform leaves. [Local maximum](../Solutions/QEDE060/LocalOverlapMaximum.lean), [uniqueness](../Solutions/QEDE060/UniformSpectralUniqueness.lean)

Each internal certificate node bisects a simplex along an edge at its exact midpoint, and its two children have union equal to the parent simplex. Induction therefore propagates the leaf conclusions to every point of the initial simplex. The complete checked tree has 47,658 splits, 47,245 strict leaves and 414 near-uniform leaves. The certificate establishes the unique global maximum over the continuum, including feasible points on faces of the overlap domain. [Cover soundness](../Solutions/QEDE060/CoverCheck.lean), [certificate archive](../research/qed-e060/GLOBAL_COVER.jsonl.gz), [kernel joins](../Solutions/QEDE060/KernelCoverGlue.lean)

## The second moment and short cycles

Compactness and uniqueness give an exponential gap outside each fixed neighbourhood of $d^*$. Near $d^*$, the histogram constraints admit an integral chart with 301 free coordinates. The negative Hessian is positive definite in that chart. Its determinant, the Stirling amplitude, and the Gaussian lattice limit give

$$
\frac{\mathbb E Y^2}{(\mathbb E Y)^2}\longrightarrow
R=\exp\left(\sum_{k\ge1}\lambda_k\delta_k^2\right),\qquad
\lambda_k=\frac{4^k}{2k},\quad
\delta_k=(1/15)^k+2(-1/5)^k+2(-1/3)^k.
$$

Here $\lambda_k$ is the limiting mean of the number of cycles of length $k$, counting loops and unordered pairs of parallel edges at lengths 1 and 2. Under weighting by $Y/\mathbb E Y$, the limiting cycle means are $\lambda_k(1+\delta_k)$. Disjoint cycle placements give the products of these means. The tilted count uses the six-state transition matrix on ordered pairs of distinct colours, with local slot counts 7 or 8 according as the two cycle neighbours have equal or different colours. Intersecting families of distinct cycles have more edges than vertices in at least one component, and their total contribution vanishes in both laws. Mixed factorial moments then give the joint Poisson cell limits. [Lattice and Hessian](../Solutions/QEDE060/ActualSpectralHessian.lean), [Laplace limit](../Solutions/QEDE060/SecondMomentLaplace.lean), [cycle rates](../Solutions/QEDE060/CycleParameters.lean), [ordinary cells](../Solutions/QEDE060/OrdinaryCycleCells.lean), [tilted cells](../Solutions/QEDE060/TiltedCycleCells.lean)

For finitely many cycle lengths, the likelihood ratio of the two product Poisson laws at a cell $(c_k)$ is $\prod_k e^{-\lambda_k\delta_k}(1+\delta_k)^{c_k}$, with $0^0=1$. Its second moment under the ordinary limiting law is $\exp(\sum_k\lambda_k\delta_k^2)$ over those lengths. Small-subgraph conditioning uses these likelihood ratios on finite sets of cells to approximate $Y/\mathbb E Y$ in mean square. Increasing the finite sets and the number of lengths exhausts the second moment $R$. On simple cells the likelihood ratio is positive. Its inverse moment restricted to those cells is uniformly bounded in the length cutoff $K$. The varying factor is $\exp(\sum_{k=3}^{K}\lambda_k\delta_k^2/(1+\delta_k))$, and $1+\delta_k\ge1/2$ for $k\ge3$. Consequently, simple cells with likelihood ratio below $\varepsilon$ have total mass $O(\varepsilon)$. On a simple cell with likelihood ratio above $\varepsilon$, a zero count incurs squared error at least $\varepsilon^2$. The two estimates and the mean-square approximation give $\Pr(Y=0\text{ and the pairing is simple})\to0$. [Inverse-moment bound](../Solutions/QEDE060/PoissonCellMoments.lean), [application at multiples of six](../Solutions/QEDE060/ResidueZero.lean)

## The other even orders

At order $N$, sample a fixed ordered list of edges and require a prescribed unordered colour pair on each mark. In a balanced colouring each of the three edge types occupies one third of the edges. The marked first moment thus has factor $3^{-j}$ for $j$ marks sampled with replacement. The marked second moment has asymptotic factor $9^{-j}$ because the histograms concentrate near $d^*$, where each required type in both colourings has frequency $1/9$. The factors cancel upon normalization, and the cycle cell limits give the same vanishing failure probability. Passing to ordered oriented disjoint pairs costs an asymptotic factor of one after accounting for the orientations. [Marked conditioning](../Solutions/QEDE060/MarkedConditioning.lean), [sampling transfer](../Solutions/QEDE060/OrientedMarkedConfigurations.lean), [marked limits](../Solutions/QEDE060/MarkedSurgeryLimits.lean)

To reach $N+2$, split four marked edges into two groups of two. Delete each marked edge and join its two endpoints to the new vertex assigned to its group. Join the new vertices by a central edge. Requiring types $\{0,1\}$ and $\{0,2\}$ on the two groups allows the new vertices to receive colours 2 and 1, respectively. Two such insertions use eight marks and give order $N+4$. With the central edges prescribed, the insertion is reversible outside local exceptions of probability $O(N^{-1})$, which include repeated old endpoints and edges that would create a duplicate upon reversal. A relabelling and counting argument then transfers the vanishing failure probability from the centered model to the uniform pairing model. The three residue limits together cover all even orders. [Unconditioning](../Solutions/QEDE060/CenteredConfigurationLimits.lean), [order $N+2$](../Solutions/QEDE060/ResidueTwo.lean), [order $N+4$](../Solutions/QEDE060/ResidueFour.lean)

The final theorem applies the proof for an accepted cover to the cover acceptance theorem produced by the complete Lean kernel replay. [Proof assembly](../Solutions/QEDE060/Proof.lean), [final claim](../research/qed-e060/VerifiedClaim.lean), [verification](verification.md)
