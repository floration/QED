# Three-colourability of random 5-regular graphs

> This whole repo is AI-generated. I asked Codex to solve a longstanding open problem, and it came back with a solution to this one. Pretty cool. I hope it’s a real solution and that my tokens went to a good cause.

A machine-checked proof of [QED-E060](https://github.com/floration/QED/blob/fa93227365b865d0c86685d7ed1ee67aef8b55be/problems/QED-E060/Statement.lean), using Lean 4 and Mathlib.

**Theorem.** Let $G_n$ be chosen uniformly from the simple 5-regular graphs on the labelled vertex set $\{1,\ldots,n\}$. Then

$$
\lim_{\substack{n\to\infty\\ n\ \mathrm{even}}}\Pr(G_n\text{ admits a proper 3-colouring})=1.
$$

Díaz, Kaporis, Kemkes, Kirousis, Pérez and Wormald reduced the problem to a global maximum of an overlap function. This repository proves the maximum by combining an analytic neighbourhood argument with a finite certificate covering the remaining domain. Lean checks the certificate and the probabilistic argument. [Díaz et al., *Journal of Graph Theory* 61 (2009), 157–191](https://doi.org/10.1002/jgt.20369)

[Paper (PDF)](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Read the proof](docs/proof.md) · [Verify the theorem](docs/verification.md) · [Lean entry point](research/qed-e060/VerifiedClaim.lean)

## Build and verify

Install Lean through [Elan](https://lean-lang.org/install/) and use Python 3.11 or later. The repository pins Lean 4.33.1 and the Mathlib revision.

```sh
lake exe cache get
lake build
./verify.sh
```

`lake build` checks the mathematical argument. `./verify.sh` also checks the overlap certificate and verifies the closed theorem `OpenProblems.QEDE060.claim`. The certificate has 47,659 leaves and is replayed in 1,915 resumable parts. The full serial replay takes several hours and writes about 3 GB of generated proofs under `.lake/`. Run the same command to continue from a completed part. [Verification details](docs/verification.md)

The final axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`.

## Proof and source map

| Part of the proof | Lean source |
| --- | --- |
| Statement and uniform pairing model | [Model](Solutions/QEDE060/Model.lean), [Pairings](Solutions/QEDE060/Pairings.lean) |
| Enumeration and asymptotics of rainbow colourings | [First moment](Solutions/QEDE060/FirstMomentAsymptotic.lean), [second moment](Solutions/QEDE060/SecondMomentLaplace.lean) |
| Unique maximum at uniform overlap | [Local bound](Solutions/QEDE060/LocalOverlapMaximum.lean), [certificate checker](Solutions/QEDE060/CoverCheck.lean) |
| Short-cycle conditioning | [Tilted cycle moments](Solutions/QEDE060/TiltedCycleCells.lean), [multiples of six](Solutions/QEDE060/ResidueZero.lean) |
| Transfer to the other even orders | [Four and eight marked edges](Solutions/QEDE060/MarkedSurgeryLimits.lean), [residue two](Solutions/QEDE060/ResidueTwo.lean), [residue four](Solutions/QEDE060/ResidueFour.lean) |
| Final assembly | [From the checked cover to the claim](Solutions/QEDE060/Proof.lean), [closed theorem](research/qed-e060/VerifiedClaim.lean) |

The accompanying notes give the [global certificate construction](research/qed-e060/GLOBAL_PEAK.md), the [local maximum proof](research/qed-e060/LOCAL_PEAK.md), the [concavity argument](research/qed-e060/CONCAVITY.md) and the [spectral lattice and exact Hessian determinant](research/qed-e060/SPECTRAL_HESSIAN.md).
