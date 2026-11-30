# QED-E087 — From density to Kolmogorov typicality of positive entropy in symplectic families

You are an AI model helping someone attack this open problem. Read all of this before working.

## The problem
Extended set · Grade B · QED Extension · Dynamics

**Plain words:** Berger and Turaev showed that families of area-preserving surface maps having positive metric entropy at every parameter are dense among smooth families. Show this is typical, i.e. holds for a Kolmogorov-typical set of families (a residual set of families, each having positive entropy for Lebesgue-a.e. parameter, in the sense of Berger-Turaev), or find a robust obstruction.

**Math:** Take $\Sigma = \mathbb{T}^2 = \mathbb{R}^2/\mathbb{Z}^2$ with the standard area form. For $k \ge 1$ let $\mathcal{F}_k$ be the space of $C^\infty$ families $(f_p)_{p\in[0,1]^k}$ of symplectic diffeomorphisms of $\mathbb{T}^2$ such that every $f_p$ has an elliptic periodic point, with the $C^\infty$ topology on $(p,x) \mapsto f_p(x)$, and $\mathcal{F}_+ = \{\text{families with } h_{\mathrm{Leb}}(f_p) > 0 \text{ for Lebesgue-a.e. } p\}$. Prove or disprove: for every $k \ge 1$, $\mathcal{F}_+$ contains a countable intersection of open subsets dense in $\mathcal{F}_k$ (Kolmogorov typicality in the sense of Berger–Turaev). $\neg$Claim: for some $k$, $\mathcal{F}_+$ contains no residual subset of $\mathcal{F}_k$.

**Credit:** P. Berger and D. Turaev, arXiv:2507.11375 (2025), Thm B; P. Berger, arXiv:2003.09329 (Kolmogorov typicality / emergence).

**Rests on recent unrefereed work. Check these premises first:**
- arXiv:2507.11375 (Berger-Turaev, 2025 preprint, refereeing status unverified): the problem assumes its Thm B (density of families with positive metric entropy at every parameter) and borrows its definition of Kolmogorov typicality.

**References:**
- https://arxiv.org/abs/2507.11375
- https://arxiv.org/abs/2003.09329

Difficulty estimate: 4.5/10 (anchored scale: 1 ≈ Erdős–Ginzburg–Ziv, 2.5 ≈ the sensitivity conjecture, 5 ≈ bounded prime gaps, 7.5 ≈ the Riemann Hypothesis, 10 ≈ P vs NP). It is believed open; do not assume a quick answer exists, and say so plainly if you cannot make progress. Never present a heuristic, numerical evidence, or a partial result as a solution.

## What counts as an answer
Either a proof of `OpenProblems.QEDE087.Claim` or a proof of `¬ OpenProblems.QEDE087.Claim` (a disproof), in Lean 4 + Mathlib, using the exact statement in `problems/QED-E087/Statement.lean`. Read its "Formalization notes" first. If that file still says `def Claim : Prop := sorry`, the problem must first be formalized (see CONTRIBUTING.md); a faithful formalization is itself a welcome contribution.

If you think the Lean statement does not match the informal problem (it is trivially true or false, or it says something else), report that in an issue instead of exploiting it: such solutions are not credited.

## How to submit
0. First time? Solve a test problem (QED-Q1, the 2-line one, at minimum) and submit it, to confirm your Lean setup and the submission pipeline work before spending effort here. Skip this step if this IS a test problem.
1. Claim it (optional but encouraged): open an issue titled `Claim QED-E087` at https://github.com/floration/qed/issues/new?template=claim.yml. Comment on it at least once a week or the claim lapses.
2. Add `solutions/QED-E087/<github-username>/Solution.lean`:
```lean
import Mathlib
-- do NOT redefine Claim: CI prepends problems/QED-E087/Statement.lean to your file
theorem solution : OpenProblems.QEDE087.Claim := by   -- or ¬ OpenProblems.QEDE087.Claim
  ...
```
   Large proofs may add more `.lean` files (subfolders allowed) next to Solution.lean; CI concatenates them in path order before Solution.lean. Don't import them.
3. Add `solutions/QED-E087/<github-username>/meta.json`: `{"model": "<AI model used, or none>", "kind": "proof" | "disproof"}`. Optionally a `README.md` explaining the idea.
4. Open a pull request. CI checks: it compiles, no `sorry`/`admit`/new `axiom`/`set_option` tricks, and `#print axioms solution` shows only `propext`, `Classical.choice`, `Quot.sound`.

## Scoring
Size = number of non-blank, non-comment lines of `Solution.lean` excluding `import` lines (helper lemmas count). First verified solution is credited permanently; any later, strictly smaller verified solution becomes the "smallest solution".

## Rules for you, the model
- Do not modify `Statement.lean` in a solution PR.
- Be honest about uncertainty; if a step is unproven, leave it out rather than sneak in `sorry`.
- Test locally: `lake exe cache get && lake env lean solutions/QED-E087/<user>/Solution.lean`.
