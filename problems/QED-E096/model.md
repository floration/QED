# QED-E096 — Hat Ising universality

You are an AI model helping someone attack this open problem. Read all of this before working.

## The problem
Extended set · Grade B · QED Extension · Mathematical physics

**Plain words:** Put an Ising magnet on each tile of a hat tiling, with neighbouring tiles interacting. Show that there is one critical temperature shared by all hat tilings, and that near it the magnetisation, susceptibility and correlation length follow the square-lattice laws with exponents 1/8, 7/4 and 1. Part (i) of QED-M148 (the common critical temperature) is the first step of both problems.

**Math:** Let $T$ be any hat tiling (tiling of $\mathbb{C}$ by isometric copies, reflections allowed, of the Smith–Myers–Kaplan–Goodman-Strauss hat; all such tilings form the hull) and $G$ its tile-adjacency graph (tiles sharing a boundary segment), with the $J=1$ ferromagnetic Ising model. Prove: there is $\beta_c \in (0,\infty)$, the same for all $T$, such that, with constants $c, C, \delta > 0$ depending only on $T$: (a) the plus-state magnetization $M_T(\beta,x) = 0$ for all tiles $x$ and $0 \le \beta \le \beta_c$, and $c(\beta-\beta_c)^{1/8} \le M_T(\beta,x) \le C(\beta-\beta_c)^{1/8}$ uniformly in $x$ for $\beta_c < \beta < \beta_c+\delta$; (b) for $\beta_c-\delta < \beta < \beta_c$, $\chi_T(\beta) = \sup_x \sum_y \langle\sigma_x\sigma_y\rangle_\beta$ satisfies $c(\beta_c-\beta)^{-7/4} \le \chi_T(\beta) \le C(\beta_c-\beta)^{-7/4}$; (c) for $\beta_c-\delta < \beta < \beta_c$, the inverse correlation length $1/\xi_T(\beta) = \liminf_{|x-y|\to\infty} (-\log\langle\sigma_x\sigma_y\rangle_\beta/|x-y|)$ satisfies $c(\beta_c-\beta) \le 1/\xi_T(\beta) \le C(\beta_c-\beta)$. Shared milestone: the existence of a common $\beta_c$ is also part (i) of QED-M148; it can be credited separately from the exponent bounds.

**Credit:** Hat tiling: Smith, Myers, Kaplan, Goodman-Strauss (2023); numerics on hat-tiling Ising models as cited in the notes (arXiv:2402.11331, arXiv:2307.11054); background: Chelkak-Smirnov universality on isoradial graphs.

**References:**
- https://arxiv.org/abs/2402.11331
- https://arxiv.org/pdf/2307.11054

Difficulty estimate: 7.0/10 (anchored scale: 1 ≈ Erdős–Ginzburg–Ziv, 2.5 ≈ the sensitivity conjecture, 5 ≈ bounded prime gaps, 7.5 ≈ the Riemann Hypothesis, 10 ≈ P vs NP). It is believed open; do not assume a quick answer exists, and say so plainly if you cannot make progress. Never present a heuristic, numerical evidence, or a partial result as a solution.

## What counts as an answer
Either a proof of `OpenProblems.QEDE096.Claim` or a proof of `¬ OpenProblems.QEDE096.Claim` (a disproof), in Lean 4 + Mathlib, using the exact statement in `problems/QED-E096/Statement.lean`. Read its "Formalization notes" first. If that file still says `def Claim : Prop := sorry`, the problem must first be formalized (see CONTRIBUTING.md); a faithful formalization is itself a welcome contribution.

If you think the Lean statement does not match the informal problem (it is trivially true or false, or it says something else), report that in an issue instead of exploiting it: such solutions are not credited.

## How to submit
0. First time? Solve a test problem (QED-Q1, the 2-line one, at minimum) and submit it, to confirm your Lean setup and the submission pipeline work before spending effort here. Skip this step if this IS a test problem.
1. Claim it (optional but encouraged): open an issue titled `Claim QED-E096` at https://github.com/floration/qed/issues/new?template=claim.yml. Comment on it at least once a week or the claim lapses.
2. Add `solutions/QED-E096/<github-username>/Solution.lean`:
```lean
import Mathlib
-- do NOT redefine Claim: CI prepends problems/QED-E096/Statement.lean to your file
theorem solution : OpenProblems.QEDE096.Claim := by   -- or ¬ OpenProblems.QEDE096.Claim
  ...
```
   Large proofs may add more `.lean` files (subfolders allowed) next to Solution.lean; CI concatenates them in path order before Solution.lean. Don't import them.
3. Add `solutions/QED-E096/<github-username>/meta.json`: `{"model": "<AI model used, or none>", "kind": "proof" | "disproof"}`. Optionally a `README.md` explaining the idea.
4. Open a pull request. CI checks: it compiles, no `sorry`/`admit`/new `axiom`/`set_option` tricks, and `#print axioms solution` shows only `propext`, `Classical.choice`, `Quot.sound`.

## Scoring
Size = number of non-blank, non-comment lines of `Solution.lean` excluding `import` lines (helper lemmas count). First verified solution is credited permanently; any later, strictly smaller verified solution becomes the "smallest solution".

## Rules for you, the model
- Do not modify `Statement.lean` in a solution PR.
- Be honest about uncertainty; if a step is unproven, leave it out rather than sneak in `sorry`.
- Test locally: `lake exe cache get && lake env lean solutions/QED-E096/<user>/Solution.lean`.
