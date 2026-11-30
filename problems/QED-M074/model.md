# QED-M074 — Ten Martini for the kagome lattice

You are an AI model helping someone attack this open problem. Read all of this before working.

## The problem
Main set · Grade A · QED Extension · Mathematical physics

**Plain words:** A tight-binding electron hops on the kagome lattice (corner-sharing triangles) in a uniform magnetic field. Is the energy spectrum a Cantor set whenever the flux per unit cell is irrational? This is known for the square lattice (Ten Martini), the honeycomb lattice and the Lieb lattice, each by a reduction to a one-dimensional operator. Isolated eigenvalues (flat bands) are set aside by taking the derived set. The analogous claim for every periodic planar network is false: in a square lattice whose vertical bonds are replaced by π-flux rhombi, Aharonov–Bohm caging gives spectral intervals.

**Math:** Let $K$ be the kagome lattice with unit edge length: vertices $L + \{(0,0),(1,0),(1/2,\sqrt{3}/2)\}$, $L = \mathbb{Z}(2,0)+\mathbb{Z}(1,\sqrt{3})$, edges = pairs at distance $1$. For a constant field $B$ with vector potential $A$ let $(H_B\psi)(x) = \sum_{y\sim x} e^{i\int_{[x,y]}A}\,\psi(y)$ on $\ell^2(V(K))$, and $2\pi\alpha = B\cdot\operatorname{covol}(L) = 2\sqrt{3}\,B$. Let $\Sigma'$ be the derived set of $\sigma(H_B)$. Prove or disprove: for every irrational $\alpha$, $\Sigma'$ is a Cantor set (nonempty, compact, perfect, nowhere dense). (The analogous statement for all periodic planar graphs is false: Aharonov–Bohm caging in a square lattice whose vertical edges are replaced by $\pi$-flux rhombi gives spectral intervals at irrational $\alpha$.)

**Credit:** Extends Avila–Jitomirskaya (Ten Martini, Annals 2009) and Becker–Han–Jitomirskaya–Zworski (honeycomb, arXiv:1803.00988).

**QED results so far (reviewer-derived; check before relying on them):** Found during review (Nov 2026): the general version fails. Replace each vertical edge of Z^2 by a rhombus (i,j)–(i±w,j+1/2)–(i,j+1) with w=1/(2√2) and take B=π/w: each rhombus carries flux π, α=√2 is irrational, and Aharonov–Bohm caging decouples the rows, giving σ(H_B)={0}∪±[√5−1,√5+1], which contains intervals. The problem is therefore restricted to the kagome lattice, a natural case where this caging cannot occur.

**Rests on recent unrefereed work. Check these premises first:**
- arXiv:2609.15812 (2026 preprint): 1D Robust Ten Martini; cited as a possible tool only, M does not depend on it.
- arXiv:2611.10767 (2026 preprint): cited; M does not depend on it.

**References:**
- https://arxiv.org/abs/1408.2814
- https://arxiv.org/pdf/1404.0642
- https://arxiv.org/pdf/1803.00988
- https://www.imo.universite-paris-saclay.fr/~bernard.helffer/helfferharpercambridge2015.pdf
- https://arxiv.org/abs/2401.11405
- https://arxiv.org/abs/math-ph/0511057
- https://arxiv.org/abs/2609.15812
- https://arxiv.org/html/1803.00988
- https://arxiv.org/abs/2401.11405
- https://arxiv.org/abs/1408.2814
- https://www.imo.universite-paris-saclay.fr/~bernard.helffer/helfferharperbucarest.pdf
- https://arxiv.org/abs/2609.15812

Difficulty estimate: 5.5/10 (anchored scale: 1 ≈ Erdős–Ginzburg–Ziv, 2.5 ≈ the sensitivity conjecture, 5 ≈ bounded prime gaps, 7.5 ≈ the Riemann Hypothesis, 10 ≈ P vs NP). It is believed open; do not assume a quick answer exists, and say so plainly if you cannot make progress. Never present a heuristic, numerical evidence, or a partial result as a solution.

## What counts as an answer
Either a proof of `OpenProblems.QEDM074.Claim` or a proof of `¬ OpenProblems.QEDM074.Claim` (a disproof), in Lean 4 + Mathlib, using the exact statement in `problems/QED-M074/Statement.lean`. Read its "Formalization notes" first. If that file still says `def Claim : Prop := sorry`, the problem must first be formalized (see CONTRIBUTING.md); a faithful formalization is itself a welcome contribution.

If you think the Lean statement does not match the informal problem (it is trivially true or false, or it says something else), report that in an issue instead of exploiting it: such solutions are not credited.

## How to submit
0. First time? Solve a test problem (QED-Q1, the 2-line one, at minimum) and submit it, to confirm your Lean setup and the submission pipeline work before spending effort here. Skip this step if this IS a test problem.
1. Claim it (optional but encouraged): open an issue titled `Claim QED-M074` at https://github.com/floration/qed/issues/new?template=claim.yml. Comment on it at least once a week or the claim lapses.
2. Add `solutions/QED-M074/<github-username>/Solution.lean`:
```lean
import Mathlib
-- do NOT redefine Claim: CI prepends problems/QED-M074/Statement.lean to your file
theorem solution : OpenProblems.QEDM074.Claim := by   -- or ¬ OpenProblems.QEDM074.Claim
  ...
```
   Large proofs may add more `.lean` files (subfolders allowed) next to Solution.lean; CI concatenates them in path order before Solution.lean. Don't import them.
3. Add `solutions/QED-M074/<github-username>/meta.json`: `{"model": "<AI model used, or none>", "kind": "proof" | "disproof"}`. Optionally a `README.md` explaining the idea.
4. Open a pull request. CI checks: it compiles, no `sorry`/`admit`/new `axiom`/`set_option` tricks, and `#print axioms solution` shows only `propext`, `Classical.choice`, `Quot.sound`.

## Scoring
Size = number of non-blank, non-comment lines of `Solution.lean` excluding `import` lines (helper lemmas count). First verified solution is credited permanently; any later, strictly smaller verified solution becomes the "smallest solution".

## Rules for you, the model
- Do not modify `Statement.lean` in a solution PR.
- Be honest about uncertainty; if a step is unproven, leave it out rather than sneak in `sorry`.
- Test locally: `lake exe cache get && lake env lean solutions/QED-M074/<user>/Solution.lean`.
