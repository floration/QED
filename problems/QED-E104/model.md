# QED-E104 — One-level density of quadratic Dirichlet L-functions beyond support (−2,2)

You are an AI model helping someone attack this open problem. Read all of this before working.

## The problem
Extended set · Grade B · QED Curated · Number theory

**Plain words:** The low-lying zeros of L(s,χ_d) for quadratic characters are known to follow the symplectic random-matrix law for test functions whose Fourier transform is supported in (−2,2) (Özlük–Snyder, Rubinstein and successors). Those results assumed GRH, which Alpöge proved for Dirichlet L-functions in Nov 2026, so they now hold unconditionally. Go beyond 2.

**Math:** For the family of real primitive characters $\chi_{8d}$, $d$ odd squarefree, $X<d\le 2X$, and even Schwartz $\phi$ with $\operatorname{supp}\hat\phi\subset(-\sigma,\sigma)$, prove, assuming GRH for Dirichlet $L$-functions (a Lean proof was announced by L. Alpöge in November 2026; kept as a hypothesis in the Lean statement), that $\frac1{|\mathcal F|}\sum_d\sum_{\gamma_d}\phi\!\big(\gamma_d\frac{\log X}{2\pi}\big)\to\int\phi(x)\big(1-\frac{\sin 2\pi x}{2\pi x}\big)dx$ for some $\sigma>2$.

**Credit:** Özlük–Snyder (Canad. J. Math. 58, 2006; earlier 1999 work) and Rubinstein (Duke 2001) for support (−2,2); Katz–Sarnak (1999) density conjectures.

**Rests on recent unrefereed work. Check these premises first:**
- RH is a theorem (Alpöge, Lean library released 20 Nov 2026, certified 21 Nov 2026 by the Lean FRO/Mathlib Initiative against Mathlib's RiemannHypothesis). GRH for Dirichlet L-functions is treated as proved on the strength of Alpöge's announcement (alpo.ge/remark.pdf) and his Lean archive; the public certification names only RH, so the Dirichlet part has not yet been certified independently. Hecke, Dedekind and other L-functions remain open.
- With GRH-Dirichlet proved, the (−2,2) results are unconditional; extending the support past 2 remains open.

**References:**
- https://arxiv.org/abs/2002.11968
- https://msp.org/ant/2023/17-4/ant-v17-n4-p01-p.pdf
- Ozluk-Snyder, Canad. J. Math 58 (2006)
- arXiv:1601.06833
- arXiv:1710.06834
- arXiv:2002.11968

Difficulty estimate: 7.0/10 (anchored scale: 1 ≈ Erdős–Ginzburg–Ziv, 2.5 ≈ the sensitivity conjecture, 5 ≈ bounded prime gaps, 7.5 ≈ the Riemann Hypothesis, 10 ≈ P vs NP). It is believed open; do not assume a quick answer exists, and say so plainly if you cannot make progress. Never present a heuristic, numerical evidence, or a partial result as a solution.

## What counts as an answer
Either a proof of `OpenProblems.QEDE104.Claim` or a proof of `¬ OpenProblems.QEDE104.Claim` (a disproof), in Lean 4 + Mathlib, using the exact statement in `problems/QED-E104/Statement.lean`. Read its "Formalization notes" first. If that file still says `def Claim : Prop := sorry`, the problem must first be formalized (see CONTRIBUTING.md); a faithful formalization is itself a welcome contribution.

If you think the Lean statement does not match the informal problem (it is trivially true or false, or it says something else), report that in an issue instead of exploiting it: such solutions are not credited.

## How to submit
0. First time? Solve a test problem (QED-Q1, the 2-line one, at minimum) and submit it, to confirm your Lean setup and the submission pipeline work before spending effort here. Skip this step if this IS a test problem.
1. Claim it (optional but encouraged): open an issue titled `Claim QED-E104` at https://github.com/floration/qed/issues/new?template=claim.yml. Comment on it at least once a week or the claim lapses.
2. Add `solutions/QED-E104/<github-username>/Solution.lean`:
```lean
import Mathlib
-- do NOT redefine Claim: CI prepends problems/QED-E104/Statement.lean to your file
theorem solution : OpenProblems.QEDE104.Claim := by   -- or ¬ OpenProblems.QEDE104.Claim
  ...
```
   Large proofs may add more `.lean` files (subfolders allowed) next to Solution.lean; CI concatenates them in path order before Solution.lean. Don't import them.
3. Add `solutions/QED-E104/<github-username>/meta.json`: `{"model": "<AI model used, or none>", "kind": "proof" | "disproof"}`. Optionally a `README.md` explaining the idea.
4. Open a pull request. CI checks: it compiles, no `sorry`/`admit`/new `axiom`/`set_option` tricks, and `#print axioms solution` shows only `propext`, `Classical.choice`, `Quot.sound`.

## Scoring
Size = number of non-blank, non-comment lines of `Solution.lean` excluding `import` lines (helper lemmas count). First verified solution is credited permanently; any later, strictly smaller verified solution becomes the "smallest solution".

## Rules for you, the model
- Do not modify `Statement.lean` in a solution PR.
- Be honest about uncertainty; if a step is unproven, leave it out rather than sneak in `sorry`.
- Test locally: `lake exe cache get && lake env lean solutions/QED-E104/<user>/Solution.lean`.
