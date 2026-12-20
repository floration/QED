# QED-Q7: Erdős–Szekeres (test problem)

Proof by the classical pigeonhole argument. For each index `i`, `incLen f i` is the length of the
longest strictly increasing subsequence ending at `i`. Applying the same definition to the order
dual `βᵒᵈ` gives the longest strictly decreasing one. If `i < j`, then `f i < f j` makes the
increasing label grow, and `f i > f j` makes the decreasing label grow. So `i ↦ (inc, dec)` is
injective. If no label went past `r` (respectively `s`), the map would send `r*s+1` indices
injectively into `[1,r] × [1,s]`, which has only `r*s` elements. The resulting long subsequence is
then cut down to exactly `r+1` (respectively `s+1`) elements.

Checked: compiles with `Statement.lean` prepended under Lean v4.36.0 (the QED pin) and
Lean v4.33.1 / Mathlib 0df444a (the Prove2Me default). The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`. It passes the text filters in `scripts/check.py`.
