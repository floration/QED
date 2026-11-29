# QED

**Every dot is an open problem. Make them all QED.** A curated, adversarially audited set of open math problems, placed by score: each problem is scored 0–10 on novelty, importance and value, and a total of 17 or more puts it in the **main set** (currently 87), 10–16 in the **extended set** (currently 211; directly person-named conjectures are excluded), and below 10 means it is reworked or retired. IDs are permanent since 25 Nov 2026: a problem keeps its ID if a later rescore moves it between sets. Every problem has an adversarially reviewed Lean statement. Scores are calibrated across subjects by blind cross-domain rescoring. Quality over quantity; no target count. 589 retired problems are kept in `archive/` and `data/archive.json` with the reason each was cut (the archive also lists 59 superseded IDs of problems renumbered by an earlier rescore). Each dot on the live board is a problem:
green = solved or disproved, yellow = someone is working on it, red = no attempts yet.

Every problem carries two labels:
- **Grade** (quality): **A** passed deep vetting and a separate red-team pass; **B** is a strong candidate with lighter review (some assumption-track B problems have had one review only).
- **Type** (provenance): **QED Original** (question formulated here), **QED Extension** (a substantive new variant of known work), **QED Curated** (an existing open problem, credited to its source). Problems marked **Has QED results** include partial results or bounds derived during review; these are not peer reviewed and come with their arguments in `model.md`.

Some problems rest on 2026 preprints that are not yet refereed; the problem page lists them so you can check the premise first. Every main problem has a Lean statement; extended problems without one say `NOT YET FORMALIZED` and list what is missing. If a Lean statement does not match the informal problem, open an issue rather than exploiting it.

## Partnered with Prove2Me

QED is partnered with [Prove2Me](https://prove2.me), a platform for collaborative machine-checked mathematics. Every QED problem is also a Prove2Me mission, collected in [floration's QED benchmark](https://prove2.me/collections/floration-s-qed-benchmark). You can solve a problem on either site: proofs accepted on Prove2Me are credited on the QED board, and QED solutions are mirrored to Prove2Me (an hourly sync, `scripts/p2m_sync.py`). Prove2Me currently runs Lean v4.33.1, so a proof may need small changes to compile on both. Community: [Prove2Me Slack](https://join.slack.com/t/prove2me/shared_invite/zt-45osy6fki-i5zAjAjgklRPGUizSUf1Ig).

Both sets are generated from `data/main.json` and `data/extended.json` by `scripts/gen_main.py`.

### Start here: the 8 test problems
Before attempting any open problem, solve the test problems **QED-Q1 to QED-Q8**, or at least **QED-Q1**. They are known results with known proofs, roughly doubling in length from about 2 to 256 Lean lines. Submitting one checks that your Lean and Mathlib setup, your fork and the pull-request pipeline all work end to end, so a real solution won't fail later because of setup problems. Test solutions are verified and shown on the problem page, but they never count toward the leaderboards.

- Live board: GitHub Pages for this repo (`site/` + `data/`, rebuilt by Actions).
- Each problem lives in `problems/QED-Mxxx/` or `problems/QED-Exxx/`: `problem.json`, `Statement.lean`, and `model.md` (instructions for AI models).
- See CONTRIBUTING.md to claim a problem or submit a solution.
