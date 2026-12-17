# Erdős Problem #719: Lean 4 proofs in bounded ranges

Version 1.1.0. Lean 4 (`v4.37.0`) and Mathlib (`v4.37.0`) proofs of Erdős Problem #719 in several bounded ranges of the uniformity $r$ and the number of vertices $n$, with three companion notes and standard-library Python checkers.

The full problem is open. This repository does not solve it. Section [What is not claimed](#what-is-not-claimed) lists the limits.

## The problem

Let $r \ge 2$ and let $H$ be an $r$-uniform hypergraph on $n$ labelled vertices. Write $\mathrm{ex}_r(n; K_{r+1}^r)$ for the largest number of $r$-edges on $n$ vertices with no copy of $K_{r+1}^r$, the complete $r$-graph on $r + 1$ vertices. Erdős and Sauer asked whether the edges of every such $H$ can be partitioned into at most $\mathrm{ex}_r(n; K_{r+1}^r)$ pieces, each piece a single edge or all $r + 1$ edges of a copy of $K_{r+1}^r$ ([erdosproblems.com/719](https://www.erdosproblems.com/719)).

In the theorem table below, "#719 holds for $(r, n)$" means: for every $r$-uniform $H$ on `Fin n` there is a decomposition `D` with `H.IsCompleteHypergraphDecomposition r D` and `D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)`. This is the conclusion of `Erdos719.erdos_719` in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean).

The definitions in `Erdos719/Definitions.lean` (`Finset.IsUniform`, `Finset.ContainsCompleteHypergraph`, `Finset.IsCompleteHypergraphDecomposition`, `Hypergraph.extremalNumber`, `Hypergraph.cliqueExtremalNumber`) are textually identical to the upstream definitions in `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`, and `Erdos719.erdos_719_stmt` is textually identical to the statement of `Erdos719.erdos_719`. This was checked by a line-by-line comparison with formal-conjectures commit `7f9b65c76dcfa68df420cf2418345bcdad40c19d` (17 December 2026), not by a Lean proof: this repository does not import formal-conjectures. The definitions are restated here so that the project depends on Mathlib only.

Throughout, $t(H)$ is the largest number of copies of $K_{r+1}^r$ in $H$ that pairwise share no $r$-edge. In Lean this is `PackingBound k (uncovered r k H) t`, which says $t(H) \le t$ for $n = r + k$.

## Theorems

Erdős #719 is proved in the following ranges and cases, and nowhere else. All names are in namespace `Erdos719` and all are exported from `Erdos719/MainTheorem.lean`, except the one marked as being in `Erdos719/CodimFourCone.lean`. Every theorem below depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (checked by `Audit.lean`).

### Unconditional ranges

| Lean name | Statement | Range of $(r, n)$ |
|---|---|---|
| `erdos_719_codim_le_two` | #719 holds for $(r, n)$ | $r \ge 2$, $n \le r + 2$ (proved earlier by Chen, see prior work) |
| `erdos_719_codim_three` | #719 holds for $(r, r + 3)$ | $r \ge 3$, $n = r + 3$ |
| `erdos_719_codim_four` | #719 holds for $(r, r + 4)$ | $r \ge 3$, $n = r + 4$ |
| `Codim4Cone.erdos_719_codim_four_all_r_ge_2` (in `Erdos719/CodimFourCone.lean`) | #719 holds for $(r, r + 4)$ | $r \ge 2$, $n = r + 4$ (adds the graph case $(2, 6)$) |
| `erdos_719_le_two_r_sub_one` | #719 holds for $(r, n)$ | $r \ge 2$, $n \le 2r - 1$ |
| `erdos_719_le_two_r` | #719 holds for $(r, n)$ | $r \ge 2$, $n \le 2r$ |
| `erdos_719_le_two_r_add_one` | #719 holds for $(r, n)$ | $r \ge 3$, $n \le 2r + 1$ |
| `erdos_719_even_five_halves` | #719 holds for $(r, n)$ | $r \ge 2$ even, $2n + 4 \le 5r$ |
| `erdos_719_linear_127_40` | #719 holds for $(r, n)$ | $r \ge 5$, $40n \le 127r - 393$ (no natural-number truncation, since $r \ge 5$) |
| `erdos_719_quadratic_cone` | #719 holds for $(r, n)$ | $r \ge 5$, $8(n - 1) \le (r + 1)(r - 2)$ (this gives only $n \le 3$ at $r = 5$, and first goes beyond $n \le 2r + 1$ at $r = 18$) |
| `erdos_719_three_r_ge_25` | #719 holds for $(r, n)$ | $r \ge 25$, $n \le 3r$ (a corollary of the quadratic range) |
| `erdos_719_linear_4047_1120_ge_24` | #719 holds for $(r, n)$ | $r \ge 24$, $1120n + 19263 \le 4047r$ (a corollary of the quadratic range) |
| `quadratic_implies_linear_4047_1120_ge_24` | the quadratic-range statement implies the previous row | implication between statements, $r \ge 24$ |

### Single cases

| Lean name | Statement | $(r, n)$ |
|---|---|---|
| `erdos_719_r3_n8` | #719 holds | $(3, 8)$ |
| `erdos_719_r3_n9` | #719 holds | $(3, 9)$ |
| `erdos_719_r4_n10` | #719 holds | $(4, 10)$ |
| `erdos_719_r4_n11` | #719 holds | $(4, 11)$ |
| `erdos_719_r5_n11` | #719 holds | $(5, 11)$ |
| `erdos_719_r5_n12` | #719 holds | $(5, 12)$ |
| `erdos_719_r6_n12` | #719 holds | $(6, 12)$ |
| `erdos_719_r6_n15` | #719 holds | $(6, 15)$ |

### Conditional results (a hypothesis on the hypergraph $H$)

| Lean name | Statement | Range of $(r, n)$ |
|---|---|---|
| `erdos_719_of_packing_le_three` | #719 holds for every $H$ with $t(H) \le 3$ | $r \ge 3$, $n = r + k$, $k \ge 1$ |
| `erdos_719_r3_n10_of_t_not_4_5` | #719 holds for every $H$ with $t(H) \le 3$ or $t(H) \ge 6$ | $(3, 10)$ |
| `erdos_719_r3_n11_of_t_not_4_to_9` | #719 holds for every $H$ with $t(H) \le 3$ or $t(H) \ge 10$ | $(3, 11)$ |
| `erdos_719_r3_n12_of_t_not_4_to_12` | #719 holds for every $H$ with $t(H) \le 3$ or $t(H) \ge 13$ | $(3, 12)$ |

### Lower bounds on the extremal number

| Lean name | Statement |
|---|---|
| `cliqueExtremalNumber_9_3_4_ge_54` | $\mathrm{ex}_3(9; K_4^3) \ge 54$ |
| `cliqueExtremalNumber_10_3_4_ge_75` | $\mathrm{ex}_3(10; K_4^3) \ge 75$ |
| `cliqueExtremalNumber_11_3_4_ge_102` | $\mathrm{ex}_3(11; K_4^3) \ge 102$ |
| `cliqueExtremalNumber_12_3_4_ge_136` | $\mathrm{ex}_3(12; K_4^3) \ge 136$ |

Only `erdos_719_codim_le_two` has a counterpart among the upstream formal-conjectures statements (`Erdos719.erdos_719.variants.codim_le_two`, same statement with the quantifiers written as binders). The other rows have no upstream counterpart at the commit above.

## Registry entry: Challenge and Solution

Five of the unconditional ranges above are set up for the [Palomar registry](https://palomar-registry.org) of machine-checked proofs, through the files `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml`.

`Challenge.lean` imports only Mathlib. It restates the five definitions word for word (see above) and states the following five theorems, each with a deliberate `sorry`. Each keeps the conclusion of upstream `Erdos719.erdos_719` and only restricts $r$ and $n$, with the hypotheses written as binders in the style of formal-conjectures variants.

| Challenge declaration | Range | Proved in `Solution.lean` by |
|---|---|---|
| `Erdos719.erdos_719.variants.le_two_r` | $r \ge 2$, $n \le 2r$ | `erdos_719_le_two_r` |
| `Erdos719.erdos_719.variants.le_two_r_add_one` | $r \ge 3$, $n \le 2r + 1$ | `erdos_719_le_two_r_add_one` |
| `Erdos719.erdos_719.variants.linear_127_40` | $r \ge 5$, $40n \le 127r - 393$ | `erdos_719_linear_127_40` |
| `Erdos719.erdos_719.variants.quadratic` | $r \ge 5$, $8(n - 1) \le (r + 1)(r - 2)$ | `erdos_719_quadratic_cone` |
| `Erdos719.erdos_719.variants.three_r` | $r \ge 25$, $n \le 3r$ | `erdos_719_three_r_ge_25` |

`Solution.lean` proves each of them by applying the theorem in the last column, whose statement is the same proposition written with `∀`. [Comparator](https://github.com/leanprover/comparator) checks that the Solution declarations have the same types as the Challenge declarations and use only `propext`, `Quot.sound` and `Classical.choice` (`comparator.json`). `formalization.yaml` records the provenance, sources, AI assistance and review history in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4 format.

The other results in the tables (the single cases, the codimension cases, the even-$r$ range, the conditional results and the lower bounds) stay in this repository and are checked by `verify.sh`, but they are not part of this Comparator configuration.

## Changes in version 1.1.0

Version 1.1.0 ports the Lean project from Lean and Mathlib `v4.34.1` to `v4.37.0` and adds the registry files. No theorem statement changed.

- Every Lean file now starts with `module`, imports with `public import` and puts its declarations in an `@[expose] public section`, as Lean's module system requires.
- One proof line changed: `Erdos719/Lemmas.lean` uses `Finset.ne_empty_iff_nonempty` in place of the deprecated `Finset.nonempty_iff_ne_empty`. No other proof needed a repair.
- New files: `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` and `.github/workflows/palomar-preflight.yml` (the registry's mechanical preflight, run by hand).
- `verify.sh` now also checks the `module` headers and line limits, builds the Challenge, and compares the Challenge and Solution declarations at the level of kernel terms.

How the statements were compared: the types of all 295 public declarations of the `Erdos719.*` modules (and the bodies of the definitions and `*_stmt` propositions) were printed from a build of `v1.0.0` with Lean `v4.34.1` and from a build of `v1.1.0` with Lean `v4.37.0`. The two lists agree line for line. The only additions are two lemmas that Lean `v4.37.0` generates automatically for a `match` (`Erdos719.Ext.countBitsAux.match_1.congr_eq_1` and `congr_eq_2`). The definitions in `Erdos719/Definitions.lean` and `Challenge.lean` were compared again with formal-conjectures commit `7f9b65c76dcfa68df420cf2418345bcdad40c19d` and are textually identical to it.

The companion notes and the archived reviews were written for version 1.0.0 and still name Lean `4.34.1`. Their mathematics and the Lean statements they cite are unchanged.

## Evidence classes

The results come with three kinds of evidence. They are kept apart here and in the notes.

1. Lean kernel proofs. Every row of the tables above. These are the only results of this repository that a reader can accept by running Lean.
2. Python checks. The scripts in `scripts/` use only the Python standard library. Some recompute finite facts from scratch (exhaustive enumeration of packing types, exact rational arithmetic on stored certificates). Others replay stored data from `data/`, which checks the arithmetic of that data and not how the data was found.
3. External or unreplayed inputs. Covering-number lower bounds from the literature and solver logs (SAT and C++ searches) recorded in `data/`. The notes say where these are used. None of them is needed for a Lean result.

The cases $r = 3$, $n \in \{10, 11, 12\}$ fall between classes 1 and 2. Lean proves them only for the packing sizes listed in the conditional table. The remaining packing sizes, $t(H) \in \{4, 5\}$ at $n = 10$, $4 \le t(H) \le 9$ at $n = 11$ and $4 \le t(H) \le 12$ at $n = 12$, are checked by the Python scripts (`scripts/verify_719_ext_bank.py` for $n = 10$, `scripts/verify_719_quad_bank.py` for $n = 11, 12$), not by Lean. With Lean alone, the unconditional results at $r = 3$ end at $n = 9$.

## What is new and what is a first formalisation

This classification compares our results with the prior work listed below (Chen, Yu, Zeraoulia, issue #72, and the classical graph case). It is not based on a full literature search. All results in the tables are new as Lean proofs, except `erdos_719_codim_le_two` and the graph cases, which Chen formalized first.

- New results, not claimed by anyone before as far as we know: the quadratic range $8(n - 1) \le (r + 1)(r - 2)$, which for large $r$ goes beyond every order $r + c\,r\log r$ claimed in issue #72, and the cases $(4, 8)$, $(5, 9)$, $(4, 10)$, $(4, 11)$ and $(6, 15)$. The cases $(3, 10)$, $(3, 11)$ and $(3, 12)$ are also new, but they are computer-assisted and only partly checked in Lean (see evidence classes).
- First Lean formalisations of results claimed informally by others: $n = r + 3$ for $r \ge 3$ (issue #72, case $D \le 3$; Yu for $r \ge 4$; Zeraoulia for $(3, 6)$), $n = r + 4$ for $r = 3$ and for $r \ge 6$ (Zeraoulia; Yu and issue #72), $(3, 8)$ and $(3, 9)$ (Zeraoulia), and most of the range $n \le 2r - 1$ (Yu up to $r + 1 + \lfloor r/2 \rfloor$, issue #72 up to $2r - 2$ or $2r - 3$). Within $n \le 2r - 1$ only the top orders are not covered by those informal claims.
- The linear ranges $n \le 2r$, $n \le 2r + 1$, $40n \le 127r - 393$, $n \le 3r$ for $r \ge 25$, and $1120n + 19263 \le 4047r$: new as explicit bounds that hold for every $r$ in their range, but for all sufficiently large $r$ they lie inside the informal claim $n \le r + c\,r\log r$ of issue #72, whose threshold is not given explicitly.
- Already known: $n \le r + 2$ (Chen, in Lean), the graph case $r = 2$ (classical, and Chen in Lean), and the lower bounds on $\mathrm{ex}_3$ (Turán's construction; only the formalisation is ours).

## What is not claimed

- Erdős Problem #719 is open. No result here covers all $(r, n)$.
- The range $n \le 3r$ is proved in Lean only for $r \ge 25$. It is not claimed for $5 \le r \le 24$ in this version.
- No cubic range ($n$ of order $r^3$) is claimed.
- The graph case $r = 2$ for all $n$ (upstream `erdos_719.variants.two`) is not proved here. It is classical and was formalized by Chen (see prior work).
- The cases $(3, 10)$, $(3, 11)$ and $(3, 12)$ are not Lean-checked in full (see evidence classes).
- The notes contain statements beyond the Lean tables (for example the range $n \le r \ln r$ for $r \ge 28$ in the quadratic-cone note, which is a real-variable deduction from the quadratic range). Those are paper proofs only.

## Prior work

These are the earlier results the notes cite. They are listed separately from the results of this repository.

- The graph case $r = 2$: P. Erdős, A. W. Goodman and L. Pósa (1966), and B. Bollobás (1976).
- Ying Chen formalized the case $r = 2$ and the range $n \le r + 2$ for all $r \ge 2$ in Lean 4: [yingchen066/lhd-extremal-graphs-lean](https://github.com/yingchen066/lhd-extremal-graphs-lean), registered as [PALOMAR-2026-12-04-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016). Our `erdos_719_codim_le_two` is an independent proof of the same statement.
- Yi Yu, *Erdős Problem 719 Holds When Each Edge Lies in ≤ 1 + ⌊r/2⌋ Copies of $K_{r+1}^r$*, Zenodo, 3 December 2026, [doi:10.5281/zenodo.24766617](https://doi.org/10.5281/zenodo.24766617). A paper proof under a bound on edge multiplicity, which gives $n \le r + 1 + \lfloor r/2 \rfloor$. No Lean formalization.
- Rafik Zeraoulia, *The Erdős–Sauer Clique Decomposition Problem for 3-Graphs: Verification through Nine Vertices and Local Packing Reductions*, Zenodo, 7 September 2026, [doi:10.5281/zenodo.22568303](https://doi.org/10.5281/zenodo.22568303). A paper proof for $r = 3$, $n \le 9$. No Lean formalization. We make no priority claim for $(3, 8)$ or $(3, 9)$.
- The repository [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures), [issue #72](https://github.com/1337isnot1337/solved-conjectures/issues/72) (opened 20 November 2026) and [`MULTIPLICITY.md`](https://github.com/1337isnot1337/solved-conjectures/blob/f52a94a8521f3c746e514e5f06e9d9279bb65230/docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) (a "partial theorem" dated 12 December 2026). For $r \ge 3$ it claims on paper, without Lean, the bound for every hypergraph in which each edge lies in at most $D$ copies of $K_{r+1}^r$, in three cases: $D \le 3$; $D \le r - r/\lfloor r/2 \rfloor$; and, for any fixed $0 < c < 1/2$ and all sufficiently large $r$, $D \le c\,r \log r$. Since $D \le n - r$, the second case gives $n \le 2r - 2$ for even $r$ and $n \le 2r - 3$ for odd $r \ge 5$, and the third gives $n \le r + c\,r\log r$ for all sufficiently large $r$, with no multiplicity assumption. We did not check these proofs.

The notes also cite B. Jain's SAT proofs for $r = 3$ through eight vertices ([BhavJain07/open-problems-results](https://github.com/BhavJain07/open-problems-results)) and, for covering numbers, Applegate, Rains and Sloane (2003) and the La Jolla Coverings Repository.

## Companion notes

| File | Content |
|---|---|
| `paper/erdos719_codim4.tex`, `.pdf` | The cone $n \le 2r - 1$ and the cases $n = r + 3$, $n = r + 4$ |
| `paper/erdos719_extended_cone.tex`, `.pdf` | The ranges $n \le 2r$, $n \le 2r + 1$, $40n \le 127r - 393$, the small-packing lemma and finite cases |
| `paper/erdos719_quadratic_cone.tex`, `.pdf` | The quadratic range $8(n - 1) \le (r + 1)(r - 2)$ and the finite cases on 8 to 12 vertices |

The quadratic-cone note is the most complete: it covers the largest range and all finite cases, and it states which part of each proof is Lean, Python or external. The two earlier notes contain the proofs of the cone, codimension and linear ranges that it builds on, and they overlap with it in part.

The notes were written before this repository was assembled. For this release only their author line, footers and repository paths were changed. The mathematics is unchanged.

## Repository layout

| Path | Content |
|---|---|
| `Challenge.lean` | Registry statement file: the five definitions and five theorem statements, Mathlib imports only |
| `Solution.lean` | Proofs of the five Challenge theorems |
| `comparator.json` | Comparator configuration (Challenge and Solution modules, theorem names, permitted axioms) |
| `formalization.yaml` | Registry metadata (formalization.yaml v0.4) |
| `.github/workflows/palomar-preflight.yml` | The registry's mechanical preflight, started by hand |
| `Erdos719.lean` | Root module |
| `Erdos719/Definitions.lean` | Definitions and statements (copied from formal-conjectures, see above) |
| `Erdos719/Lemmas.lean` | Complement duality, cover bounds, cone and small cases |
| `Erdos719/ExtendedCone.lean` | Ranges $n \le 2r$, $n \le 2r + 1$, $40n \le 127r - 393$, small-packing lemma, even $r$, $(6, 15)$ |
| `Erdos719/QuadraticCone.lean` | Quadratic range and its linear corollaries |
| `Erdos719/QuadFinite.lean` | Constant-weight codes and finite cases |
| `Erdos719/ExcessR3.lean` | Triple excess, $(3, 9)$, lower bounds on $\mathrm{ex}_3$, conditional $(3, 10..12)$ |
| `Erdos719/MainTheorem.lean` | Public theorems |
| `Erdos719/CodimFourCone.lean` | Self-contained proof of $n = r + 4$ for $r \ge 2$ and of the cone, importing only the definitions |
| `Audit.lean` | `#print axioms` for every public theorem |
| `scripts/` | Python checkers (standard library only) |
| `data/` | Certificates, witnesses, search logs and search code used by the checkers and the notes, with `data/SHA256SUMS` |
| `reviews/` | Archived review reports written during development (see `reviews/README.md`) |
| `paper/` | Companion notes |
| `verify.sh` | End-to-end check |

## How to verify

Requirements: [elan](https://lean-lang.org/install/) (it installs Lean `v4.37.0` from `lean-toolchain`), `git`, and Python 3.9 or later.

```sh
git clone https://github.com/rolottr/erdos-719.git
cd erdos-719
lake exe cache get   # download the prebuilt Mathlib for the pinned version
./verify.sh
```

`verify.sh` runs `lake exe cache get` itself when Mathlib is missing. It then:

1. scans every Lean source for `sorry`, `admit`, `native_decide`, `unsafe`, `axiom` declarations, `implemented_by` and `extern`, outside comments, and checks that every Lean file starts with `module` and has at most 10,000 lines (the only `sorry`s allowed are the five deliberate holes in `Challenge.lean`),
2. runs `lake build Erdos719 Solution Audit` and fails on any error or warning, then builds `Challenge` and fails on any error or on a warning other than the five holes,
3. checks that the five Challenge theorems and the five definitions have the same types (and, for the definitions, the same bodies) in `Challenge` and in `Solution`,
4. runs `lake env lean Audit.lean`, prints the axioms of every public theorem and fails unless they are within `propext`, `Classical.choice` and `Quot.sound`,
5. runs the Python checkers in `scripts/`,
6. checks that the three notes are present,

and prints `VERIFY_OK` as its last line when everything passes. With Mathlib already downloaded, a run takes a few minutes on a laptop.

To check the frozen data: `shasum -a 256 -c data/SHA256SUMS`. To rebuild the notes: `tectonic paper/<name>.tex`.

## Provenance and AI assistance

Authored and maintained by Nicolas Fernando Martini (nmartini.dev@gmail.com). The proofs, Lean formalizations, Python checkers and notes were produced with AI assistance (Gemini 4 Neon and Codex GPT-6.3 Astra) and machine-checked in Lean 4. Claude Opus 5.5 assembled this repository from the development tree and adjusted the notes' metadata and paths. Every result in the theorem tables is checked by the Lean kernel with standard axioms only. No independent human review of the Lean source is recorded.

Review history, as recorded in `reviews/`:

- The cone and codimension results and the extended-cone results each had two blind reviews by Gemini 4, Codex audits of the Lean proofs, and Gemini cross-checks of the notes.
- The quadratic-cone material had its two blind reviews from one model family (Gemini 4), a Codex audit of the Lean proofs, a Gemini review of the Python checker and a Gemini check of the note.
- All blind reviews so far come from a single model family.
- An independent validation of the Lean statements by Claude Opus 5.5 (17 December 2026) compiled every module from scratch, checked the axioms of all declarations, compared the definitions with formal-conjectures and checked non-vacuity on small cases in the kernel. It asked for six wording fixes in this README and the notes, which were made in version 1.0.0. Its report is not part of this repository.
- Claude Opus 5.5 also made the port to Lean `v4.37.0` in version 1.1.0.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE).
