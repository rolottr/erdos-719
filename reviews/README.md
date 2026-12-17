# Archived review reports

These reports were written by AI reviewers (Gemini 4 Neon and Codex GPT-6.3 Astra) while the results were developed in a separate, private repository. They are kept as a record and are not part of the verification: `verify.sh` does not read them.

Read them with these points in mind.

- Commit hashes, branch names (such as `wt/agent-c`) and file paths (such as `formal/Erdos719/...` or `experiments/...`) refer to that development repository. In this repository the Lean modules are under `Erdos719/`, the checkers under `scripts/` and their data under `data/`.
- Reviewer and worker names such as `agent-c`, `agent-d` or `rev-gemini-719q` are labels of AI sessions, not people.
- Absolute local paths were replaced by `<workspace>` or `<home>`, and the name of the remote compute host by "remote". Nothing else was changed.

| File | Subject |
|---|---|
| `bank_719_gemini_1.md`, `bank_719_gemini_2.md` | Blind reviews: codimension 4 and $n \le 2r - 1$ |
| `bank_719_codim4_codex_check.md`, `bank_719_formal_codex_check.md` | Codex Lean audits of the codimension and cone proofs |
| `bank_719_note_and_cone_review.md`, `bank_719_final_gemini_check.md` | Gemini cross-checks of the codimension-4 note and its Lean companion |
| `bank_719_ext_gemini_1.md`, `bank_719_ext_gemini_2.md` | Blind reviews: extended linear ranges |
| `bank_719_ext_codex_check.md`, `bank_719_ext_formal_codex_check.md` | Codex Lean audits of the extended-cone proofs |
| `bank_719_ext_final_gemini_check.md` | Gemini cross-check of the extended-cone note and checker |
| `bank_719_quad_gemini_1.md`, `bank_719_quad_gemini_2.md` | Blind reviews: quadratic range and finite cases |
| `bank_719_quad_stage1_resolution.md` | How the blind-review findings were resolved |
| `bank_719_quad_codex_check.md`, `bank_719_quad_finite_codex_check.md`, `bank_719_quad_excess_codex_check.md`, `bank_719_quad_formal_codex_check.md` | Codex Lean audits of the quadratic-range proofs |
| `bank_719_quad_verifier_gemini_check.md` | Gemini review of `verify_719_quad_bank.py` |
| `bank_719_quad_paper_gemini_check.md` | Gemini check of the quadratic-cone note |
