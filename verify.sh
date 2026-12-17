#!/usr/bin/env bash
# End-to-end verification for this repository.
# Runs from a clean clone: source scan, Lean build, axiom audit, Python checkers.
# Ends with the single line VERIFY_OK, or exits non-zero with VERIFY_FAILED.
set -euo pipefail

cd "$(dirname "$0")"

fail() { echo "verify.sh: $*" >&2; echo "VERIFY_FAILED"; exit 1; }
trap 'echo "VERIFY_FAILED"' ERR

command -v lake >/dev/null 2>&1 || fail "lake not found (install elan: https://lean-lang.org/install/)"
PY="$(command -v python3 || true)"
[ -n "$PY" ] || fail "python3 not found"
export PYTHONDONTWRITEBYTECODE=1

LEAN_FILES="Erdos719.lean Erdos719/*.lean Audit.lean"

echo "== 1. Source scan =="
"$PY" - $LEAN_FILES <<'PYEOF'
import re, sys
bad = []
patterns = {
    "sorry": r"\bsorry\b",
    "admit": r"\badmit\b",
    "native_decide": r"\bnative_decide\b",
    "unsafe": r"\bunsafe\b",
    "axiom declaration": r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?axiom\s",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"@\[\s*extern\b",
    "debug.skipKernelTC": r"skipKernelTC",
}
for path in sys.argv[1:]:
    text = open(path, encoding="utf-8").read()
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)   # block and doc comments
    code = re.sub(r"--[^\n]*", "", code)              # line comments
    for name, pat in patterns.items():
        for m in re.finditer(pat, code, re.M):
            bad.append(f"{path}: {name}")
if bad:
    print("\n".join(sorted(set(bad))))
    sys.exit(1)
print(f"source scan OK ({len(sys.argv) - 1} files; no sorry, admit, native_decide, unsafe, axiom)")
PYEOF

echo "== 2. lake build =="
if [ ! -d .lake/packages/mathlib ]; then
  echo "Mathlib not present: fetching the prebuilt Mathlib cache (lake exe cache get)"
  lake exe cache get
fi
BUILD_LOG="$(mktemp)"
lake build 2>&1 | tee "$BUILD_LOG"
if grep -Eq "(^|[^A-Za-z])(error|warning):" "$BUILD_LOG"; then
  rm -f "$BUILD_LOG"; fail "lake build reported errors or warnings"
fi
rm -f "$BUILD_LOG"

echo "== 3. Axiom audit (lake env lean Audit.lean) =="
AUDIT_LOG="$(mktemp)"
lake env lean Audit.lean > "$AUDIT_LOG" 2>&1 || { cat "$AUDIT_LOG"; rm -f "$AUDIT_LOG"; fail "Audit.lean failed"; }
cat "$AUDIT_LOG"
"$PY" - "$AUDIT_LOG" <<'PYEOF'
import re, sys
out = open(sys.argv[1], encoding="utf-8").read()
if re.search(r":\d+:\d+: (error|warning)", out):
    sys.exit("audit: errors or warnings in Audit.lean")
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
for name, ax in rows:
    extra = {a.strip() for a in ax.split(",") if a.strip()} - allowed
    if extra:
        sys.exit(f"audit: {name} uses {sorted(extra)}")
required = {
    "Erdos719.erdos_719_r3_n10_from_middle",
    "Erdos719.Ten.primal_dual",
    "Erdos719.Ten.toPack",
    "Erdos719.Ten.primal_bound",
    "Erdos719.Ten.block_density",
    "Erdos719.Ten.shadow_incidence",
    "Erdos719.Ten.small_support_of_dense_links",
    "Erdos719.Ten.density_eight",
    "Erdos719.Ten.middle_from_link_peel",
    "Erdos719.TenLink.leaf",
    "Erdos719.TenLink.step",
    "Erdos719.TenLink.peel_of_charge",
    "Erdos719.TenLink.charge_of_seven",
    "Erdos719.erdos_719_r3_n10_of_t_4_5",
    "Erdos719.erdos_719_r3_n10",
    "Erdos719.RankThreeClosing.block_size",
    "Erdos719.RankThreeClosing.shadow_sub",
    "Erdos719.RankThreeClosing.second_extension",
    "Erdos719.RankThreeClosing.free_core_bound",
    "Erdos719.RankThreeClosing.pack_lift",
    "Erdos719.RankThreeClosing.template_average",
    "Erdos719.RankThreeClosing.packing_cover",
    "Erdos719.RankThreeClosing.decompose",
    "Erdos719.RankThreeClosing.blocking_lemma_imp_erdos_719_r3",
    "Erdos719.RankThreeClosing.hall_link_peel",
    "Erdos719.RankThreeClosing.deg_two_shared_tip_peel",
    "Erdos719.RankThreeClosing.prepaid_block_discharge",
    "Erdos719.RankThreeClosing.sparse_block_discharge",
    "Erdos719.RankThreeClosing.active_shadow_discharge",
    "Erdos719.RankThreeClosing.minimum_template",
    "Erdos719.RankThreeClosing.residual_imp_erdos_719_r3",
    "Erdos719.RankThreeClosing.maximum_hits_block",
    "Erdos719.RankThreeClosing.exterior_projects",
    "Erdos719.RankThreeClosing.exterior_link_second",
    "Erdos719.RankThreeClosing.link_vertex_cover_peel",
    "Erdos719.erdos_719_quasipoly_cone",
    "Erdos719.erdos_719_quasipoly",
    "Erdos719.quasiPolyExp_linear_log",
    "Erdos719.erdos_719_pure_quasipoly",
    "Erdos719.erdos_719_degree_cone",
    "Erdos719.erdos_719_superpoly",
    "Erdos719.superPolyExp_unbounded",
    "Erdos719.erdos_719_all_poly_degrees",
    "Erdos719.erdos_719_four_r_ge_ten",
    "Erdos719.erdos_719_cubic_01048_ge_20",
    "Erdos719.erdos_719_cubic_0093_ge_20",
    "Erdos719.erdos_719_cubic_01071_ge_58",
    "Erdos719.erdos_719_cubic_01235_ge_83",
    "Erdos719.erdos_719_cubic_01482_ge_137",
    "Erdos719.erdos_719_cubic_01500_ge_150",
    "Erdos719.erdos_719_quadratic_050_ge_50",
    "Erdos719.erdos_719_quadratic_060_ge_58",
    "Erdos719.erdos_719_quadratic_100_ge_83",
    "Erdos719.erdos_719_quadratic_200_ge_137",
    "Erdos719.erdos_719_cubic_025_ge_300",
    "Erdos719.erdos_719_cubic_053_ge_500",
    "Erdos719.erdos_719_cubic_100_ge_1000",
    "Erdos719.erdos_719_cubic_150_ge_3000",
    "Erdos719.erdos_719_cubic_200_ge_10000",
    "Erdos719.erdos_719_quartic_001_ge_2500",
    "Erdos719.erdos_719_quartic_015_ge_10000",
    "Erdos719.erdos_719_quartic_050_ge_50000",
    "Erdos719.erdos_719_quartic_125_ge_1000000",
    "Erdos719.erdos_719_codim_le_two",
    "Erdos719.erdos_719_codim_three",
    "Erdos719.erdos_719_codim_four",
    "Erdos719.Codim4Cone.erdos_719_codim_four_all_r_ge_2",
    "Erdos719.erdos_719_le_two_r_sub_one",
    "Erdos719.erdos_719_le_two_r",
    "Erdos719.erdos_719_le_two_r_add_one",
    "Erdos719.erdos_719_linear_127_40",
    "Erdos719.erdos_719_of_packing_le_three",
    "Erdos719.erdos_719_even_five_halves",
    "Erdos719.erdos_719_r6_n15",
    "Erdos719.erdos_719_quadratic_cone",
    "Erdos719.erdos_719_three_r_ge_25",
    "Erdos719.quadratic_implies_linear_4047_1120_ge_24",
    "Erdos719.erdos_719_linear_4047_1120_ge_24",
    "Erdos719.erdos_719_r3_n8",
    "Erdos719.erdos_719_r3_n9",
    "Erdos719.erdos_719_r4_n10",
    "Erdos719.erdos_719_r4_n11",
    "Erdos719.erdos_719_r5_n11",
    "Erdos719.erdos_719_r5_n12",
    "Erdos719.erdos_719_r6_n12",
    "Erdos719.cliqueExtremalNumber_9_3_4_ge_54",
    "Erdos719.cliqueExtremalNumber_10_3_4_ge_75",
    "Erdos719.cliqueExtremalNumber_11_3_4_ge_102",
    "Erdos719.cliqueExtremalNumber_12_3_4_ge_136",
    "Erdos719.erdos_719_r3_n10_of_t_not_4_5",
    "Erdos719.erdos_719_r3_n11_of_t_not_4_to_9",
    "Erdos719.erdos_719_r3_n12_of_t_not_4_to_12",
    "Erdos719.erdos_719_universal_d0_three_cone",
    "Erdos719.erdos_719_three_r_ge_eight",
    "Erdos719.erdos_719_r6_n14",
    "Erdos719.erdos_719_r7_le_19",
    "Erdos719.erdos_719_two",
    "Erdos719.erdos_719_r2_n5",
    "Erdos719.erdos_719_r2_n6",
    "Erdos719.erdos_719_cubic_0081_ge_70",
    "Erdos719.erdos_719_cubic_0092_ge_80",
    "Erdos719.erdos_719_cubic_0107_ge_100",
    "Erdos719.erdos_719_cubic_0154_ge_200",
    "Erdos719.erdos_719_cubic_0212_ge_1000",
    "Erdos719.erdos_719_cubic_0226_ge_10000",
    "Erdos719.erdos_719_cubic_0235_ge_1000000",
    "Erdos719.erdos_719_quadratic_055_ge_70",
    "Erdos719.erdos_719_r2_log_r_ge_70",
    "Erdos719.SmallThreeR.erdos_719_r6_le_18",
    "Erdos719.SmallThreeR.erdos_719_r7_le_21",
    "Erdos719.SmallThreeR.erdos_719_r8_le_27",
    "Erdos719.SmallThreeR.erdos_719_three_r_ge_six",
    "Erdos719.SmallThreeR.erdos_719_three_r_ge_eight",
    "Erdos719.SmallThreeR.erdos_719_e1_cone_ge_six",
    "Erdos719.SmallThreeR.erdos_719_pure_r6_n18",
    "Erdos719.SmallThreeR.erdos_719_pure_r7_n21",
    "Erdos719.SmallThreeR.erdos_719_pure_r8_n27",
    "Erdos719.Coverage.coverage_three_r",
    "Erdos719.erdos_719_r4_n12",
    "Erdos719.Coverage.coverage_three_r_except_r5",
    "Erdos719.R5N15.priceBound_all",
    "Erdos719.erdos_719_pure_r5_n15",
    "Erdos719.erdos_719_r5_le_15",
    "Erdos719.erdos_719_r5_n13",
    "Erdos719.erdos_719_r5_n14",
    "Erdos719.erdos_719_r5_n15",
    "Erdos719.Coverage.coverage_three_r_all",
}
missing = sorted(required - {n for n, _ in rows})
if missing:
    sys.exit(f"audit: missing required declarations {missing}")
print(f"audit OK ({len(rows)} declarations, axioms within {sorted(allowed)})")
PYEOF
rm -f "$AUDIT_LOG"

echo "== 4. Python checkers (standard library only) =="
run_py() {
  echo "-- python3 $*"
  local out
  out="$("$PY" -B "$@")" || { echo "$out"; fail "python3 $* failed"; }
  echo "$out" | grep -E '"status"|"violates_erdos_719"|"slack"' | head -5 || true
}
run_py scripts/verify_719_bank.py --self-test
run_py scripts/verify_719_ext_bank.py --self-test
run_py scripts/verify_719_quad_bank.py --self-test
run_py scripts/verify_719_quad_bank.py --check data/quad/witnesses/H3_11_1.json --cover data/quad/cover3_11.json
run_py scripts/verify_codim4.py --self-test

echo "== 5. Papers present =="
for p in erdos719_codim4 erdos719_extended_cone erdos719_quadratic_cone; do
  [ -s "paper/$p.tex" ] && [ -s "paper/$p.pdf" ] || fail "paper/$p.tex or .pdf missing"
done
echo "papers OK"

trap - ERR
echo "VERIFY_OK"
