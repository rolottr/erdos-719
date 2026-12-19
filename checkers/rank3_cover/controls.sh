#!/bin/sh
# Build the three programs and run the small-order controls of the rank-three covering check.
# Usage:  sh checkers/rank3_cover/controls.sh        (from any directory; needs c++ and python3)
# Binaries and logs go to checkers/rank3_cover/build/, which git ignores.  About one minute.
# The full search at packing number 6 is NOT run here.
set -eu
cd "$(dirname "$0")"
CXX="${CXX:-c++}"
PY="${PYTHON:-python3}"
mkdir -p build
for p in cover2 cover3 verify_fam; do
  "$CXX" -O2 -std=c++17 -pthread -o "build/$p" "$p.cpp"
done
echo "built cover2, cover3, verify_fam with: $CXX"

fail() { echo "CONTROL FAILED: $*" >&2; echo "CONTROLS_FAILED"; exit 1; }
has() { grep -q -- "$1"; }
# drop the running time (and the split suffix) at the end of a shape line
norm() { sed -E 's/\) [0-9.]+s( part=[0-9/ ]+)?$/)/'; }

# 1. Legacy enumeration at k <= 3 (the earlier single-point enumeration, with the exact routines).
./build/cover2 legacy shapes_old_all.txt 3 > build/legacy.out || fail "legacy run"
has 'k=1: maximal families 5, max tau 3 ' < build/legacy.out || fail "legacy k=1"
has 'k=2: maximal families 33, max tau 6 ' < build/legacy.out || fail "legacy k=2"
has 'k=3: maximal families 2441, max tau 9 ' < build/legacy.out || fail "legacy k=3"
[ "$(grep -c '^shape ' build/legacy.out)" = 19 ] || fail "legacy: shape count"
[ "$(grep -c COUNTEREXAMPLE build/legacy.out)" = 0 ] || fail "legacy: counterexample printed"
echo "legacy k<=3 OK (19 shapes; maximal families 5, 33, 2441; largest tau 3, 6, 9)"

# 2. Complete check at k = 1, 2, 3 (all shapes) and k = 4, 5 (connected shapes) under the real budget 3k:
#    (1, 3 and 15 shapes): no violation, no undecided family, no family left for the exact routine.
for pair in 1:1 2:3 3:15; do
  k="${pair%%:*}"; n="${pair##*:}"
  ./build/cover2 check shapes_k3_all.txt "$k" 1 > "build/c2_k$k.raw" 2> "build/c2_k$k.err" || fail "check k=$k"
  has "DONE k=$k shapes=$n max_tau=-1 violations=0 undecided=0 tuples=0 private_nodes=0 leaves=0 " < "build/c2_k$k.raw" || fail "check k=$k"
done
./build/cover2 check shapes4_conn.txt 4 1 > build/c2_k4.raw 2> build/c2_k4.err || fail "check k=4"
has 'DONE k=4 shapes=39 max_tau=-1 violations=0 undecided=0 tuples=81 private_nodes=5 leaves=0 ' < build/c2_k4.raw || fail "check k=4"
./build/cover2 check shapes5_conn.txt 5 1 > build/c2_k5.raw 2> build/c2_k5.err || fail "check k=5"
has 'DONE k=5 shapes=568 max_tau=-1 violations=0 undecided=0 tuples=30111 private_nodes=71437 leaves=0 ' < build/c2_k5.raw || fail "check k=5"
echo "cover2 check k<=5 OK (15, 39 and 568 shapes at k = 3, 4, 5; 0 violations, 0 undecided, 0 leaves)"

# 3. cover3 without a split gives the lines of cover2.
norm < build/c2_k4.raw | sort > build/c2_k4.sorted
./build/cover3 check shapes4_conn.txt 4 1 > build/c3_k4.raw 2> build/c3_k4.err || fail "cover3 unsplit"
norm < build/c3_k4.raw | sort > build/c3_k4.sorted
cmp -s build/c2_k4.sorted build/c3_k4.sorted || fail "cover3 without split differs from cover2 at k=4"

# 4. A split of the tuples into two parts, and of the first pass into four chunks: the parts give the unsplit run again.
for r in 0 1; do
  ./build/cover3 check shapes4_conn.txt 4 1 0 39 0 - "$r/2" > "build/c3_t$r.raw" 2> "build/c3_t$r.err" || fail "tuple split $r/2"
done
"$PY" split_sums.py build/c3_k4.err build/c3_t0.err build/c3_t1.err || fail "tuple split at k=4"
for p in 0 1 2 3; do
  ./build/cover3 check shapes4_conn.txt 4 1 0 39 0 - 0/1 0/1 "$p/4" > "build/c3_d$p.raw" 2> "build/c3_d$p.err" || fail "first-pass split $p/4"
done
"$PY" split_sums.py build/c3_k4.err build/c3_d0.err build/c3_d1.err build/c3_d2.err build/c3_d3.err --chunks=4 || fail "first-pass split at k=4"
echo "cover3 splits OK at k=4 (two tuple parts and four chunks of the first pass give the unsplit counts)"

# 5. Forced budget 8 at k = 3: the search must reach families of exact tau 9 and report them.
#    Unsplit: 162 families (252 tuples, 262,428 private nodes, 182 leaves).  In four chunks: the same 162 families.
./build/cover2 check shapes_k3_all.txt 3 1 0 15 8 > build/c2_k3b8.raw 2> build/c2_k3b8.err || fail "forced budget 8"
has 'DONE k=3 shapes=15 max_tau=-1 violations=162 undecided=0 tuples=252 private_nodes=262428 leaves=182 ' < build/c2_k3b8.raw || fail "forced budget 8 at k=3"
[ "$(grep -c '^VIOLATION' build/c2_k3b8.err | tr -d ' ')" = 324 ] || fail "forced budget 8: violation lines"
[ "$(grep '^VIOLATION' build/c2_k3b8.err | sort -u | wc -l | tr -d ' ')" = 162 ] || fail "forced budget 8: distinct families"
for p in 0 1 2 3; do
  ./build/cover3 check shapes_k3_all.txt 3 1 0 15 8 - 0/1 0/1 "$p/4" > "build/c3_k3b8_d$p.raw" 2> "build/c3_k3b8_d$p.err" || fail "forced budget 8, chunk $p/4"
done
./build/cover3 check shapes_k3_all.txt 3 1 0 15 8 > build/c3_k3b8.raw 2> build/c3_k3b8.err || fail "forced budget 8, cover3 without split"
norm < build/c3_k3b8.raw | sort > build/c3_k3b8.sorted
norm < build/c2_k3b8.raw | sort > build/c2_k3b8.sorted
cmp -s build/c2_k3b8.sorted build/c3_k3b8.sorted || fail "forced budget 8: cover3 without split differs from cover2"
"$PY" split_sums.py build/c3_k3b8.err build/c3_k3b8_d0.err build/c3_k3b8_d1.err build/c3_k3b8_d2.err build/c3_k3b8_d3.err --chunks=4 || fail "forced budget 8, chunks"
cat build/c3_k3b8_d?.err | grep '^VIOLATION' | sort -u > build/c3_k3b8_chunks_families.txt
grep '^VIOLATION' build/c2_k3b8.err | sort -u > build/c2_k3b8_families.txt
cmp -s build/c2_k3b8_families.txt build/c3_k3b8_chunks_families.txt || fail "forced budget 8: the chunks report other families"
echo "forced budget 8 at k=3 OK (162 families of exact tau 9, unsplit and in four chunks)"

# 6. The generator reproduces the list of connected shapes with six blocks, the input of the packing-number-6 search.
./build/cover3 gen 6 conn 4 > build/shapes6_conn.txt 2> build/gen6.err || fail "generator"
[ "$(wc -l < build/shapes6_conn.txt | tr -d ' ')" = 17421 ] || fail "generator: shape count"
echo "generator OK (17421 connected shapes with six blocks), sha256:"
"$PY" -c "import hashlib; print(hashlib.sha256(open('build/shapes6_conn.txt','rb').read()).hexdigest())"

# 7. verify_fam on a known family: three blocks, every face extended at one common extra point.
printf '0,1,2,3\n4,5,6,7\n3,7,8,9\n0,1,2,10\n0,1,3,10\n0,2,3,10\n1,2,3,10\n4,5,6,10\n4,5,7,10\n4,6,7,10\n5,6,7,10\n3,7,8,10\n3,7,9,10\n3,8,9,10\n7,8,9,10\n' | ./build/verify_fam 3 > build/verify_fam.out || fail "verify_fam"
has 'nu=3 tau(exhaustive by size)=9 tau(include/exclude)=9 AGREE' < build/verify_fam.out || fail "verify_fam: unexpected result"
echo "verify_fam OK (nu 3, tau 9 by both routines)"

echo "CONTROLS_OK"
