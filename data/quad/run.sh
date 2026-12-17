#!/bin/bash
# Record of the search runs. Run only in a scratch copy of data/quad/ next to data/ext/.
# Needs a Python environment with the solver packages used by covers.py (CaDiCaL, pynauty).
set -euo pipefail
taskset -pc 8-15 "$$"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONPATH="$PWD/libs:$PWD/../ext"
cp ../ext/covers.py links.py
python links.py 3 11 63 >c311.txt
python -c 'import links; assert not links.links(11,8,62)' >c312.txt
python codes.py >codes.txt
python flags.py
for n in 11 12; do python more.py "$n"; done
for nm in '11 38' '11 41' '12 50' '12 59'; do python cert.py $nm; done
for f in core extend tabu; do g++ -O3 -march=native -std=c++20 "$f.cpp" -o "$f"; done
./tabu 11 7 84 719 > t84.txt
./tabu 11 6 100 719 > t100.txt
./tabu 12 7 176 9 > t176b.txt
python -Bu verify.py --write >checks.txt
python pack.py 12 7 >pack.txt
split -l 235000 p12_7.txt chunk
split -n l/6 p12_7.txt sub
for i in 1 2 3 4 5 6; do ./core 12 "$i" <"p12_$i.txt" |tail -1; done >pure.txt
for f in chunk??; do ./core 12 7 <"$f" |tail -1; done >>pure.txt
for f in sub??; do ./extend 11 7 <"$f" 2>"$f.count" | ./core 11 8 |tail -1; done >>pure.txt
