#!/bin/bash
set -euo pipefail
taskset -pc 8-15 "$$"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
# Record of the search runs. Set PY to a Python with the packages these scripts import.
PY=${PY:-python3}
for n in 7 8 9 10 11 12; do "$PY" designs.py "$n"; done > designs.txt
"$PY" coupled.py > final.txt
g++ -O3 -std=c++20 anneal.cpp -o anneal
"$PY" run_sa.py > sa.txt
"$PY" cases.py > cases.txt
g++ -O3 -march=native -std=c++20 sharp.cpp -o sharp
for n in 8 10; do
    "$PY" shapes.py "$n"
    for f in p"${n}"_*.txt; do
        t=${f#*_}
        t=${t%.txt}
        ./sharp "$n" "$t" < "$f" > "${f%.txt}.log"
        "$PY" replay.py "$n" "$t" > "r${n}_$t"
    done
done
"$PY" summarize.py > sharp.txt
