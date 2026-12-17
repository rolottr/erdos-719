#!/bin/bash
set -euo pipefail
taskset -pc 8-15 "$$"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PATH="$PWD/../../_tools/venv/bin:$PATH"
export PYTHONPATH="$PWD/libs${PYTHONPATH:+:$PYTHONPATH}"
python -c 'import pynauty, highspy, pysat; assert __debug__'
pids=()
for spec in "3 8 20" "3 9 30" "3 10 45" "4 9 30" "4 10 50" "5 10 51"; do
    set -- $spec
    python covers.py "$@" > "cover${1}_$2.txt" &
    pids+=("$!")
done
g++ -std=c++20 -O3 -march=native pure.cpp -o pure
python shapes.py 10 5 > shapes.txt
for i in 1 2 3 4 5; do
    ./pure 10 "$i" < "p10_$i.txt" > "p$i.log"
    test "$(wc -l < "p$i.log")" -eq "$(wc -l < "p10_$i.txt")"
    tail -1 "p$i.log"
done > pure.txt
python groups.py > groups.txt
python orbits.py 15 7 495 > orbit15.txt
for pid in "${pids[@]}"; do wait "$pid"; done
g++ -std=c++20 -O3 anneal.cpp -o anneal
python coupled.py > coupled.txt
python verify.py > checks.json
