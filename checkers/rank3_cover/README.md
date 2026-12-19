# Rank-three covering check (version 2.6)

Own-code exhaustive search for this statement: for every finite family $F$ of four-sets with packing number $\nu(F) \le 6$, the cover number $\tau(F)$ is at most $3\nu(F)$. Two blocks are packing-compatible when they share at most two points, $\nu(F)$ is the largest number of pairwise compatible members, and $\tau(F)$ is the least number of triples such that every member of $F$ contains one of them.

This is a computer-assisted check, not a Lean proof. `verify.sh` does not run it. The result, its evidence, its limits and the prior work are described under "Changes in 2.6" in the README of the repository. Nothing in this folder is claimed as new: an outside repository claims the same inequality for packing numbers up to 8.

## Files

| File | Content |
|---|---|
| `cover2.cpp` | The check. Modes: `gen` (shape lists), `legacy` (an earlier enumeration with one common extra point, kept as a control at $k \le 3$) and `check` (the complete check) |
| `cover3.cpp` | `cover2.cpp` plus the option to divide the check of one shape into independent parts: parts of the tuples, parts of the transversals, and chunks of the first pass. The search itself is not changed |
| `verify_fam.cpp` | Stand-alone second check of one family, with two differently written exact routines (for the event of a printed violation) |
| `shapes_k3_all.txt` | all shapes with 1, 2 and 3 blocks (1, 3 and 15) |
| `shapes4_conn.txt`, `shapes5_conn.txt` | the connected shapes with 4 and 5 blocks (39 and 568) |
| `shapes_old_all.txt` | all shapes with 1 to 5 blocks (2,161), the input of the legacy control |
| `controls.sh` | builds the three programs and runs the small-order controls; ends with `CONTROLS_OK` |
| `split_sums.py` | compares split runs of `cover3` with the unsplit run |

A shape line is `k` followed by the point numbers of its `k` blocks, four per block. The list of the 17,421 connected shapes with six blocks is not stored. `cover3 gen 6 conn 4` regenerates it in about a second; its SHA-256 is `c308eda91e81a0740c244e566de763d9f89d3c2539c54567fe816dd7bd0e677c`, and `controls.sh` prints the digest of the list it generates.

## Build and controls

From the root of the repository:

```sh
sh checkers/rank3_cover/controls.sh
```

This needs a C++17 compiler (`c++` by default; set `CXX` to use another) and Python 3. It takes about 20 seconds, writes its binaries and logs to `build/` (ignored by git) and ends with `CONTROLS_OK`. It runs:

1. `cover2 legacy shapes_old_all.txt 3`: the 19 shapes with at most 3 blocks give 5, 33 and 2,441 maximal families and the largest cover numbers 3, 6 and 9.
2. `cover2 check` under the real budget $3k$: all shapes at $k = 1$, 2, 3 (1, 3, 15 shapes) and the connected shapes at $k = 4$ and 5 (39 and 568): 0 violations, 0 undecided, no family left for the exact routine; 81 assignments of points at $k = 4$ and 30,111 at $k = 5$.
3. `cover3` without a split prints the lines of `cover2` at $k = 4$.
4. `cover3` with the tuples of each shape split into two parts, and with the first pass split into four chunks, at $k = 4$: for every shape the parts give the unsplit counts again (`split_sums.py`).
5. A forced budget of 8 at $k = 3$: the search reaches 162 families of exact cover number 9 and reports them, unsplit and in four chunks, with the same 162 families.
6. The generator gives the 17,421 connected shapes with six blocks.
7. `verify_fam` on a known family gives $\nu = 3$ and $\tau = 9$ by both routines.

The search at packing number 6 is not run by `controls.sh`.

## The search at packing number 6

Inputs and totals, for the record. They were not recomputed for version 2.6.

- `cover2 check shapes6_conn.txt 6 8` (budget 18): 17,420 of the 17,421 connected shapes finished, with 0 violations and 0 undecided. The last shape in the list, number 17414, was too slow in one piece.
- `cover3 check shapes6_conn.txt 6 1 17414 17415 0 - 0/1 0/1 p/4096` for `p` = 0 to 4095: shape 17414 in 4,096 chunks of the first pass. The final summary of the run reports 4,096 of 4,096 parts done; 4,096 `END` lines with 4,096 distinct chunk numbers; no part with `reached` other than 25 or `generated` other than 203; `processed` = 25 in every part; no chunk number twice. Totals over the parts: private nodes 58,230,200, leaves 0, largest exact cover number none (no family reached the exact routine), violations 0, undecided 0, transversals 2,198,320, nodes of the first pass 18,250,569,768.

So all 17,421 connected shapes pass with 0 violations and 0 undecided.

## The reduction, in short

Fix $k = \nu(F)$ and a maximum packing $M$ of $k$ blocks. Every member of $F$ outside $M$ contains a triple of some packed block (otherwise it could be added to $M$). A member with triples of two packed blocks lies in the union of the packed blocks; these members form a finite set $D(M)$, at most 60 for $k = 6$. A member with a triple of exactly one packed block $A$ is that triple with one further point, and all such members of $A$ share the further point (otherwise two of them could replace $A$ and give a larger packing). So a family is given by a shape, a subset $D$ of $D(M)$, and for each packed block a point and a set of its triples.

The program enumerates the shapes and, for each connected one, the subsets $D$ of $D(M)$ that keep the packing number at $k$ and are not met by a choice of two triples per block (the first pass; its output is called the transversals). Every other $D$ has an explicit system of $3k$ triples whatever the points are. In the second pass the program assigns the points block by block, up to the automorphisms of the shape, and examines an assignment when no automorphism makes it lexicographically smaller. A block takes a new point outside the shape (a new one, or one that an earlier block has taken), or it takes a point of a class of points of the shape that lie in the same packed blocks and outside this block, provided such a point has a triple of the block that a member could extend. Inside such a class of $m$ points the block either joins a group of earlier blocks that share one point of the class, or it opens the next group, which receives the next point of the class; a class hosts at most $m$ groups. After each block the program tests whether a superfamily of the current one has an explicit system of at most $3k$ triples, and drops the branch if so. A family that is still there at the end has its cover number computed exactly by branch and bound with a node budget of $3 \times 10^7$; exceeding the budget counts as undecided.

The first version of the program kept one point per "signature class", a finer grouping. That step of its reduction was false (two blocks can use two distinct points of one class, and the family with one point does not bound the other). The corrected program uses the automorphisms of the shape alone, as described above. For $k \le 3$ the second pass never runs under the real budget, so those results did not depend on the step.

## Provenance and limits

- The programs are own code, written and run by GLM sessions (one model family). The proof of the corrected reduction step was written by one of these sessions. No session of another model family has read it, and no human has reviewed it.
- The cross-checks recorded for the reduction: the corrected program and a plain enumeration (every point of the union outside the block, automorphisms as the only reduction) examine the same assignments at $k = 5$ under the real budget (30,111 in both, 0 of 568 shapes differ) and at $k = 4$ on one shape with a forced budget (the same 37 assignments and the same verdicts for 10,103 final families, largest exact cover number 12).
- The split program was compared with the unsplit program before the production run: 47 checks on one machine and 51 on another, 0 failures, covering tuple parts, transversal parts, chunks of the first pass with two prefix decisions, and the union of the reported families. Eight further checks on the first machine, with six prefix decisions, also passed.
- Not in this folder: the run logs, the list of shapes with six blocks (regenerable), and the session reports with the full reduction (Lemmas 1 to 6 and the corrected step with its counterexample). The comment at the top of `cover2.cpp` refers to two of these reports by name; they are internal documents and are not published here.
- Not in this repository: the integer certificates for packing numbers 7 and more, and the checker for them, that the chain from this inequality to fifteen vertices uses.
- The automorphism list of a shape is cut at 20,000 entries; by the argument recorded in the reports this can only add work. The cut is reached for one shape at $k = 6$.
- The exact value of the cover number was never computed under the real budget at $k \ge 4$, because every family was settled by an explicit system before the end. The exact routine was exercised only under forced smaller budgets (control 5 above).

## Digests of the sources

MD5, as recorded for the runs: `cover2.cpp` `803576e9dc68decd5abb81c0e0406ac0`, `cover3.cpp` `d21c0276a58bb2da5d5fdb9ca3b5250d`. The sources are published unchanged. SHA-256:

```
42db05b2150e06a52f869e0c15e8b09d18c59cd1f4144c667a60b9f0e05ce6db  cover2.cpp
03907187d4c72192757b3dcf07d36cdf3922f05b9ede2244278dd7af72396ecb  cover3.cpp
ff35644e5adc5b07b49779a301ff317a486d2da238e55b49ae985ea1c40002e4  verify_fam.cpp
f3068154cf27f2722fa6a6257f94bdd73a06b1d78f1f20816e8aecc6c79e1fed  shapes_k3_all.txt
ee2e3d0c3f9daa338da028e55b9c46ca0ee3bd9ffaa9cc21302bcd95b83917a5  shapes4_conn.txt
b930c350b142936097824511c24fbd48d425802f44513406844c74d105407e8a  shapes5_conn.txt
726a1b3bd84668b1a5084f29324540e452f30d315881cd1fd4589aceee1a2078  shapes_old_all.txt
```
