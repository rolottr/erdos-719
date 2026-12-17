# Bank 719 · Triple excess and the nine-point decomposition

**Pass for the standalone draft.** `erdos_719_r3_n9` proves #719 for every triple system on nine points. The other three final wrappers retain packing hypotheses. At eleven and twelve they also take density hypotheses supplied by the [finite draft](bank_719_quad_finite_codex_check.md). I found no mathematical or kernel blocker. The draft remains outside `formal/`.

## Reproduction and scope

From `wt/agent-c` at `6b0bd76` I checked that `94550077` and `0a4cdbe` agree on `formal/`, `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`. The scratch path was absent at the start. The commands below reproduce the check, using AWK for the same query expansion I generated with Python. The only overlay matched the Git blob byte for byte, SHA-256 `48718502a0708002b29a954ae377a92701ae1ef650636e2387947506ca1e44eb`.

```zsh
d=/tmp/check_719_quad_ex
f=experiments/bank_719_quad/Erdos719ExcessR3.lean
mkdir "$d"
git archive 94550077d877d2b6ef3b26da8bead8bb16787bfb | tar -xf - -C "$d"
mkdir -p "$d/.lake" "$d/${f:h}"
ln -s <workspace>/infra/.lake/packages "$d/.lake/packages"
git show 8fb76dd7374efbdd63322c6e77c5934cd8e85329:$f > "$d/$f"
cd "$d"
shasum -a 256 "$f"
export ELAN_HOME=<workspace>/_tools/elan
export PATH="$ELAN_HOME/bin:$PATH" GIT_ALLOW_PROTOCOL=file
lake build formal
flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lake env lean $flags "$f"
cp "$f" All.lean
awk '/^(def|theorem) / {name[++n]=$2}
     /^#print axioms / {seen[$3]=1}
     END {print ""; for(i=1;i<=n;i++) if(!(name[i] in seen))
            print "#print axioms Erdos719.ExcessR3." name[i]}' "$f" >> All.lean
lake env lean $flags All.lean
```

Lean and Mathlib 4.34.1. The offline build completed successfully (8,939 jobs). Both strict checks exited 0 without warnings. For `All.lean` I copied the draft and appended qualified `#print axioms` commands in source order for all public declarations missing from its 20 queries. These were `cliqueExtremalNumber_ge_of_checkHitting4` and ten definitions. I matched all 31 names individually. All 21 public theorems use exactly `propext`, `Classical.choice` and `Quot.sound`. One definition uses all three, one uses `propext` and `Quot.sound`, five use only `propext` and three use none. The source also has ten private lemmas, five private theorems and two private definitions.

After stripping nested `/- … -/` blocks and `--` line comments, token-boundary searches found **zero each** for `sorry`, `admit`, `native_decide`, `decide +kernel` (flexible whitespace), `axiom`, `unsafe`, `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. The finite checks use ordinary `decide` and definitional reduction. After verification, Python `shutil.rmtree` removed the scratch tree and `os.path.lexists` confirmed absence.

## Mathematical checks

I compared the statements with the archived `formal/Erdos719/{Definitions,Lemmas,ExtendedCone}.lean`, the [Round 3 data](../experiments/deep_b_719/agent_g_r3/) and the [research note](../experiments/bank_719_quad/note/erdos719_quadratic_cone.pdf). Line numbers refer to the overlaid draft.

**Pair count (46–305).** For \(n\ge4\), let \(m\) count missing triples, \(j_Q\) those in a four-set \(Q\), and \(d_p\) those containing a pair \(p\). Exactly \(g\) four-sets have \(j_Q=0\). The theorem only inspects the triple layer of \(H\), so it needs no uniformity hypothesis. Each missing triple extends in \(n-3\) ways and contains three pairs. Thus \(\sum j_Q=(n-3)m\) and \(\sum d_p=3m\).

Both sums of binomial coefficients count the same **unordered** pairs of distinct missing triples. Two in a four-set have union that entire set. Two containing a fixed pair have intersection exactly that pair. Conversely union size four is equivalent to intersection size two. Taking union and intersection recovers the unique indices, proving disjointness of both fiber partitions and
\(\sum_Q\binom{j_Q}2=\sum_p\binom{d_p}2\).
For \(j=0,\ldots,4\) the slack in \(2+\binom j2\le2\mathbf1_{j=0}+2j\) is \(0,0,1,1,0\). The slack in \(d\le\binom d2+1\) is \((d-1)(d-2)/2\), nonnegative for integral \(d\ge0\). Summing gives exactly `quadratic_excess_r3`,
\[
2\binom n4+3m\le 2g+2(n-3)m+\binom n2.
\]
The note's (4) retains the full overlap sum before the second estimate.

**Transfer (309–371).** For \(n=r+k\), \(k\ge1\), put \(G=\) `uncovered r k H`. Complementation bijects its holes with cliques. The strict packing condition \(|A\cap B|+2<k\) makes distinct complementary cliques edge-disjoint. For uniform \(H\), `decomposition_of_packing` adds all remaining single edges, giving the required sizes, union and disjointness and \(|D|+r|P|=|H|=\binom nr-m\). In `erdos_719_of_ex_lower_and_slack` **any** packing with \(c\le m+r|P|\) suffices given \(\binom nr-c\le\mathrm{ex}_r\). The proof works also with truncated natural subtraction. At \(r=3\), `excess_r3_or_decomp` chooses a maximum packing. Its second branch supplies membership, packing, maximal cardinality, \(m+3t<c\) and the displayed inequality with \(t=|P|\), \(g=|G|\).

**Independent cover checks (376–1069).** I extracted masks and occupancy patterns directly from the Lean text. For each order I checked distinctness, range and weight, then counted missing faces in every four-set independently. The four histogram entries count sets with exactly one, two, three and four missing faces. No set had zero.

| \(n\) | Missing triples | Four-sets hit | Histogram | Certified lower bound on \(\mathrm{ex}_3(n,K_4^3)\) |
|---:|---:|---:|---|---:|
| 9 | 30 | 126/126 | 87, 30, 3, 6 | 84 − 30 = 54 |
| 10 | 45 | 210/210 | 138, 52, 7, 13 | 120 − 45 = 75 |
| 11 | 63 | 330/330 | 213, 83, 11, 23 | 165 − 63 = 102 |
| 12 | 84 | 495/495 | 336, 108, 0, 51 | 220 − 84 = 136 |

* At nine and ten the input lists match [Round 2](../experiments/deep_b_719/agent_g_r2/) `cover3_9.json` and `cover3_10.json` in order. XOR with 511 and 1023 takes complements. For masks below \(2^n\), \(n\le12\), three disjoint nibbles give the exact weight. `checkHitting4` tests containment by bitwise AND on every increasing quadruple. Sorting a putative clique yields such a quadruple. Even with repeated masks, removing the decoded family costs at most the list length.
* At eleven I parsed all 35 nonzero \((a,b)\) entries of `miss11Tab`. They have distinct keys and exactly 63 set bits, all with \(a<b<c<11\) for bit \(c\). Sorting the resulting triple masks gives exactly the sorted complements of the 63 eight-sets in `cover3_11.json` (full mask 2047). The orders differ. `checkHit11` tests \(abc,abd,acd,bcd\), and `hmem_M` transfers each successful bit to the actual deletion family.
* At twelve the proof is algebraic. The classes are \(\lfloor x/4\rfloor\) on `Fin 12`. The retained patterns \(111,210,021,102\) give disjoint injective images of sizes \(4^3,24,24,24\). This is precisely Section 6 and Round 3's `verify.py`, with the singleton in the successor class. A four-set either contains a monochromatic triple or has profile \(2+2\) or \(2+1+1\), each admitting a doubled class with a point in its predecessor. These excluded triples number \(3\binom43+3\binom42\cdot4=84\). No lookup table or external covering lower bound enters the proof.

**Density and wrapper hypotheses (1071–1244).** I decoded `Ext.code9Masks` and `code30Fin10`. The 18 and 30 weight-four words have minimum distance four and 72 and 120 distinct triple deletions respectively. The latter exhaust all triples. In `checkCode12`, \(j=i+1+d\) ranges exactly over later indices. The intersection test forbids duplicates. Complementation preserves distance and gives weights five and six. By `permutation_averaging`, `density_r3_n9` and `density_r3_n10` give \(g\le7t\) for **any** packing bound, since \(126/18=210/30=7\).

Write \(B(u)\) for `PackingBound k (uncovered 3 k H) u`, equivalent to \(t\le u\) for the maximum size \(t\). All four wrappers take \(H\) and `hH : H.IsUniform 3` and conclude existence of an `IsCompleteHypergraphDecomposition 3` with cardinality at most `Hypergraph.cliqueExtremalNumber n 3 4`. Substituting \(m\le c-1-3t\) and the indicated density into the excess inequality gives the last column in the second branch.

| Final wrapper | Additional `hdens` | `ht` | Necessary inequality |
|---|---|---|---|
| `erdos_719_r3_n9` | none | none | \(13t\le45\) |
| `erdos_719_r3_n10_of_t_not_4_5` | none | \(B(3)\lor\neg B(5)\) | \(19t\le109\) |
| `erdos_719_r3_n11_of_density_and_t_not_4_to_9` | \(\forall u, B(u)\to7g\le66u\) | \(B(3)\lor\neg B(9)\) | \(141t\le1407\) |
| `erdos_719_r3_n12_of_density_and_t_not_4_to_12` | \(\forall u, B(u)\to17g\le165u\) | \(B(3)\lor\neg B(12)\) | \(435t\le5457\) |

Thus the second branch forces \(t\le3,5,9,12\) respectively. `ExtSmall.erdos_719_of_packing_le_three` handles every small branch. The other allowed branches contradict these bounds. At eleven and twelve `QuadFinite.density_r3_n11` and `density_r3_n12` at `14bbb57` apply via `uncovered_isUniform`, but the draft does not import them. The weaker thresholds 11 and 14 follow by monotonicity. The sharper thresholds 10 and 13 overlap the note's six-point ranges at their upper endpoints. This draft alone leaves sizes 4–5, 4–9 and 4–12 respectively at orders 10–12.

## Complete axiom output

```text
'Erdos719.ExcessR3.quadratic_excess_r3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_of_ex_lower_and_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.excess_r3_or_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.cliqueExtremalNumber_9_3_4_ge_54' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.cliqueExtremalNumber_10_3_4_ge_75' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.cliqueExtremalNumber_11_3_4_ge_102' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.cliqueExtremalNumber_12_3_4_ge_136' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.density_r3_n9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.density_r3_n10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n9_of_cover30' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n10_of_cover45_and_t_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n10_of_t_not_4_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n11_of_cover63_and_t_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n11_of_cover63_and_t_ge_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n11_of_density_and_t_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n11_of_density_and_t_not_4_to_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n12_of_density_and_t_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n12_of_density_and_t_ge_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.erdos_719_r3_n12_of_density_and_t_not_4_to_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos719.ExcessR3.pop4' does not depend on any axioms
'Erdos719.ExcessR3.pop12' depends on axioms: [propext]
'Erdos719.ExcessR3.maskFin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.finsetMask' depends on axioms: [propext, Quot.sound]
'Erdos719.ExcessR3.checkHitting4' depends on axioms: [propext]
'Erdos719.ExcessR3.cliqueExtremalNumber_ge_of_checkHitting4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.ExcessR3.checkCode12' depends on axioms: [propext]
'Erdos719.ExcessR3.miss30Fin9' depends on axioms: [propext]
'Erdos719.ExcessR3.miss45Fin10' depends on axioms: [propext]
'Erdos719.ExcessR3.code30Fin10' does not depend on any axioms
'Erdos719.ExcessR3.miss11Tab' does not depend on any axioms
```
