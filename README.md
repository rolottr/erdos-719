# Erdős Problem #719: Lean 4 proofs in bounded ranges

Version 2.6.0. For every fixed natural degree $d$, the decomposition bound holds for all sufficiently large ranks $r$ and every $n \le r^d$. Eight sharper cubic ranges begin at $r = 20$ and four quartic ranges begin at $r = 2500$. At $r \ge 10^6$ the quartic bound is $8n \le r^4$. Lean and Mathlib are pinned to `v4.37.0`. Version 2.6 adds no Lean theorem. It adds a computer-assisted check at rank three, the covering inequality $\tau \le 3\nu$ for families of four-sets with packing number at most 6, which is not a Lean proof (see [Changes in 2.6](#changes-in-26)), and it corrects two passages of this README.

Release status — **preliminary: wording review may follow**. The review history under [Provenance and AI assistance](#provenance-and-ai-assistance) lists, version by version, which statements a separate agent session checked: Claude Opus 5.5 checked the six Lean files of version 2.0.0, Codex (GPT-6) the five version 2.2 statements and the exception-free coverage theorem, and Gemini 4 Neon the version 2.3 theorems (the polynomial, cubic and quartic ranges), in two independent statement and axiom checks of 17 December 2026, one each for `Erdos719/SharperCubic.lean` and `Erdos719/SuperPoly.lean`, both made on the Lean `v4.34.1` sources before the port to `v4.37.0`. The version 2.3 theorems also passed the Lean kernel, the axiom audit of `verify.sh` and the registry's mechanical verification, which compares types and axioms and does not read the mathematics (its Comparator run is described separately in the review history). The rank-three material added in 2.6 is a computer-assisted check, not a Lean result.

The full problem is open. This repository does not solve it. Section [What is not claimed](#what-is-not-claimed) lists the limits.

## Changes in 2.6

Version 2.6.0 adds no Lean theorem and changes no Lean file. It adds a computer-assisted check at rank three, which is not a Lean proof, and it corrects two passages of this README that the editorial review of the version 2 registry submission asked for: the account of the polynomial-range proof under [Changes in 2.3](#changes-in-23), and the account of which statements were checked by whom under [Provenance and AI assistance](#provenance-and-ai-assistance).

### Rank three: the covering inequality for packing numbers up to 6

**Statement.** Blocks are four-sets. Two blocks are packing-compatible when they share at most two points. For a finite family $F$ of blocks, $\nu(F)$ is the largest number of pairwise compatible members and $\tau(F)$ the least number of triples such that every member of $F$ contains one of them. Checked: $\tau(F) \le 3\nu(F)$ for every $F$ with $\nu(F) \le 6$.

**Evidence class.** This is a computer-assisted check, not a Lean proof. It is not among the theorems that this repository proves in Lean, `Audit.lean` does not cover it, and `verify.sh` does not rerun it. For packing numbers up to 3 the inequality also follows from Parker's theorem (see [Prior work](#prior-work)), which this repository does not reprove.

**How it was checked.** By exhaustive search in own code. Fix $k = \nu(F)$ and a maximum packing $M$ of $k$ blocks. Every member of $F$ outside $M$ contains a triple of at least one packed block. A member that contains triples of two packed blocks lies in the union of the packed blocks. A member that contains a triple of exactly one packed block $A$ is that triple with one further point, and all such members of $A$ have the same further point, since otherwise the packing would not be maximum. So $F$ is given by the shape of $M$ (its type up to relabelling), a family $D$ of members of the second kind, and, for each packed block, a point and a set of its triples. The program enumerates the shapes with $k$ blocks and, for each connected shape, the families $D$ and the assignments of points, up to the automorphisms of the shape. It looks for an explicit system of at most $3k$ triples that meets every member, block by block, and drops a branch as soon as a superfamily has one. A family that is still there at the end has its cover number computed exactly. The program prints a family as a violation when the exact value exceeds $3k$, and counts a family as undecided when the exact routine runs out of its node budget. A shape that is not connected splits along its components, and the inequality for the parts gives it for the whole. The sources are in `checkers/rank3_cover/`, whose README describes the reduction and the commands.

**Results.** The search uses all shapes at $k \le 3$ and the connected ones at $k = 4$, 5 and 6. Up to relabelling there are 1, 3, 15, 126, 2,016 and 17,421 shapes with 1 to 6 blocks, of which 1, 1, 6, 39, 568 and 17,421 are connected.

| $k$ | shapes | assignments of points examined | families reaching the exact routine | violations | undecided |
|---:|---|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 | 0 |
| 2 | 3 | 0 | 0 | 0 | 0 |
| 3 | 15 | 0 | 0 | 0 | 0 |
| 4 | 39 connected | 81 | 0 | 0 | 0 |
| 5 | 568 connected | 30,111 | 0 | 0 | 0 |
| 6 | 17,421 connected | see the text | 0 | 0 | 0 |

At $k \le 3$ every family gets an explicit system of $3k$ triples before any point is assigned. At $k = 6$ the search ran in two parts. One program settled 17,420 shapes with 0 violations and 0 undecided families. The remaining shape (number 17414 in the list) was too slow in one piece, so a second program, the first one with the enumeration of one shape divided into independent parts, settled it in 4,096 parts. Every part reached the 25 assignments of points of the unsplit search. The parts together enumerate 2,198,320 families $D$ and visit 58,230,200 nodes, and no family reaches the end: 0 violations and 0 undecided. So all 17,421 connected shapes pass at packing number 6. The constant 3 cannot be lowered: a shape in which every triple of every block is extended by a new point of its own, with no member of the second kind, has $\nu = k$ and $\tau = 3k$, and when the budget is forced below $3k$ the search does reach such families and reports them (162 families of exact cover number 9 at $k = 3$ with budget 8).

**A corrected step.** A first version of the program grouped the points of a shape by a signature and kept one point per class. That step of its reduction was false. A counterexample is recorded in the working notes of that session, which are not published here. The corrected program reduces by the automorphisms of the shape alone. Two points that lie in the same packed blocks are interchangeable, and the blocks that use such a class of $m$ points may share points in groups, at most $m$ groups. The corrected program was run again at $k = 4$, 5 and 6. At $k \le 3$ the step is not used. The counts at $k = 4$ and 5 did not change, and for the 9,619 shapes at $k = 6$ that the first run had finished, both programs print the same line.

**Provenance.** The two programs were written and run by GLM sessions, that is by sessions of one model family, with their own code. The proof of the corrected reduction step was written by one of these sessions. No session of another model family has read it yet, and no human has reviewed the programs, the reduction or the proof. A separately written brute-force enumeration, by another session of the same model family, had given the same result for $k \le 3$ (19 shapes, 2,479 maximal families in total, largest cover number 3, 6 and 9). The search at $k = 6$ was not repeated for this release.

**Prior work and priority.** We claim nothing here as first. These outside repositories were found on 19 December 2026. We read their READMEs only, we have not verified any of their claims, and we make no judgement about them.

- [Javilop/erdos-719-small-packings](https://github.com/Javilop/erdos-719-small-packings) (README dated 17 December 2026; head `07bee487` when checked). By its README, Theorem 1 states $\tau \le 3\nu$ for every finite family of four-element sets with $\nu \le 8$, with a paper and a standalone C++ verifier. The check above covers $\nu \le 6$, a smaller range, by a different program.
- [Javilop/erdos-719-fourteen-vertices](https://github.com/Javilop/erdos-719-fourteen-vertices) (head `b7072efd`, 18 December 2026). By its README, the rank-three bound through fourteen vertices, and a cover of $3m$ triples for any four-set family of packing number $m \le 20$, with parts formalised in Lean.
- [Javilop/erdos-719-fifteen-vertices](https://github.com/Javilop/erdos-719-fifteen-vertices) (head `36993ded`). By its README, $h - 3m \le \mathrm{ex}_3(15; K_4^3)$ for triple systems on fifteen points.
- [Javilop/erdos-719-sixteen-vertices](https://github.com/Javilop/erdos-719-sixteen-vertices) (posted 18 December 2026; head `ef5de48406c3b3e2cab18631e5d39510154498bd` of 18 December 2026, 03:17 UTC; first commit `f33d5afc34c67b515308e599f58d2d7edab4a24c` of 02:11 UTC, with paper, data and a Python checker). By its README, $h - 3m \le \mathrm{ex}_3(16; K_4^3)$ for triple systems on sixteen vertices, from a weighted packing lemma and six integer certificates. The head commit adds Lean 4 files; by the README, the packing inequality is proved there without external finite hypotheses, and the sixteen-vertex decomposition statement keeps four finite inputs as explicit hypotheses, which earlier papers and programs are to supply.

The covering inequality for packing numbers up to 6 and the rank-three bound through fifteen vertices therefore lie inside ranges that were claimed outside, one or two days before this check. Ours is an independent computer-assisted check by another method.

### From the covering inequality to fifteen vertices

**Statement.** Let $H$ be a triple system on $n$ vertices with $e$ triples, and let $\nu$ be the largest number of its tetrahedra (sets of four vertices carrying all four triples) that pairwise share no triple. Write $E(n) = \mathrm{ex}_3(n; K_4^3)$. Erdős #719 at $(3, n)$ says $e - 3\nu \le E(n)$. The pieces of a decomposition are single triples and tetrahedra, and its tetrahedra pairwise share no triple, so it has at least $e - 3\nu$ pieces; a maximum packing of tetrahedra, with the other triples as single pieces, has exactly that many.

**The chain.** A computer-assisted chain of arguments extends the Lean result at ten vertices to fifteen. It is not a Lean proof.

1. Let $\tau$ be the least number of triples of $H$ that meet every tetrahedron of $H$. Deleting them leaves a system without a tetrahedron, so $e - \tau \le E(n)$.
2. If $1 \le \nu \le 6$, the tetrahedra of $H$ form a family of four-sets with packing number $\nu$, and the check above gives $\tau \le 3\nu$. Hence $e - 3\nu \le e - \tau \le E(n)$. A system without a tetrahedron has $e \le E(n)$.
3. If $\nu \ge 7$, the covering inequality is not used. A counterexample with $\nu = k$ has at least $E(n) + 3k + 1$ triples, and triples can be deleted down to that number without raising $\nu$. For large $k$ an explicit packing of tetrahedra in the complete triple system rules such a system out by counting. For the other $k$, integer certificates rule out a system with that many triples, packing number at most $k$, and more than a stated number of tetrahedra. Order 15 uses order 14 through an inequality on the link of a vertex.
4. The values $E(n)$ for $n = 10$ to 15 are inputs of the chain.

**Evidence.** Steps 1 and 2 and the deletion argument of step 3 are paper proofs. One GLM session read them line by line. The certificates of step 3 (98 in number, for orders 10 to 15) came out of an earlier session of the same development campaign. A GLM session wrote a checker for them and ran it: all 98 pass, each with a positive margin on every local type, and the checker rejects all 98 when either of two kinds of its inequalities is left out. The certificate files and that checker are not in this repository, and nothing in this chain was checked again for this release. No human has reviewed any of it. We therefore describe Erdős #719 at rank three for systems on at most fifteen vertices as a computer-assisted result with the evidence listed here. It is not a theorem of this repository, and the cases $(3, 11)$ to $(3, 15)$ remain outside the Lean theorems.

**The extremal numbers are not ours.** $E(14) = 220$, $E(15) = 275$ and $E(16) = 335$ are Markström's published data. His archive of covering designs lists the optimal $(n, n-3, n-4)$ covering designs of sizes 144, 180 and 225, with 286, 8 and 958 optimal designs ([Markström, covering designs](http://abel.math.umu.se/~klasm/Data/hypergraphs/coveringdesign.html), read on 19 December 2026). On his pages a Turán hypergraph for the $r$-uniform $K_t$ is an $(n, n-r, n-t)$ covering design, so $E(n)$ is $\binom{n}{3}$ minus the size of the design. The page states that the designs were generated by integer programming with isomorphism reduction by nauty and that the generation program is complete unless there has been an undetected computer error. The chain through fifteen vertices uses the values at 14 and 15; the value at 16 lies one order beyond it. For $n = 10$ to 13 the chain uses the published values 75, 102, 136 and 174. We computed none of these numbers and we did not check Markström's enumeration.

## Changes in 2.5

Lean verifies that every triple system on ten vertices can be partitioned into at most $\mathrm{ex}_3(10,K_4^{(3)})$ parts, each a single triple or the four triples of a tetrahedron. Together with the smaller cases, this proves the bound for every triple system on at most ten vertices. The unrestricted rank-three problem for larger orders and the full problem remain open.

| Lean name | File | Result |
|---|---|---|
| `erdos_719_r3_n10` | `TenTheorem.lean` | Decomposition bound for every triple system on ten vertices |
| `erdos_719_quasipoly_cone` | `QuasiPoly.lean` | For $m\ge3$, $2^{512m}\le r$, and $n\le\lfloor r/4\rfloor^{m+1}$, the decomposition bound holds |
| `erdos_719_quasipoly` | `QuasiPoly.lean` | Decomposition bound through $n=\lfloor r/4\rfloor^{q+1}$, where $q=\lfloor(\log_2 r)/512\rfloor$ for $r\ge 2^{1536}$ and $q=0$ below that threshold |
| `quasiPolyExp_linear_log` | `QuasiPoly.lean` | Arithmetic bound $\lfloor\log_2 r\rfloor\le Cq$ above the threshold |
| `erdos_719_pure_quasipoly` | `QuasiPoly.lean` | Covering inequality in the same range, a supporting lemma for the decomposition theorem. It is a statement about the clique family of a given $r$-uniform hypergraph $H$, not about an arbitrary family of $(r+1)$-sets (see [Changes in 2.3](#changes-in-23)): for every maximum packing $P$ of the family `cliquesOf n r H` of all complete $(r+1)$-vertex subhypergraphs of $H$ there is a set $F \subseteq H$ of at most $r\,\lvert P \rvert$ edges that meets every member of that family |

The nontrivial quasi-polynomial range starts at $r=2^{1536}$. Its ceiling has logarithm $c(\ln r)^2+O(\ln r)$ with $c=1/(512\ln 2)$. Throughout the nontrivial range below about $10^{1.58\times 10^{78}}$, the earlier polynomial-range theorem gives a larger ceiling. The exponents briefly alternate between strict improvement and ties near the crossover.

In the sources examined on 17 December 2026, we found no earlier ten-vertex result in the unrestricted case. The [Edison research dossier](https://github.com/edisonymy/erdos-lean-research) reports a certificate-backed nine-vertex result. The statement reviewer consulted its indexed dossier without replaying the computation. [Erdős Problem a Day](https://erdosproblemaday.com/report/719), the [Erdős Problems discussion and proof claims](https://www.erdosproblems.com/forum/thread/719/proof-claims), [DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/719.lean), and [the earlier Lean release](https://github.com/rolottr/erdos-719/tree/f7bc893) cover smaller orders or restricted systems. [Yi Yu's deposit](https://zenodo.org/records/24766617) assumes each triple lies in at most two tetrahedra. A [separate research note](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-sauer-research.md) reports a bound at multiplicity three.

The Lean 4.34 preview labelled 2.4.0 corresponds to the mathematical content of main 2.3.x. The historical tag `v2.3.1` identifies the registry submission commit `7be9c36`, one commit before the README recorded 2.3.1. The 2.5 tags identify the release commits on both toolchains.


## Version 2.3.1

This release adds registry files and verification for twelve existing version 2 theorems. All mathematical theorems are unchanged from 2.3.0.

## Changes in 2.3

For every fixed natural degree $d$, the decomposition bound holds for all sufficiently large ranks $r$ and every $n \le r^d$. Version 2.3 combines these polynomial ranges with the explicit cubic and quartic bounds below.

| Lean name| File | Range of $(r, n)$ in which #719 holds | Evidence | New? |
|---|---|---|---|---|
| `erdos_719_degree_cone` | `SuperPoly.lean` | $m \ge 3$, $r \ge (128\,m^2)^m$ and $n \le \lfloor r / 4 \rfloor^{m+1}$ (starts at $m = 3$, $r \ge 1{,}528{,}823{,}808$, $n \le \lfloor r / 4 \rfloor^4$) | Lean | new |
| `erdos_719_superpoly` | `SuperPoly.lean` | every $r \in \mathbb{N}$ and $n \le \lfloor r / 4 \rfloor^{\mathrm{superPolyExp}(r) + 1}$; nontrivial for $r \ge 1{,}528{,}823{,}808$ (asymptotically $n \le \exp\big((\frac12 + o(1))(\ln r)^2 / \ln\ln r\big)$); trivial ($n \le \lfloor r / 4 \rfloor$) for $r < 1{,}528{,}823{,}808$ | Lean | new for $r \ge 1{,}528{,}823{,}808$ |
| `erdos_719_all_poly_degrees` | `SuperPoly.lean` | for every $d \in \mathbb{N}$, there exists $r_0(d)$ such that for all $r \ge r_0(d)$ and all $n \le r^d$ (corollary of `erdos_719_superpoly` via `superPolyExp_unbounded`, which uses $r_0(d) = (128(2d+3)^2)^{2d+3}$) | Lean | new |
| `superPolyExp_unbounded` | `SuperPoly.lean` | pure arithmetic lemma (not a statement of #719): $\forall d, \exists r_0, \forall r \ge r_0, r^d \le \lfloor r/4 \rfloor^{\mathrm{superPolyExp}(r) + 1}$ | Lean | helper for `erdos_719_all_poly_degrees` |

How the polynomial ranges are proved. Let $G$ be the given $r$-uniform hypergraph on $n$ vertices. The proof does not argue about an arbitrary family of $(r+1)$-sets. It takes the clique family of $G$, written `cliquesOf n r G`: the family of all complete $(r+1)$-vertex subhypergraphs of $G$, that is, of all $(r+1)$-sets whose $r$-subsets all lie in $G$. In this family it takes a packing $P$ of maximum size, a set of members that pairwise share no $r$-subset (`IsFaceDisjoint`); so $|P|$ is the largest number of copies of $K_{r+1}^r$ in $G$ that pairwise share no $r$-edge. The covering step of the proof, inside the private lemma `SuperPoly.master`, then constructs a hitting set: a set $F \subseteq G$ of $r$-edges, of size at most $r\,|P|$, that meets every member of the clique family of $G$ (`HitsCliques`). The decomposition step uses this hitting set (`exists_decomp_of_primal_packing_and_hit`): $P$, with the edges of $G$ outside the members of $P$ as single-edge pieces, is a decomposition with $|G| - r\,|P|$ pieces; since $F$ meets every copy of $K_{r+1}^r$, the edges of $G$ outside $F$ contain no such copy, so $|G| - |F| \le \mathrm{ex}_r(n; K_{r+1}^r)$; and $|F| \le r\,|P|$ gives $|G| - r\,|P| \le |G| - |F| \le \mathrm{ex}_r(n; K_{r+1}^r)$.

The covering inequality behind this proof is a statement about the clique family of a hypergraph $G$. It is not a statement about an arbitrary family $Q$ of $(r+1)$-sets. For an arbitrary family, the $r$-faces of its members can form further $(r+1)$-sets all of whose $r$-faces are present; the clique family of that set of faces is then larger than $Q$, and its packing number can differ from that of $Q$. An earlier version of this README wrote the inequality as $\tau^{(r)}(Q) \le r\,\nu^{(r)}(Q)$ without saying which family $Q$ is. It is `cliquesOf n r G`, the clique family of the given hypergraph $G$.

As far as we know from searches of erdosproblems.com, arXiv and GitHub on 17 December 2026 (not an exhaustive literature search), the range $n \le r^d$ for every fixed $d$ and all large $r$ is new. See the [problem and discussion](https://www.erdosproblems.com/719), [Parker’s packing bounds](https://arxiv.org/abs/2406.06501) and the [multiplicity bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md).

### Scope and thresholds

- **Not a solution to Erdős #719:** fixed-$r$ arbitrary-$n$ (for every $r \ge 3$) and exponential $n \le c^r$ remain completely open.
- **No improvement below $r = 1{,}528{,}823{,}808$:** `erdos_719_superpoly` quantifies over all ranks. For $r < R(3) = 1{,}528{,}823{,}808$ it degenerates to the empty/trivial range $n \le \lfloor r/4 \rfloor$.
- **Not exponential in $r$:** the asymptotic ceiling is quasi-polynomial / sub-exponential $\exp\big((\frac12 + o(1))(\ln r)^2/\ln\ln r\big)$, not $c^r$.
- **Huge explicit thresholds:** `erdos_719_all_poly_degrees` proves `∃ r₀` with very large thresholds ($r_0(3) \approx 10^{36}$, $r_0(4) \approx 10^{46}$ in the witness, though `erdos_719_degree_cone` already covers $n \le r^4$ around $R(4) \approx 1.76 \times 10^{13}$).
- **Stronger covering inequality not exported by version 2.3:** although the internal proof of the polynomial ranges proves the covering inequality for the clique family of $G$, with a hitting set of size at most $r$ times the maximum packing size (see the paragraph above), version 2.3 exported only the #719 decomposition bound as public theorems. Since version 2.5 the inequality is exported as `erdos_719_pure_quasipoly`, for the quasi-polynomial range.
- The first Palomar submission covers five version 1 ranges and awaits editorial review. See [Registry submissions](#registry-submissions) for the version 2 configuration.

### Sharper cubic and quartic ranges

The following twelve theorems in `Erdos719/SharperCubic.lean` extend the ranges proved in Lean. All names are in the `Erdos719` namespace.

| Lean name (`Erdos719.*`) | Range of $(r, n)$ in which #719 holds | Evidence | Relation to earlier bounds |
|---|---|---|---|
| `erdos_719_cubic_01048_ge_20` | $r \ge 20$ and $100000\,n \le 1048\,r^3$ ($n \le 0.01048\,r^3$) | Lean | new for $r \ge 45$ (for $20 \le r \le 44$, implied by v2.0.0 cone) |
| `erdos_719_cubic_01071_ge_58` | $r \ge 58$ and $100000\,n \le 1071\,r^3$ ($n \le 0.01071\,r^3$) | Lean | added in 2.3 |
| `erdos_719_cubic_01235_ge_83` | $r \ge 83$ and $100000\,n \le 1235\,r^3$ ($n \le 0.01235\,r^3$) | Lean | added in 2.3 |
| `erdos_719_cubic_01482_ge_137` | $r \ge 137$ and $100000\,n \le 1482\,r^3$ ($n \le 0.01482\,r^3$) | Lean | added in 2.3 |
| `erdos_719_cubic_01500_ge_150` | $r \ge 150$ and $100000\,n \le 1500\,r^3$ ($n \le 0.015\,r^3$) | Lean | new for $150 \le r \le 199$ (v2.0.0 `erdos_719_cubic_0154_ge_200` remains stronger on $200 \le r \le 299$) |
| `erdos_719_cubic_025_ge_300` | $r \ge 300$ and $1000\,n \le 25\,r^3$ ($n \le 0.025\,r^3$) | Lean | added in 2.3 |
| `erdos_719_cubic_053_ge_500` | $r \ge 500$ and $1000\,n \le 53\,r^3$ ($n \le 0.053\,r^3$) | Lean | added in 2.3 |
| `erdos_719_cubic_100_ge_1000` | $r \ge 1000$ and $10\,n \le r^3$ ($n \le 0.10\,r^3$) | Lean | added in 2.3 |
| `erdos_719_quartic_001_ge_2500` | $r \ge 2500$ and $1000\,n \le r^4$ ($n \le 0.001\,r^4$) | Lean | added in 2.3 |
| `erdos_719_quartic_015_ge_10000` | $r \ge 10^4$ and $1000\,n \le 15\,r^4$ ($n \le 0.015\,r^4$) | Lean | added in 2.3 |
| `erdos_719_quartic_050_ge_50000` | $r \ge 5 \times 10^4$ and $20\,n \le r^4$ ($n \le 0.05\,r^4$) | Lean | added in 2.3 |
| `erdos_719_quartic_125_ge_1000000` | $r \ge 10^6$ and $8\,n \le r^4$ ($n \le 0.125\,r^4$) | Lean | added in 2.3 |

### Corollaries and subsumed ranges

| Lean name (`Erdos719.*`) | Range of $(r, n)$ in which #719 holds | Evidence | Relation to earlier bounds |
|---|---|---|---|
| `erdos_719_four_r_ge_ten` | $r \ge 10$ and $n \le 4r$ | Lean | corollary of v2.0.0 `erdos_719_universal_d0_three_cone` |
| `erdos_719_cubic_0093_ge_20` | $r \ge 20$ and $10000\,n \le 93\,r^3$ | Lean | corollary of `erdos_719_cubic_01048_ge_20` |
| `erdos_719_quadratic_050_ge_50` | $r \ge 50$ and $2n \le (r+1)^2$ | Lean | corollary of `erdos_719_cubic_01048_ge_20` |
| `erdos_719_quadratic_060_ge_58` | $r \ge 58$ and $5n \le 3(r+1)^2$ | Lean | corollary of `erdos_719_cubic_01071_ge_58` |
| `erdos_719_quadratic_100_ge_83` | $r \ge 83$ and $n \le (r+1)^2$ | Lean | corollary of `erdos_719_cubic_01235_ge_83` |
| `erdos_719_quadratic_200_ge_137` | $r \ge 137$ and $n \le 2(r+1)^2$ | Lean | corollary of `erdos_719_cubic_01482_ge_137` |
| `erdos_719_cubic_150_ge_3000` | $r \ge 3000$ and $20\,n \le 3\,r^3$ | Lean | subsumed by `erdos_719_quartic_001_ge_2500` (proved directly via cubic keep-or-buy) |
| `erdos_719_cubic_200_ge_10000` | $r \ge 10^4$ and $5\,n \le r^3$ | Lean | subsumed by `erdos_719_quartic_001_ge_2500` and `erdos_719_quartic_015_ge_10000` (proved directly via cubic keep-or-buy) |

The v2.0.0 cone remains stronger on $4 \le r \le 44$, and `erdos_719_cubic_0154_ge_200` remains stronger on $200 \le r \le 299$. The bound $n \le 4r$ for $r \ge 10$ follows from the v2.0.0 cone. The cases $(8,28)$ through $(8,32)$ and $(9,33)$ through $(9,36)$ remain outside the ranges proved here.

## The problem

Let $r \ge 2$ and let $H$ be an $r$-uniform hypergraph on $n$ labelled vertices. Write $\mathrm{ex}_r(n; K_{r+1}^r)$ for the largest number of $r$-edges on $n$ vertices with no copy of $K_{r+1}^r$, the complete $r$-graph on $r + 1$ vertices. Erdős and Sauer asked whether the edges of every such $H$ can be partitioned into at most $\mathrm{ex}_r(n; K_{r+1}^r)$ pieces, each piece a single edge or all $r + 1$ edges of a copy of $K_{r+1}^r$ ([erdosproblems.com/719](https://www.erdosproblems.com/719)).

In the theorem table below, "#719 holds for $(r, n)$" means: for every $r$-uniform $H$ on `Fin n` there is a decomposition `D` with `H.IsCompleteHypergraphDecomposition r D` and `D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)`. This is the conclusion of `Erdos719.erdos_719` in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean).

The definitions in `Erdos719/Definitions.lean` (`Finset.IsUniform`, `Finset.ContainsCompleteHypergraph`, `Finset.IsCompleteHypergraphDecomposition`, `Hypergraph.extremalNumber`, `Hypergraph.cliqueExtremalNumber`) are textually identical to the upstream definitions in `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`, and `Erdos719.erdos_719_stmt` is textually identical to the statement of `Erdos719.erdos_719`. This was checked by a line-by-line comparison with formal-conjectures commit `7f9b65c76dcfa68df420cf2418345bcdad40c19d` (17 December 2026), not by a Lean proof: this repository does not import formal-conjectures. The definitions are restated here so that the project depends on Mathlib only.

Throughout, $t(H)$ is the largest number of copies of $K_{r+1}^r$ in $H$ that pairwise share no $r$-edge. In Lean this is `PackingBound k (uncovered r k H) t`, which says $t(H) \le t$ for $n = r + k$.

## Theorems

Erdős #719 is proved in Lean in the following ranges and cases, and in no others. Outside Lean, version 2.6 records a computer-assisted check at rank three that reaches through fifteen vertices; it is not a theorem of this repository (see [Changes in 2.6](#changes-in-26)). The first four tables are version 1. All names in them are in namespace `Erdos719` and all are exported from `Erdos719/MainTheorem.lean`, except the one marked as being in `Erdos719/CodimFourCone.lean`. The table [Added in version 2](#added-in-version-2) lists the theorems of version 2. Every theorem below depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (checked by `Audit.lean`).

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

### Added in version 2

Every row is a Lean kernel proof (evidence class 1, see [Evidence classes](#evidence-classes)) with the axioms `propext`, `Classical.choice` and `Quot.sound` only, listed in `Audit.lean` and required by `verify.sh`. No row has a hypothesis on $H$. The numerical certificates of the cubic theorems are checked inside Lean by `decide` and `rfl`. Names without a prefix are in namespace `Erdos719`.

| Lean name | File | Range of $(r, n)$ in which #719 holds | Evidence | New? |
|---|---|---|---|---|
| `erdos_719_cubic_0081_ge_70` | `CubicCone.lean` | $r \ge 70$ and $10000\,n \le 81\,r^3$ (that is $n \le 0.0081\,r^3$; at $r = 70$ this is $n \le 2778$) | Lean | new |
| `erdos_719_cubic_0092_ge_80` | `CubicCone.lean` | $r \ge 80$ and $10000\,n \le 92\,r^3$ | Lean | new |
| `erdos_719_cubic_0107_ge_100` | `CubicCone.lean` | $r \ge 100$ and $10000\,n \le 107\,r^3$ | Lean | new |
| `erdos_719_cubic_0154_ge_200` | `CubicCone.lean` | $r \ge 200$ and $10000\,n \le 154\,r^3$ | Lean | new |
| `erdos_719_cubic_0212_ge_1000` | `CubicCone.lean` | $r \ge 1000$ and $10000\,n \le 212\,r^3$ | Lean | new |
| `erdos_719_cubic_0226_ge_10000` | `CubicCone.lean` | $r \ge 10^4$ and $10000\,n \le 226\,r^3$ | Lean | new |
| `erdos_719_cubic_0235_ge_1000000` | `CubicCone.lean` | $r \ge 10^6$ and $10000\,n \le 235\,r^3$ | Lean | new |
| `erdos_719_quadratic_055_ge_70` | `CubicCone.lean` | $r \ge 70$ and $100\,n \le 55\,(r + 1)^2$ | Lean | corollary of `erdos_719_cubic_0081_ge_70`, weaker than it |
| `erdos_719_r2_log_r_ge_70` | `CubicCone.lean` | $r \ge 70$ and $n \le 0.0081\,r^2 \ln r$ | Lean | corollary of `erdos_719_cubic_0081_ge_70`, weaker than it (since $\ln r \le r - 1$) |
| `erdos_719_universal_d0_three_cone` | `MainTheorem.lean` (proof in `ThreeRGe8.lean`) | $r \ge 4$ and $2n + 3r \le r^2 + 10$ (so $n \le 7, 10, 14, 19, 25$ at $r = 4, \dots, 8$) | Lean | new |
| `erdos_719_three_r_ge_eight` | `MainTheorem.lean` | $r \ge 8$ and $n \le 3r$ (a corollary of the previous row) | Lean | new as an explicit bound for every $r \ge 8$ (see [What is new](#what-is-new-and-what-is-a-first-formalisation)) |
| `erdos_719_r6_n14` | `MainTheorem.lean` | $(6, 14)$ (an instance of the cone) | Lean | new |
| `erdos_719_r7_le_19` | `MainTheorem.lean` | $r = 7$ and $n \le 19$ (an instance of the cone) | Lean | new for $16 \le n \le 19$ |
| `SmallThreeR.erdos_719_r6_le_18` | `SmallThreeR.lean` | $r = 6$ and $n \le 18$ | Lean | new for $n = 16, 17, 18$ |
| `SmallThreeR.erdos_719_r7_le_21` | `SmallThreeR.lean` | $r = 7$ and $n \le 21$ | Lean | new for $n = 20, 21$ |
| `SmallThreeR.erdos_719_r8_le_27` | `SmallThreeR.lean` | $r = 8$ and $n \le 27$ | Lean | new for $n = 26, 27$ |
| `SmallThreeR.erdos_719_three_r_ge_six` | `SmallThreeR.lean` | $r \ge 6$ and $n \le 3r$ (uses the $r \ge 8$ theorem of `ThreeRGe8.lean`) | Lean | new as an explicit bound for every $r \ge 6$ |
| `erdos_719_two` | `MainTheorem.lean` (proof in `GraphCaseR2.lean`) | $r = 2$, every $n$ | Lean | not new: the classical graph case, first formalised in Lean by Ying Chen (see [Prior work](#prior-work)). Ours is an independent formalisation |
| `erdos_719_r2_n5`, `erdos_719_r2_n6` | `MainTheorem.lean` | $(2, 5)$, $(2, 6)$ | Lean | instances of `erdos_719_two` |
| `erdos_719_r4_n12` | `R4N12.lean` | $(4, 12)$ | Lean | new |
| `erdos_719_r5_le_15` | `R5N15.lean` | $r = 5$ and $n \le 15$ | Lean | new for $n = 13, 14, 15$ |
| `erdos_719_r5_n13`, `erdos_719_r5_n14`, `erdos_719_r5_n15` | `R5N15.lean` | $(5, 13)$, $(5, 14)$, $(5, 15)$ | Lean | new (instances of `erdos_719_r5_le_15`) |
| `Coverage.coverage_three_r` | `Coverage.lean` | every $r \ge 2$ and $n \le 3r$ except $(4, 12)$, $(5, 13)$, $(5, 14)$, $(5, 15)$ | Lean | a case split over the theorems above (except $(4, 12)$ and $r = 5, n \ge 13$) and version 1 |
| `Coverage.coverage_three_r_except_r5` | `Coverage.lean` | every $r \ge 2$ and $n \le 3r$ except $(5, 13)$, $(5, 14)$, $(5, 15)$ | Lean | the previous row plus `erdos_719_r4_n12` |
| `Coverage.coverage_three_r_all` | `Coverage.lean` | every $r \ge 2$ and $n \le 3r$, with no exception | Lean | the previous row plus `erdos_719_r5_le_15` |

Four further theorems are not statements of #719. `SmallThreeR.erdos_719_pure_r6_n18`, `erdos_719_pure_r7_n21` and `erdos_719_pure_r8_n27` (in `SmallThreeR.lean`) prove the covering inequality $\tau(Q) \le r\,\nu(Q)$ at $(r, N) = (6, 18)$, $(7, 21)$ and $(8, 27)$: for every family $Q$ of $(r + 1)$-subsets of an $N$-point set there are a set $P \subseteq Q$ of members that pairwise share no $r$-subset and a set of at most $r\,|P|$ $r$-subsets that meets every member of $Q$. Likewise, `Erdos719.erdos_719_pure_r5_n15` (in `R5N15.lean`, supported by `R5N15.priceBound_all` and `R5Reduction.coverOfPrices`) proves the covering inequality at $(r, N) = (5, 15)$: if every packing (members pairwise sharing fewer than $5$ points) of a $6$-uniform family $G$ of $6$-subsets of `Fin 15` has at most $t$ members, then there is a family of at most $5t$ five-subsets of `Fin 15` such that every member of $G$ contains one of them. This inequality is stronger than #719 at that point. Separate Lean lemmas (`SmallThreeR.exists_decomp_of_pure_cover_le` and `R5Reduction.rankFiveReduction`) derive #719 for every $n \le N$ from these covering bounds, which is how the rows for $r = 5, 6, 7, 8$ above are proved. These covering statements are new as far as we know (evidence class 1).

Coverage of $n \le 3r$. With version 1 and version 2.2, the theorems of this repository prove #719 in Lean for every $r \ge 2$ and every $n \le 3r$, with no exception. `Coverage.coverage_three_r_all` states this complete coverage as one Lean theorem.

Only `erdos_719_codim_le_two` and `erdos_719_two` have counterparts among the upstream formal-conjectures statements (`Erdos719.erdos_719.variants.codim_le_two` and `Erdos719.erdos_719.variants.two`, the same statements with the quantifiers written as binders). The other rows have no upstream counterpart at the commit above.

## Registry submissions

### Version 1

The first Palomar submission covers five unconditional ranges. It passed mechanical verification and awaits editorial review. It has not yet been registered. [Palomar registry](https://palomar-registry.org)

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

### Version 2

`ChallengeV2.lean` states twelve theorems, each with a deliberate `sorry`. These cover $n \le 3r$ for every $r \ge 2$, the quadratic cone, the two polynomial-degree results, and four cubic and four quartic bounds. `SolutionV2.lean` imports the original proofs under their public names. `comparator-v2.json` selects the twelve theorems, `registry/v2/formalization.yaml` describes their scope and provenance, and `.github/workflows/palomar-preflight-v2.yml` runs the full preflight for that configuration.

Palomar received the version 2 submission on 17 December 2026 at commit `7be9c36`. Mechanical verification passed that day. The submission awaits editorial review and has not yet been registered. [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50078020276)

## Changes in 2.2

Version 2.2.0 closes the last three pairs with $n \le 3r$ — $(5, 13)$, $(5, 14)$ and $(5, 15)$ — giving a single Lean theorem for every $r \ge 2$ and $n \le 3r$ with no exception. It removes, renames or weakens no theorem of version 1 or version 2.0.0. The registry files `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` are unchanged.

- New files: `Erdos719/R5Reduction.lean` (the explicit $399$-set packing on `Fin 15`, the finite account check, and the conditional reduction `rankFiveReduction`) and `Erdos719/R5N15.lean` (`R5N15.priceBound_all`, the covering inequality `erdos_719_pure_r5_n15`, and the #719 theorems `erdos_719_r5_le_15`, `erdos_719_r5_n13`, `erdos_719_r5_n14`, `erdos_719_r5_n15`). Finite checks use `decide +kernel` (kernel evaluation, no extra axiom).
- The two new rank-five project modules contain no `set_option` directives.
- `Erdos719/Coverage.lean` keeps `coverage_three_r` and `coverage_three_r_except_r5` unchanged and adds `Coverage.coverage_three_r_all` for every $r \ge 2$ and $n \le 3r$ with no exception.
- `Audit.lean` and the `required` list of `verify.sh` add all seven new audited declarations (`R5N15.priceBound_all`, `erdos_719_pure_r5_n15`, `erdos_719_r5_le_15`, `erdos_719_r5_n13`, `erdos_719_r5_n14`, `erdos_719_r5_n15`, `Coverage.coverage_three_r_all`).
- Porting to Lean and Mathlib `v4.37.0` required only the `module`, `public import` and `@[expose] public section` headers and one deprecated-lemma rename in `R5N15.lean` (`Finset.union_idempotent` to `Finset.union_self`). The `#check` types of the new headline theorems match the `v4.34.1` source and preview `v2.2.0-lean4.34` line for line, and no earlier public statement changed.
- The Lean `v4.34.1` preview of this release is tagged `v2.2.0-lean4.34` on branch `v2-lean-4.34`.

## Changes in version 2

Version 2.0.0 adds new Lean theorems (table [Added in version 2](#added-in-version-2)). It removes, renames or weakens no theorem of version 1. The registry files `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` are unchanged.

- New files: `Erdos719/ThreeRGe8.lean` (the cone $2n + 3r \le r^2 + 10$, and the helper lemmas shared by the next two files), `Erdos719/GraphCaseR2.lean` (the graph case), `Erdos719/CubicCone.lean` (the cubic ranges), `Erdos719/SmallThreeR.lean` ($r = 6, 7, 8$ and the covering inequality), `Erdos719/R4N12.lean` (the case $(4, 12)$, with its own copies of the lemmas it needs, importing only the definitions), `Erdos719/Coverage.lean` (coverage of $n \le 3r$).
- `Erdos719/Definitions.lean` gains two statement definitions (`erdos_719_universal_d0_three_cone_stmt`, `erdos_719_three_r_ge_eight_stmt`). Nothing existing in it changed. `Erdos719/MainTheorem.lean` gains the version 2 wrappers.
- `Audit.lean` and the `required` list of `verify.sh` include every new headline theorem.
- The new files were developed on Lean and Mathlib `v4.34.1` and checked there in separate sessions, as detailed in the review history. For this release they were ported to `v4.37.0`. The port changed proofs only: deprecated lemma names (`Finset.nonempty_iff_ne_empty`, `Finset.singleton_ne_empty`, `Real.exp_nat_mul`, whose replacement takes its arguments in the other order), and one copy of the helper lemmas (`cliquesOf`, `IsFaceDisjoint`, `HitsCliques`, the primal bridge, Graham–Sloane, Caro–Wei, cycle peeling, `universal_d0_three_exclusion` and others) in place of three. The `SmallThreeR` copies of $n \le 3r$ for $r \ge 8$ and of the cone from $r \ge 6$ were removed in favour of `erdos_719_three_r_ge_eight` and `erdos_719_universal_d0_three_cone`, which state the same or more.
- How the statements were compared: the types printed by `#check` for every new headline theorem agree line for line between the validated `v4.34.1` sources and this release (`erdos_719_r4_n12` needed no proof change). The one difference is in the body of `SmallThreeR.PureCover`, which now names the shared `ThreeRGe8.IsFaceDisjoint` and `ThreeRGe8.HitsCliques` (their definitions are identical to the removed copies). The validation's kernel checks, which assign each theorem to an independently written statement of #719 or of the covering inequality, also pass. The types of all version 1 theorems and `_stmt` propositions are identical to version 1.1.0.
- Previews of version 2 on Lean `v4.34.1` are tagged `v2.0.0-lean4.34` and `v2.1.0-lean4.34` (branch `v2-lean-4.34`, based on version 1.0.0). This release contains everything in them.

## Changes in version 1.1.0

Version 1.1.0 ports the Lean project from Lean and Mathlib `v4.34.1` to `v4.37.0` and adds the registry files. No theorem statement changed.

- Every Lean file now starts with `module`, imports with `public import` and puts its declarations in an `@[expose] public section`, as Lean's module system requires.
- One proof line changed: `Erdos719/Lemmas.lean` uses `Finset.ne_empty_iff_nonempty` in place of the deprecated `Finset.nonempty_iff_ne_empty`. No other proof needed a repair.
- New files: `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` and `.github/workflows/palomar-preflight.yml` (the registry's mechanical preflight, run by hand).
- `verify.sh` now also checks the `module` headers and line limits, builds the Challenge, and compares the Challenge and Solution declarations at the level of kernel terms.

How the statements were compared: the types of all 295 public declarations of the `Erdos719.*` modules (and the bodies of the definitions and `*_stmt` propositions) were printed from a build of `v1.0.0` with Lean `v4.34.1` and from a build of `v1.1.0` with Lean `v4.37.0`. The two lists agree line for line. The only additions are two lemmas that Lean `v4.37.0` generates automatically for a `match` (`Erdos719.Ext.countBitsAux.match_1.congr_eq_1` and `congr_eq_2`). The definitions in `Erdos719/Definitions.lean` and `Challenge.lean` were compared again with formal-conjectures commit `7f9b65c76dcfa68df420cf2418345bcdad40c19d` and are textually identical to it.

The companion notes and the archived reviews were written for version 1.0.0 and still name Lean `4.34.1`. Their mathematics and the Lean statements they cite are unchanged.

## Evidence classes

The results come with four kinds of evidence. They are kept apart here and in the notes.

1. Lean kernel proofs. Every row of the tables above, for version 1 and version 2. These are the only results of this repository that a reader can accept by running Lean.
2. Python checks. The scripts in `scripts/` use only the Python standard library. Some recompute finite facts from scratch (exhaustive enumeration of packing types, exact rational arithmetic on stored certificates). Others replay stored data from `data/`, which checks the arithmetic of that data and not how the data was found.
3. External or unreplayed inputs. Covering-number lower bounds from the literature and solver logs (SAT and C++ searches) recorded in `data/`. The notes say where these are used. None of them is needed for a Lean result.
4. Own-code exhaustive search (version 2.6, `checkers/rank3_cover/`). The rank-three covering inequality for packing numbers up to 6 was checked by C++ programs written for this purpose. They enumerate every shape and settle each family by an explicit system of triples or by an exact computation of the cover number. This is a computer-assisted check, not a Lean result. `verify.sh` does not run these programs; `controls.sh` in that folder runs small orders only. The argument from them to fifteen vertices also uses paper proofs and certificates that are not in this repository.

At rank three the unconditional Lean range extends through ten vertices. At orders eleven and twelve the conditional table gives the Lean ranges. The Python checker handles the remaining packing sizes, four through nine and four through twelve respectively. The covering inequality for packing numbers up to 6 and the range through fifteen vertices rest on evidence class 4 (see [Changes in 2.6](#changes-in-26)).

## What is new and what is a first formalisation

This classification compares our results with the prior work listed below (Chen, Yu, Zeraoulia, issue #72, and the classical graph case). It is not based on a full literature search. Chen previously formalized the codimension-two and graph cases. The ten-vertex comparison is described under Changes in 2.5.

- New results, not claimed by anyone before as far as we know: the quadratic range $8(n - 1) \le (r + 1)(r - 2)$, which for large $r$ goes beyond every order $r + c\,r\log r$ claimed in issue #72, and the cases $(4, 8)$, $(5, 9)$, $(4, 10)$, $(4, 11)$ and $(6, 15)$. The cases $(3, 11)$ and $(3, 12)$ are also new, but they are computer-assisted and only partly checked in Lean (see evidence classes).
- First Lean formalisations of results claimed informally by others: $n = r + 3$ for $r \ge 3$ (issue #72, case $D \le 3$; Yu for $r \ge 4$; Zeraoulia for $(3, 6)$), $n = r + 4$ for $r = 3$ and for $r \ge 6$ (Zeraoulia; Yu and issue #72), and most of the range $n \le 2r - 1$ (Yu up to $r + 1 + \lfloor r/2 \rfloor$, issue #72 up to $2r - 2$ or $2r - 3$). Within $n \le 2r - 1$ only the top orders are not covered by those informal claims.
- The linear ranges $n \le 2r$, $n \le 2r + 1$, $40n \le 127r - 393$, $n \le 3r$ for $r \ge 25$, and $1120n + 19263 \le 4047r$: new as explicit bounds that hold for every $r$ in their range, but for all sufficiently large $r$ they lie inside the informal claim $n \le r + c\,r\log r$ of issue #72, whose threshold is not given explicitly.
- Already known: $n \le r + 2$ (Chen, in Lean), the graph case $r = 2$ (classical, and Chen in Lean), and the lower bounds on $\mathrm{ex}_3$ (Turán's construction; only the formalisation is ours).
- `erdos_719_of_packing_le_three` (every $H$ with $t(H) \le 3$): first Lean formalisation of a consequence of Parker's theorem (see prior work). For $(r + 1)$-uniform families with packing number at most 3, Parker proves $\tau \le \lceil (r + 2)/2 \rceil \nu$, which is at most $r\,\nu$ for $r \ge 2$, and deleting such a cover of the copies of $K_{r+1}^r$ in $H$ gives the decomposition.

Version 2 (searches of GitHub, Zenodo and arXiv on 17 December 2026 in addition to the sources below, not a full literature search):

- The cubic ranges are new. They go far beyond every earlier claim we know of for finite orders, the largest of which is $n \le r + c\,r\log r$ for fixed $c < 1/2$ and unspecified large $r$ (issue #72, a paper claim). Since $0.0081\,r^3 \ge r + \tfrac12 r \ln r$ for every $r \ge 70$, they also give a Lean proof of the $n$-form of that claim, with $c = 1/2$, for every $r \ge 70$. They are of a different kind from the asymptotic statements for fixed $r$ and large $n$ in the 1337isnot1337 research note (see prior work), which hold up to an error $o(n^r)$.
- The range $2n + 3r \le r^2 + 10$ (about $n \le r^2/2$, against about $r^2/8$ for the version 1 quadratic range) is new.
- $n \le 3r$ for every $r \ge 2$, with no exception (`Coverage.coverage_three_r_all`): new as an explicit bound for every $r \ge 2$. It lies inside the informal claim of issue #72 only for large $r$ ($3r \le r + c\,r\log r$ needs $\log r > 2/c > 4$), and that claim gives no explicit threshold.
- The cases $(4, 12)$, $(5, 13)$, $(5, 14)$, $(5, 15)$, $(6, 14)$, $(6, 16..18)$, $(7, 16..21)$ and $(8, 26..27)$ are new.
- The covering inequality at $(5, 15)$, $(6, 18)$, $(7, 21)$, $(8, 27)$ is new as far as we know.
- Not new: the graph case `erdos_719_two` (classical, first formalised by Chen; ours is independent), and the two corollaries of the $r \ge 70$ cubic theorem, which add nothing beyond it.

Version 2.6 claims nothing as new. The covering inequality for packing numbers up to 6 and the rank-three range through fifteen vertices lie inside ranges claimed in outside repositories (list under [Changes in 2.6](#changes-in-26)). Ours is an independent computer-assisted check.

## What is not claimed

- Erdős Problem #719 is open. No result here covers all $(r, n)$.
- The range $n \le 3r$ is proved in Lean for every $r \ge 2$ with no exception (`Coverage.coverage_three_r_all`). Beyond $n \le 3r$, small cases such as $(3, 11)$ to $(3, 15)$, $(4, 13)$ and $(5, 16)$ remain outside the unconditional Lean theorems.
- The cubic ranges start at $r = 20$ and the quartic ranges at $r = 2500$. The first Palomar submission (`Challenge.lean`) covers the five version 1 ranges listed in its table, including $n \le 3r$ for $r \ge 25$.
- The graph case $r = 2$ for all $n$ (upstream `erdos_719.variants.two`) is proved here (`erdos_719_two`), but it is classical and Chen formalised it first (see prior work).
- The paper arguments behind the version 2 Lean files are not part of this repository, and the notes in `paper/` do not cover them. For version 2 the Lean kernel is the only check offered.
- The cases $(3, 11)$ and $(3, 12)$ are not Lean-checked in full (see evidence classes).
- A Lean proof of the covering inequality $\tau \le 3\nu$ for packing numbers up to 6, or of #719 at $(3, n)$ for $n = 11$ to $15$. Both are computer-assisted (see [Changes in 2.6](#changes-in-26)). The covering inequality was checked by own code written by sessions of one model family (GLM). The proof of its corrected reduction step has not been read by a session of another model family, and no human has reviewed it. The argument from it to fifteen vertices uses paper proofs and 98 certificates that are not in this repository and that were not checked again for this release.
- Any priority for the covering inequality or for the rank-three range through fifteen vertices. Outside repositories claim a larger range of the inequality (packing numbers up to 8) and the rank-three bound through sixteen vertices. We have not verified those claims (list in [Changes in 2.6](#changes-in-26)).
- The values of $\mathrm{ex}_3(n; K_4^3)$ for $n = 14$, 15 and 16. They are Markström's published data, which we did not check.
- A separate agent statement check of the ported version 2.3 files, or a human review of the statements. Gemini 4 Neon checked the statements and axioms of all 26 public declarations of the two files on 17 December 2026, on the Lean `v4.34.1` sources, before the port to `v4.37.0`; the ported files were not checked again by a separate agent session. The two reports are not part of this repository (see [Provenance and AI assistance](#provenance-and-ai-assistance)).
- The notes contain statements beyond the Lean tables (for example the range $n \le r \ln r$ for $r \ge 28$ in the quadratic-cone note, which is a real-variable deduction from the quadratic range). Those are paper proofs only.

## Prior work

These are the earlier results the notes cite. They are listed separately from the results of this repository.

- The graph case $r = 2$: P. Erdős, A. W. Goodman and L. Pósa (1966), and B. Bollobás (1976).
- Ying Chen formalized the case $r = 2$ and the range $n \le r + 2$ for all $r \ge 2$ in Lean 4: [yingchen066/lhd-extremal-graphs-lean](https://github.com/yingchen066/lhd-extremal-graphs-lean), registered as [PALOMAR-2026-12-04-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016). Our `erdos_719_codim_le_two` is an independent proof of the same statement.
- Yi Yu, *Erdős Problem 719 Holds When Each Edge Lies in ≤ 1 + ⌊r/2⌋ Copies of $K_{r+1}^r$*, Zenodo, 3 December 2026, [doi:10.5281/zenodo.24766617](https://doi.org/10.5281/zenodo.24766617). A paper proof under a bound on edge multiplicity, which gives $n \le r + 1 + \lfloor r/2 \rfloor$. No Lean formalization.
- Rafik Zeraoulia, *The Erdős–Sauer Clique Decomposition Problem for 3-Graphs: Verification through Nine Vertices and Local Packing Reductions*, Zenodo, 7 September 2026, [doi:10.5281/zenodo.22568303](https://doi.org/10.5281/zenodo.22568303). A paper proof for $r = 3$, $n \le 9$. No Lean formalization. We make no priority claim for $(3, 8)$ or $(3, 9)$.
- The repository [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures), [issue #72](https://github.com/1337isnot1337/solved-conjectures/issues/72) (opened 20 November 2026) and [`MULTIPLICITY.md`](https://github.com/1337isnot1337/solved-conjectures/blob/f52a94a8521f3c746e514e5f06e9d9279bb65230/docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) (a "partial theorem" dated 12 December 2026). For $r \ge 3$ it claims on paper, without Lean, the bound for every hypergraph in which each edge lies in at most $D$ copies of $K_{r+1}^r$, in three cases: $D \le 3$; $D \le r - r/\lfloor r/2 \rfloor$; and, for any fixed $0 < c < 1/2$ and all sufficiently large $r$, $D \le c\,r \log r$. Since $D \le n - r$, the second case gives $n \le 2r - 2$ for even $r$ and $n \le 2r - 3$ for odd $r \ge 5$, and the third gives $n \le r + c\,r\log r$ for all sufficiently large $r$, with no multiplicity assumption. We did not check these proofs.

- Alex Parker, *New bounds on a generalization of Tuza's conjecture*, [arXiv:2406.06501](https://arxiv.org/abs/2406.06501), Electronic Journal of Combinatorics 32(2) (2025), P2.20, [doi:10.37236/13355](https://doi.org/10.37236/13355). For a $k$-uniform hypergraph it proves the Aharoni–Zerbib bound $\tau^{(k-1)} \le \lceil (k + 1)/2 \rceil\,\nu^{(k-1)}$ when $\nu^{(k-1)} \le 3$. With $k = r + 1$ this is the covering inequality behind #719 for packing number at most 3.
- The research note [`docs/erdos-sauer-research.md`](https://github.com/1337isnot1337/solved-conjectures/blob/871d52de2db6abdd1beb4fda820bd430a79b359d/docs/erdos-sauer-research.md) in 1337isnot1337/solved-conjectures (commit `871d52de`, 6 December 2026). For fixed $r$ it derives that the largest number of pieces is $\mathrm{ex}_r(n; K_{r+1}^r) + o(n^r)$, from Theorem 1.10 of Basit, McGinnis, Simmons, Sinnwell and Zerbib and Theorem 1.1 of Rödl, Schacht, Siggers and Tokushige. It proves a fractional covering bound $\tau \le \gamma_r\,\nu^*$ with $\gamma_3 = 20/7$ and $\gamma_r = r - 1$ for $r \ge 4$, which gives $D(G) \le \mathrm{ex}_r(n; K_{r+1}^r) - (r - \gamma_r)\nu(G) + o(n^r)$. It proves the exact bound for $r \ge 3$ when every $r$-edge lies in at most two copies of $K_{r+1}^r$ (which holds when $n \le r + 2$). It does not treat explicit ranges such as $n \le 3r$, quadratic or cubic ranges. We did not check its proofs.

- Klas Markström, [archive of covering designs and Turán hypergraphs](http://abel.math.umu.se/~klasm/Data/hypergraphs/coveringdesign.html). The values of the tetrahedron Turán number at $n = 14$, 15 and 16 that version 2.6 mentions are his published data (see [Changes in 2.6](#changes-in-26)).
- Rank three beyond ten vertices: outside repositories of December 2026 claim the covering inequality for packing numbers up to 8 and the bound through fourteen, fifteen and sixteen vertices. They are listed under [Changes in 2.6](#changes-in-26). We read their READMEs only.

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
| `ChallengeV2.lean` | Twelve version 2 statements, each with a deliberate proof hole |
| `SolutionV2.lean` | Imports the twelve original proofs |
| `comparator-v2.json` | Version 2 theorem selection and permitted axioms |
| `registry/v2/formalization.yaml` | Version 2 submission metadata |
| `.github/workflows/palomar-preflight-v2.yml` | Full mechanical preflight for the version 2 configuration |
| `Erdos719.lean` | Root module |
| `Erdos719/Definitions.lean` | Definitions and statements (copied from formal-conjectures, see above) |
| `Erdos719/Lemmas.lean` | Complement duality, cover bounds, cone and small cases |
| `Erdos719/ExtendedCone.lean` | Ranges $n \le 2r$, $n \le 2r + 1$, $40n \le 127r - 393$, small-packing lemma, even $r$, $(6, 15)$ |
| `Erdos719/QuadraticCone.lean` | Quadratic range and its linear corollaries |
| `Erdos719/QuadFinite.lean` | Constant-weight codes and finite cases |
| `Erdos719/TenTheorem.lean` | Unconditional triple-system decomposition at order ten, completing all orders through ten |
| `Erdos719/QuasiPoly.lean` | Quasi-polynomial decomposition range and its supporting clique-covering inequality |
| `Erdos719/ExcessR3.lean` | Triple excess, $(3, 9)$, lower bounds on $\mathrm{ex}_3$, conditional $(3, 10..12)$ |
| `Erdos719/MainTheorem.lean` | Public theorems |
| `Erdos719/CodimFourCone.lean` | Self-contained proof of $n = r + 4$ for $r \ge 2$ and of the cone, importing only the definitions |
| `Erdos719/ThreeRGe8.lean` | Version 2: the cone $2n + 3r \le r^2 + 10$, $n \le 3r$ for $r \ge 8$, and the helper lemmas shared with the next two files |
| `Erdos719/CubicCone.lean` | Version 2: the cubic ranges |
| `Erdos719/SmallThreeR.lean` | Version 2: $r = 6, 7, 8$ up to $n = 18, 21, 27$, the covering inequality at those points, $n \le 3r$ for $r \ge 6$ |
| `Erdos719/GraphCaseR2.lean` | Version 2: the graph case $r = 2$ |
| `Erdos719/R4N12.lean` | Version 2: the case $(4, 12)$ |
| `Erdos719/R5Reduction.lean` | Version 2.2: rank-five $399$-set packing on `Fin 15` and conditional reduction `rankFiveReduction` |
| `Erdos719/R5N15.lean` | Version 2.2: local price estimate `R5N15.priceBound_all`, covering inequality at $(5, 15)$, and $r = 5$, $n \le 15$ |
| `Erdos719/Coverage.lean` | Version 2 / 2.2: coverage of $n \le 3r$ for every $r \ge 2$ (`coverage_three_r_all`) |
| `Audit.lean` | `#print axioms` for every public theorem |
| `scripts/` | Python checkers (standard library only) |
| `checkers/rank3_cover/` | Version 2.6: sources of the rank-three covering check (`cover2.cpp`, `cover3.cpp`, `verify_fam.cpp`), the shape lists for packing numbers up to 5, `controls.sh`, `split_sums.py`, and a README with the totals of the packing-number-6 search |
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

1. scans every Lean source for `sorry`, `admit`, `native_decide`, `unsafe`, `axiom` declarations, `implemented_by` and `extern`, outside comments, and checks that every Lean file starts with `module` and has at most 10,000 lines (the 17 deliberate holes are five in `Challenge.lean` and twelve in `ChallengeV2.lean`),
2. runs `lake build Erdos719 Solution SolutionV2 Audit` and fails on errors or warnings, then builds `Challenge` and `ChallengeV2`, allowing only warnings about the deliberate holes,
3. compares theorem types and definition types and bodies in separate Lean environments for each Challenge/Solution pair (five theorems and five definitions for version 1, twelve theorems and eight definitions for version 2),
4. runs `lake env lean Audit.lean`, prints the axioms of every public theorem and fails unless they are within `propext`, `Classical.choice` and `Quot.sound`,
5. runs the Python checkers in `scripts/`,
6. checks that the three notes are present (they describe version 1 only),

and prints `VERIFY_OK` as its last line when everything passes. With Mathlib already downloaded, a run takes a few minutes on a laptop.

To check the frozen data: `shasum -a 256 -c data/SHA256SUMS`. To rebuild the notes: `tectonic paper/<name>.tex`.

The rank-three covering check of version 2.6 is not part of `verify.sh`. To build its programs and run its controls at small orders (packing numbers up to 5 under the real budget, and a forced smaller budget at packing number 3), from the repository root:

```sh
sh checkers/rank3_cover/controls.sh
```

It needs a C++17 compiler and Python 3, takes about 20 seconds, and ends with `CONTROLS_OK`. It does not run the search at packing number 6. The inputs and the totals of that search are in `checkers/rank3_cover/README.md`.

## Provenance and AI assistance

Authored and maintained by Nicolas Fernando Martini (nmartini.dev@gmail.com). The proofs, Lean formalizations, Python checkers and notes were produced with AI assistance (Gemini 4 Neon and Codex GPT-6.3 Astra) and machine-checked in Lean 4. Claude Opus 5.5 assembled this repository from the development tree and adjusted the notes' metadata and paths. Every result in the theorem tables is checked by the Lean kernel with standard axioms only. No independent human review of the Lean source is recorded.

Codex (GPT-6) produced the ten-vertex proof. A separate Codex (GPT-6) session checked its statement. Earlier reports identify their Codex reviewers as GPT-6.3 Astra. Gemini 4 Neon checked the quasi-polynomial statements and their range.

Review history, as recorded in `reviews/`:

- The cone and codimension results and the extended-cone results each had two blind reviews by Gemini 4, Codex audits of the Lean proofs, and Gemini cross-checks of the notes.
- The quadratic-cone material had its two blind reviews from one model family (Gemini 4), a Codex audit of the Lean proofs, a Gemini review of the Python checker and a Gemini check of the note.
- All blind reviews so far come from a single model family.
- On 17 December 2026 Claude Opus 5.5, the model that assembled this repository, compiled every module from scratch, checked the axioms of all declarations, compared the definitions with formal-conjectures and checked non-vacuity on small cases in the kernel. It asked for six wording fixes in this README and the notes, which were made in version 1.0.0. Its report is not part of this repository.
- Claude Opus 5.5 also made the port to Lean `v4.37.0` in version 1.1.0.
- Version 2: the new Lean files were produced in the same way, with AI assistance, and machine-checked in Lean 4. A separate statement check by Claude Opus 5.5 (17 December 2026) compiled them from their source commits, swept the axioms of every declaration, checked each headline statement in the kernel against an independently written statement of #719 or of the covering inequality, and checked the coverage of $n \le 3r$. It found no soundness problem and asked for six presentation fixes (the audited build, the two corollaries, the covering statements, one copy of the shared helpers, credit for the graph case, the exact coverage), which version 2 applies. A separate validation of the $(4, 12)$ proof checked its statement in the kernel in the same way and found no soundness problem. Claude Opus 5.5 made the port to `v4.37.0` and assembled version 2. Its report is not part of this repository.
- Version 2.2: `Erdos719/R5Reduction.lean` and `Erdos719/R5N15.lean` were produced in the same way, with AI assistance, and machine-checked in Lean 4 (`v4.34.1` and `v4.37.0`) with `decide +kernel` finite checks and standard axioms only, audited by `Audit.lean` and `verify.sh`. Codex (GPT-6) checked the five rank-five statements and the exception-free coverage theorem.
- Version 2.3: the twelve sharper cubic and quartic theorems of `Erdos719/SharperCubic.lean`, the eight corollaries and subsumed ranges in the same file, and the polynomial-degree theorems of `Erdos719/SuperPoly.lean` were produced in the same way, with AI assistance, and machine-checked in Lean 4 with standard axioms only, audited by `Audit.lean` and `verify.sh`. Two separate independent statement checks were made on 17 December 2026 by Gemini 4 Neon, a model family distinct from that of the Codex (GPT-6) sessions that wrote the proofs: one for each file, each on the Lean `v4.34.1` source before the port to `v4.37.0`. Each built its file and imports from a clean copy with warnings as errors, and scanned them for `sorry`, `admit`, `native_decide`, `unsafe`, `axiom` and similar escapes. On axioms, the check of the sharper cubic file swept all 1,043 declarations of that file and its three imports, public and private, and both checks ran `#print axioms` on every public declaration; all depend only on `propext`, `Classical.choice` and `Quot.sound`. On statements, the check of the sharper cubic file proved in the kernel that each of its 20 theorems has exactly the conclusion of `Erdos719.erdos_719_stmt`, the upstream statement of #719 (see [The problem](#the-problem)), for its range of $r$ and $n$, with no further hypothesis and no certificate argument; it kernel-checked a tight witness at the top of each range and proved that the extremal bound stays below $\binom{n}{r}$, so that no statement holds trivially; it recomputed all 31 integer certificates independently; and it kernel-checked the implications that make 8 of the 20 theorems corollaries or subsumed ranges. The check of the polynomial file proved in the kernel that its three theorems of #719 are equal to an independently written conclusion, compared the five definitions and `erdos_719_stmt` byte for byte with version 2.0.0 and with upstream formal-conjectures, kernel-checked the witness at $r = 1{,}528{,}823{,}808$ and the triviality of the range below it, and read the quantifiers of `erdos_719_all_poly_degrees`. Neither found a soundness problem. Each ended `PASS WITH REQUIRED FIXES`, asking for file and namespace names without development labels, docstrings, the audited build, the labelling of the corollaries and the statement of the trivial range below the threshold; version 2.3 applies these. Neither built the ported `v4.37.0` files of this repository, and neither report is part of this repository. The statements of the 26 public declarations in the two ported files are the same text as in the checked sources, by a text comparison of the GLM session that assembled version 2.6 (not a kernel check). The statement check by Claude Opus 5.5 of 17 December 2026 covered the six Lean files of version 2.0.0, and the Codex (GPT-6) statement check covered the five version 2.2 statements and `Coverage.coverage_three_r_all`; neither covers the version 2.3 statements. The version 2 registry metadata (`registry/v2/formalization.yaml`) names the reviewers of the registry entry as a whole, and its notes describe the validation of version 1.0.0. Codex GPT-6 prepared the version 2 registry files.
- The Palomar Comparator run is a mechanical verification, not an agent review. On 17 December 2026, at commit `7be9c36`, the registry's workflow ran [Comparator](https://github.com/leanprover/comparator) on the twelve theorems of `comparator-v2.json`. For each of them it checks that the declaration in `SolutionV2.lean` has the same type as the declaration of the same name in `ChallengeV2.lean` and depends only on `propext`, `Quot.sound` and `Classical.choice`. Ten of the twelve are version 2.3 theorems: `erdos_719_degree_cone`, `erdos_719_all_poly_degrees`, four of the sharper cubic bounds and the four quartic bounds. The other two are `Coverage.coverage_three_r_all` (version 2.2) and `erdos_719_universal_d0_three_cone` (version 2.0.0). The run shows that these twelve Challenge statements are proved in Lean from the three axioms. It does not read the mathematics, and it does not compare the statements with what this README says they mean, which is what an agent statement check does. The other version 2.3 theorems of the tables (the four cubic bounds that begin at $r = 20$, 58, 83 and 137, their corollaries and `superPolyExp_unbounded`) are not in the Comparator configuration. The Comparator run is a check of the ported files of this repository and does not replace an agent statement check; the statements of all version 2.3 theorems were checked by the two Gemini 4 Neon checks of the previous bullet, on the sources before the port.
- Version 2.5: Codex (GPT-6) produced the ten-vertex proof, and a separate Codex (GPT-6) session checked its statement. Gemini 4 Neon checked the quasi-polynomial statements and their range.
- Version 2.6: the rank-three covering check of [Changes in 2.6](#changes-in-26) was written and run by GLM sessions with their own code (sources in `checkers/rank3_cover/`). The proof of the corrected reduction step was written by one GLM session and has not been read by a session of another model family. The paper steps of the chain to fifteen vertices were read by one GLM session, and the certificates of that chain were checked by a checker written by a GLM session. No human review is recorded for any of it. A GLM session assembled version 2.6: it wrote the two README corrections, placed the checker sources under `checkers/` unchanged, and ran the small-order controls of that folder and `verify.sh` in a fresh clone. It did not rerun the search at packing number 6.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE).
