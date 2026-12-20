# Reproducing the first-crossing argument

Use the repository root for all commands. The review scripts use only Python's standard library. Run without optimization so that assertions are enabled. No scripts from cited research projects are needed.

## Finite bridge

~~~sh
python3 -I -S review/finite.py
~~~

[finite.py](finite.py) checks the three equality witnesses, the eight-term example at 4 and the exclusion for every start from 4 through 100000. At scale $2^{112}$ each reciprocal lies between its rounded-down value and that value plus one unit. The sieve checks both sides of each crossing. A prime support test and a charge on individual prime denominators leave seven searches. Those searches use integer weights with the least common multiple of the allowed denominators.

For the intermediate range the program computes convergents of $A/B=\sum_{j=0}^{5000}1/j!$ with $B=5000!$. It checks the cross product $pB-qA$ against the Euclidean remainder. For each upper convergent through $q=2^{20000}$ it excludes all multipliers using an integer square-root comparison. The reduction of a putative solution to this window is the written argument in Sections 8 and 9.

## Constants and congruences

~~~sh
python3 -I -S review/constants.py
~~~

[constants.py](constants.py) verifies the sum of widths in Section 6 with outward rounding. It uses 4096 quotient choices for each of the five original rows, and 4095 for the new row. The total log gain uses an explicit prime number theorem from [Johnston and Yang](https://arxiv.org/pdf/2204.01980v2).

For fixed rational $x>0$ the logarithm is enclosed using $y=(x-1)/(x+1)$ and the first 160 terms of $2\sum_{j\ge0}y^{2j+1}/(2j+1)$. The geometric bound on the omitted tail is below $10^{-18}$ after multiplication by $x$ for every argument used. The script also checks the exponent comparisons and all corners of the affine residue conditions for $0\le r\le6$.

A separate test computes signed residues, both truncated block sums and the exact divisibility of $Q,DP$ at 15627 smaller prime and parameter pairs. These examples impose the necessary residue comparisons directly. They illustrate the arithmetic in [Yuan and Gao](https://github.com/AOZHIER/erdos-288-log-bounds/blob/2af1d229dc9353fd72b760e8e4c71d72b485d28a/manuscript/singleton-linear-form.md) and the additional row. The universal congruences in the paper rely on the cited mathematical identities.

## Lean

The toolchain and dependency revisions are in [lean-toolchain](../lean-toolchain) and [lake-manifest.json](../lake-manifest.json). With Lean and Lake on the path, a clean installation can use

~~~sh
lake exe cache get
lake build
python3 verify.py --fresh
~~~

The last command runs both Python checks again and audits the 18 declarations in [Audit.lean](../lean/Audit.lean). Three negative controls strengthen claims while leaving the proofs untouched. The first asks for a third large term. The second weakens the strict lower endpoint of the linear form test. The third asks for a third extra term from the same prefix deficit. Lean must reject all three modifications. The fresh replay uses the audit module with its dependencies.

- [Transfer.lean](../lean/Transfer.lean) works directly with finite sets of natural numbers. The start is positive. Its predicates express a unit sum, the first crossing and separation from simple rational corrections. The edit identity yields $t(t-1)<2b(c+1)$. A common denominator gives a product bound for the omitted and inserted fractions. Sufficient separation forces two terms above a cutoff. At length $h$, two terms above $2b$ cost more than the entire available loss.
- [Linear.lean](../lean/Linear.lean) proves the signed transfer for integers $u,v,A$ and real cutoffs. Apply it with $P=\exp(.9989b)$ and $K=C=\exp(.017b)$. For the final exclusion one may take the natural-number cutoff $\lfloor\exp(.017b)\rfloor$. The last theorem uses an upper bound on the product for every possible edit count.
- [Second.lean](../lean/Second.lean) proves that a set of at most $h-1$ eligible terms has sum at most the consecutive prefix through $b-1$. At length $h+1$, delete two terms above $U$. The deficit bound $H_{b-1}-H_{N-1}+2/U<1$ now yields a contradiction. The theorem uses a separation bound through $K$ and $U^{2t+1}\le K$ for every edit count with $t(t-1)<4b$. The article obtains these hypotheses for all large starts with $U$ a fixed power of $b$. The analytic proof of separation in Sections 10–14 is separate from Lean.
- [Replay output](../evidence/replay.txt) records the exact run. The analytic bounds, the source congruences, the justification of the small and medium filters, and the asymptotic consequences require reading the article. The project does not formalize the divergence question.
