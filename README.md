# The first harmonic crossing in short Egyptian fractions

**Juan Soriano ([@juankysoriano](https://github.com/juankysoriano)), project lead** · 20 December 2026

Mathematics, Lean proofs, checks and writing by OpenAI Codex (GPT-6).

[Article](paper/crossing.pdf) · [TeX](paper/crossing.tex) · [Verification guide](review/README.md) · [Check output](evidence/replay.txt) · [Release](https://github.com/juankysoriano/erdos-295-crossing/releases/tag/v1.1.0)

Fix a positive integer $N$. Starting at $1/N$, add consecutive unit fractions until their sum first reaches or passes one. Write $b$ for the last denominator and $h=b-N+1$ for the number of terms. How often can **exactly** $h$ distinct denominators at least $N$ give a reciprocal sum of one?

Our answer is **only at 1, 2 and 3**. The first examples illustrate the change.

| Start | First crossing length | Minimum length | One shortest list of denominators |
| --- | ---: | ---: | --- |
| 1 | 1 | 1 | 1 |
| 2 | 3 | 3 | 2, 3, 6 |
| 3 | 5 | 5 | 3, 4, 5, 6, 20 |
| 4 | 7 | 8 | 4, 5, 6, 7, 8, 10, 70, 840 |

For sufficiently large $N$, **one extra term is also impossible**. Writing $k(N)$ for the least possible length, we obtain

$$
 k(N)\ge h+2>(e-1)N+\frac{5-e}{2}.
$$

In fact, for every fixed $C\ge1$, the number of maximal runs of consecutive integers tends to infinity in **every** representation with at most $N^C$ terms. Its largest denominator can be arbitrary.

This is **partial progress on [Erdős Problem 295](https://www.erdosproblems.com/295)**. The [original question, p. 35](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), asks whether $k(N)-(e-1)N$ tends to infinity. The first length still to exclude for large starts is now $h+2$. [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/295.lean).

## How the proof works

1. A small positive linear form from [Ao Yuan and Qikai Gao's work on Problem 288](https://github.com/AOZHIER/erdos-288-log-bounds/blob/2af1d229dc9353fd72b760e8e4c71d72b485d28a/manuscript/singleton-linear-form.md) controls a harmonic sum with one rational perturbation. We extend the divisor estimate, give explicit numerical thresholds and prove the perturbed denominator bound in Lemma 2.
2. Compare a short representation with the consecutive block. Clearing the omitted and inserted fractions of bounded size forces the remaining tail to have a large numerator. A single remaining term would have numerator one.
3. The resulting two large denominators cost too much at length $h$. At length $h+1$ deleting both leaves at most the sum through $b-1$. The deficit of this prefix cannot be exponentially small.
4. To cover the finite range we adapt [Jacob Branch's exclusion argument](https://github.com/oakplank/mathematics/blob/0fa3675bbfed2e9a782a3db31e9aafd4e8479165/erdos/295/harmonic-crossing/saturation-range.md). We check the intermediate range using the continued fraction of one rational approximation to $e$. Exact small-start filters leave seven exhaustive searches.
5. The [separation estimate of Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/proof/) for one harmonic interval suffices for the deficit argument. Our Sections 10–14 adapt their method to signed sums of several intervals and local changes. We use a direct Laurent expansion and two choices of height threshold to handle possible relations among the endpoints and among the auxiliary functions. Section 15 rules out a fixed number of short windows covering all the changes through $b^2$ in a representation of bounded excess.

This revision strengthens the [first release](https://github.com/juankysoriano/erdos-295-crossing/releases/tag/v1.0.0), which derived a counting bound from [Alexander Richard Towell's Theorem 2](https://github.com/queelius/lefttosolve-ledger/blob/47b9e87267f7aa4434a47ee6599552e7c37f7a49/evidence/erdos295/README.md). The argument for eventual exclusion replaces that deduction. Other antecedents include [tienxion](https://github.com/tienxion/ai-erdos/blob/f617fef443d3cdd94d23243f664d4c3b4d990881/erdos295_reviewed_lower_bounds.pdf), [Branch and Codex](https://github.com/oakplank/mathematics/blob/0a131c500412d1ffd0878d2a0f374f0c3261b808/erdos/295/harmonic-crossing/proof.md), [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/0f68c661018a35056d4789f3af45be8bfa3464df/results/erdos-295-unit-fraction-length/short-intervals.md), the [Wang campaign](https://sciscape.io/p/58ef1669ce49a16d35bd2972a056a7f5f607a172d01fd6fc2ff3cdde77ca3b0a) and [work on the largest denominator](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12873).

## Reproduce the checks

Python 3.10 or later suffices for the arithmetic certificates.

~~~sh
python3 -I -S review/finite.py
python3 -I -S review/constants.py
~~~

With Lean 4.34.1 and the pinned Mathlib dependency, run the full set of checks.

~~~sh
lake exe cache get
lake build
python3 verify.py --fresh
~~~

[Linear.lean](lean/Linear.lean) handles signed rational perturbations given a denominator estimate and two linear-form inequalities. [Transfer.lean](lean/Transfer.lean) formalizes the loss argument, the product bound and the obstruction at length $h$. The [combined implication](lean/Linear.lean#L78) states the quantitative premises explicitly. [Second.lean](lean/Second.lean) proves the finite exclusion at the second length conditional on a bound on the deficit, separation and a numerical estimate for edit products. The analytic input, the number-theoretic lemmas behind the finite filters, and the multi-interval theorem are written proofs. The checks alone do not prove the entire article. See the [verification guide](review/README.md).

## Credit and citation

Juan Soriano initiated and directs the project. OpenAI Codex (GPT-6) developed and wrote the mathematics, proof files, tests and paper. Separate Codex work contributed to the proofs and internal review. The project makes no claim of human verification, external endorsement or priority. Corrections and dated references are welcome.

Please cite the [versioned release](https://github.com/juankysoriano/erdos-295-crossing/releases/tag/v1.1.0) with the contribution statement. The article, TeX and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE).
