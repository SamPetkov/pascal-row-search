# Finding a Row of Pascal's Triangle from Its Nonzero Entries

Samuil Petkov · Department of Physics, École normale supérieure, Université PSL · 21 December 2026

[Paper](main.pdf) · [LaTeX](main.tex) · [Combined Lean results](PascalResults.lean) · [Replay](PascalResults.log)

## A first example

Suppose you know that the row is between 0 and 24. Write it as $n=x+5y$, where both digits lie between 0 and 4. In column 7 the entry is nonzero modulo 5 exactly when $x \ge 2$ and $y \ge 1$. This single question tests both digits.

For row 18 we ask about columns 7, 3, 4, 15 and 20. The answers are yes, yes, no, yes and no. The number of rows still possible falls from 25 to 12, 8, 4, 2 and finally 1. [Run this example](example.py) with `python -B example.py`. Section 3 of the paper explains the other branches.

The ternary result is different. With digits 0, 1 and 2, no joint strategy improves on two questions per digit in the worst case. The first seven exact costs modulo five are 3, 5, 8, 10, 12, 15 and 17. For eight digits, this edition gives a lower bound of 19 questions and an upper bound of 20.

## Reproduce

From the repository root, `python -B verify.py` runs the finite checks and compares the Lean source hashes, import hashes and printed axiom reports with the recorded kernel replays. It uses only Python 3.10 or later. A successful log check alone does not compile Lean.

For a fresh build, install Lean through elan and use the pinned toolchain (Lean 4.31.0) and Lake manifest. The only direct external Lean dependency is [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f). The mathlib cache is optional and saves recompilation. The Lean commands below compile the sources and replay each module with the kernel. Some proofs produce style warnings. The recorded declarations use only standard Lean axioms.

To run each step separately, use the commands below.

```text
python -B pascal.py
python -B five-search.py
python -B five-check.py
python -B six.py
python -B generate.py
python -B generate5.py
lake exe cache get
lake build
lake env leanchecker PascalRows
lake env leanchecker FiveDigits
lake env leanchecker Ternary
lake env leanchecker PascalOracle
lake env leanchecker PascalTrees
lake env leanchecker DigitEncoding
lake env leanchecker TernaryRows
lake env leanchecker SixDigits
lake env leanchecker PascalRate
lake env leanchecker SixRows
lake env leanchecker TernaryBound
lake env leanchecker ThreeDigits
lake env leanchecker SearchPrinciples
lake env leanchecker PascalResults
lake env leanchecker TreeStatistics
```

* [Small grids](pascal.py) use direct binomial evaluations to check every generated mask, then exact decision-tree search. The [5 by 5](tree-5.json) and [11 by 11](tree-11.json) trees are machine-readable. See [output](pascal.log).
* [Five-digit search](five-search.py) recovers a [depth-12 tree](tree-3125.json). An internal node is [column, yes child, no child]. A leaf is a row number. Coordinates run from least significant to most significant. A yes answer to threshold t translates its surviving points by −t to put the least point back at zero. This subtraction never borrows because each surviving digit dominates the corresponding digit of t. A no answer leaves a downset. Every useful threshold in a downset belongs to it, so the search considers all relevant tests.
* [Independent replay](five-check.py) calls math.comb on all 3,125 paths. The [histogram](five-check.log) gives depths 10, 11 and 12 on 1, 968 and 2,156 inputs respectively. Search success only certifies the upper bound. The lower bound is the number of binary leaves.
* [Six digits](six.py) enumerate necessary splits only on the all-no path. Columns with identical previous thresholds are exchangeable. Inclusion–exclusion counts the remaining rows without building a 15,625-row tree. The [complete output](six.log) expands the grouped rows of the paper's table.
* [Lean replay A](PascalRows.log) and [Lean replay B](FiveDigits.log) check the decision trees in the digit model and the scaling equivalence. Neither run assumes an external solver's answer. Lucas's reduction, the six-digit enumeration and general prime bounds are outside these modules. The generator scripts rebuild source from the certificates or compare it with existing files.

## Formal coverage

Some Lean comments use earlier equation numbers. In the [paper](main.pdf) the split rule is (4), scaling is (5) and inclusion–exclusion is (6).

Start with [PascalResults.lean](PascalResults.lean). It imports the theorem modules together, proves the first seven values as a single theorem and prints the dependencies of the paper's main statements. The [kernel replay](PascalResults.log) records the source hashes for those imports.

| Paper result | Lean theorem | Source and replay |
| --- | --- | --- |
| Lucas’s criterion, Fine’s count and general adaptive bounds | `choose_mod_prime_ne_zero_iff_digits_le`, `fine_formula`, `eq2_bounds` | [Source](PascalOracle.lean) · [Log](PascalOracle.log) |
| Exact nonadaptive cost and recursive split rule | `nonAdaptive_upper_bound`, `nonAdaptive_lower_bound`, `optDepth_rec` | [Source](SearchPrinciples.lean) · [Log](SearchPrinciples.log) |
| Ternary and mixed adaptive cost | `pascalCost_three`, `mixed_ternary_binary_lower_bound`, `mixed_ternary_binary_upper_bound` | [Source](TernaryBound.lean) · [Log](TernaryBound.log) |
| 11 by 11 and scaling to larger primes | `pascalCost_eleven_two`, `pascalCost_prime_two_scale` | [Source](PascalTrees.lean) · [Log](PascalTrees.log) |
| Three digits and inclusion–exclusion | `pascalCost_five_three`, `card_survivingBox_eq_inclExcl` | [Source](ThreeDigits.lean) · [Log](ThreeDigits.log) |
| Six digits | `pascalCost_five_six` | [Source](SixRows.lean) · [Log](SixRows.log) |
| First seven costs modulo five | `pascalCost_five_first_seven` | [Source](PascalResults.lean) · [Log](PascalResults.log) |
| Limiting cost per digit | `pascalCost_five_asymptotic` | [Source](PascalRate.lean) · [Log](PascalRate.log) |

The theorems above use the namespace `PascalOracle`. [TreeStatistics.lean](TreeStatistics.lean) and [replay](TreeStatistics.log) check the certificate data separately. These include the roots of the two small trees, the first thresholds of the five-digit tree, the 3,125 leaves and the entire depth histogram. The finite searches, histogram and printed table also have independent Python checks. Lean proves the numerical optima independently of the search programs.

[PascalOracle.lean](PascalOracle.lean) and [replay](PascalOracle.log) prove the digit criterion from binomial coefficients for every prime, Fine’s count, the information and coordinate-search bounds, and subadditivity for adaptive row search. The depth of a query tree is its worst-case number of questions. A query is a column smaller than the number of possible rows.

### Adaptive ternary proof

[Ternary.lean](Ternary.lean) and [kernel replay](Ternary.log) cover arbitrary deterministic adaptive decision trees on digit vectors. The correctness predicate quantifies over every vector of length d. The lower bound forces a path of length at least 2d in every correct tree. An explicit matching tree gives the minimum in Ternary.T3_eq. The theorem uses only propext, Classical.choice and Quot.sound. Neon XHigh wrote the argument. The checked source removes redundant tactics and makes one transitivity step explicit. [TernaryRows.lean](TernaryRows.lean) and [replay](TernaryRows.log) prove the exact cost for queries about binomial coefficients. The proof uses the general Lucas theorem in PascalOracle, converts trees in both directions and proves T3Rows_isLeast and T3Rows_eq for every d.

[TernaryBound.lean](TernaryBound.lean) and [replay](TernaryBound.log) give the mixed-alphabet result directly in the general row-query model. Among the d + e base-three digits of the unknown row, e are restricted to zero and one. The exact cost is 2d + e. Setting e to zero gives a second proof of the ternary formula.

### Other prime moduli

[DigitEncoding.lean](DigitEncoding.lean) and [replay](DigitEncoding.log) encode a digit vector as a row index and prove that every permitted query gives the corresponding dominance test. [PascalTrees.lean](PascalTrees.lean) and [replay](PascalTrees.log) transfer the two- and five-digit trees to row queries. This proves T₅(1), T₅(2), T₅(4), T₅(5), T₅(7), T₁₁(2) and the two-digit scaling law over primes.

### The six-digit obstruction and the limiting cost

[SixDigits.lean](SixDigits.lean) and [replay](SixDigits.log) prove that a correct tree on the six-digit grid must have depth at least 15. The proof follows four consecutive no answers, checks the allowable box volumes and uses permutations of equivalent columns. The same module proves existence of a tree of depth 15 in digit coordinates.

[SixRows.lean](SixRows.lean) and [replay](SixRows.log) prove the exact cost for queries about binomial coefficients. Every correct row search induces a correct digit search of the same depth. This gives the lower bound. Combining the already checked five-digit tree with a one-digit search attains it.

[PascalRate.lean](PascalRate.lean) and [replay](PascalRate.log) prove convergence of T₅(d)/d and the bounds log₂ 5 ≤ lim T₅(d)/d ≤ 12/5 for the binomial oracle. The upper endpoint uses the checked five-digit tree.

## Errata and deviations

The [scope comparison](docs/ERRATA-AND-DEVIATIONS.md) records zero known mathematical errata and 2 differences of formulation or proof coverage for this paper.

## Citation and rights

Please cite Samuil Petkov, *Finding a Row of Pascal's Triangle from Its Nonzero Entries* (2026), and identify the revision used for computations. See [citation metadata](CITATION.cff). The paper describes AI assistance in mathematical development, computation and writing. Gemini 4 Neon XHigh contributed Lean proofs. AI assistance also included compiler repairs and verification tooling.

Copyright © 2026 Samuil Petkov. No separate software or manuscript licence is granted here. External dependencies retain their own licences.
