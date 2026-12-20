# Errata and deviations

**[Finding a Row of Pascal's Triangle from Its Nonzero Entries](../main.pdf)**

The comparison uses the [TeX source](../main.tex) in this repository. No known mathematical errata were identified. There are 2 differences in presentation or verification scope.

* Equation (4) ranges over nontrivial splits of a nonempty finite candidate set. Lean expresses the minimum over the attainable integer depths as an infimum. Its recursive theorem assumes at least two candidates, since singletons are handled separately.
* The search for trees runs in Python. Lean verifies the supplied witnesses and proves the matching lower bounds. It also checks the five-digit depth histogram. The example on page one is tested separately by direct binomial evaluations.

Earlier equation numbers in some Lean comments are cross-referenced in the [proof guide](../README.md#formal-coverage). The Lean declarations and their checked hypotheses take precedence over those comments.
