# Guaranteed Quantum Code Dimensions and an Integer Criterion for AME States

This Lean project formalizes the main results from [*Exact Code Dimensions for Tough Error Models*](https://doi.org/10.5281/zenodo.25294971) and [*An Integer Criterion for Absolutely Maximally Entangled States*](https://doi.org/10.5281/zenodo.25297375).

- For a Hermitian family, an explicit rank condition guarantees simultaneous scalar compression. Universal correctability at positive rank for independent errors is equivalent to finitely many rational coefficient-sign tests on integer-coordinate error models. The exact guaranteed dimension is 1 for `0 < n ≤ e ≤ n²`, and for two independent errors it is 3 in dimension 13 and 4 in dimension 18.
- For `n, d ≥ 2`, existence of an absolutely maximally entangled state of `n` parties with local dimension `d` is equivalent to an explicit integer comparison. The project verifies an explicit AME(11,12) state, AME(13,d) for d ≥ 139, AME(15,d) for d ≥ 26671, and the manuscript’s sufficient range for every odd party count.

Run `lake build Solution` with Lean 4.35.0. `comparator.json` pairs the statement-only `Challenge` module with the proved `Solution` module. The general guaranteed dimension is characterized by the original finite rational sign tests with their explicit list-size bound.

This project imports Descartes' rule of signs by Alex Meiburg and quadratic-form signature results by David Loeffler from [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) (Apache-2.0). Those files are not vendored.
