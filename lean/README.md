# Support bounds and coefficient survival

This partial formalization accompanies [version 2.0](../paper.pdf#page=18). With Python 3.10 or later, Lean 4.19.0 and the mathlib revision pinned in [lakefile.toml](lakefile.toml), run from this directory

```sh
lake update
lake exe cache get
lake env python verify.py --report reproduced.txt
```

[The verifier](verify.py) rebuilds the sources and their [aggregate import](HahnCut.lean) in temporary directories, treats warnings as errors and audits the dependencies of all 50 named theorems with `#print axioms`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Compare with [the recorded source hashes and audit](verification.txt).

## Relation to the proof

* [Scales](HahnCut/Scales.lean) and [CutTest](HahnCut/CutTest.lean) give the ordinal jump, cofinality, boundary and hereditary rank tests. The identifiers `scale` and `block` denote the functions F and B of Section 1.
* [Mixed](HahnCut/Mixed.lean) proves the natural-sum inequalities and the mixed induction from the successor and limit estimates. The proof that the ordered group supplies the input estimates uses the interval analysis in Section 4.
* [SparseChoice](HahnCut/SparseChoice.lean) formalizes the finite exclusions in a real component and uniqueness against competing words of arbitrary length. [SumOrder](HahnCut/SumOrder.lean) indexes ordered blocks of positive weighted sums using ordinal quotient and remainder.
* [NoCarries](HahnCut/NoCarries.lean) and [FrobeniusDigits](HahnCut/FrobeniusDigits.lean) prove uniqueness of the digit assignment and the corresponding coefficient formula in a finite multivariate polynomial ring.

Section 3 passes to Hahn coefficients and also handles decreasing classes. These steps, the decomposition into intervals, henselianity, algebraic closure and the descriptive set theory are proved in the text.
