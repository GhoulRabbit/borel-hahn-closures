# Borel algebraic closures in Hahn fields

Zirun Nie · Qiuzhen College, Tsinghua University  
Preprint · v2.0 · 19 December 2026

[Read the paper](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/borel-hahn-closures/) · [Source](paper.tex) · [Lean](lean/README.md) · [First version](https://github.com/GhoulRabbit/borel-hahn-closures/blob/v1.0/paper.pdf)

## Support order types of Hahn series fields

When do Hahn series with support order type below a fixed ordinal form a field?

In characteristic two, summing monomials with exponents 2 − 1/q over all primes q gives a series h of support type ω. The support of 1/(1 − h) has type ω^ω. Distinct binary places let us keep arbitrarily many successive blocks of terms despite cancellation.

We classify the countably infinite strict support bounds that define subfields of a Hahn field for each ordered abelian exponent group, over any coefficient field. With rational exponents the least bound is ω^(ω^ω). The least bound that works for every group is ε₀. The classification in between depends on the distribution of intervals in the chain of Archimedean classes whose associated convex quotients contain a copy of the rational order.

The [group tests](paper.pdf#page=2) use the following notation. Set $F(a)=\omega^{\omega^a}$. Every epsilon number works. If the group contains a copy of the rational order, any other admissible bound must be $F(\lambda)$ for a nonzero limit $\lambda$. Remove one copy of the last term of its Cantor normal form, writing $\lambda=\beta+\tau$ with $\tau=\omega^\xi$. Both of the following obstructions must be absent, and this suffices.

1. An increasing sequence of Archimedean classes of type $\omega^\lambda$.
2. A sequence of successive disjoint intervals of classes of type $\omega^\tau$, each with an associated convex quotient containing a copy of the rational order.

If the group contains no rational order, the classes are well ordered, say of type $\zeta$. A bound other than an epsilon number works exactly when it exceeds $\omega^\zeta$. Every field obtained in this way is henselian. With divisible exponents and algebraically closed coefficients, it is algebraically closed.

[Theorem 1.2](paper.pdf#page=3) gives a sharp bound on the support of a reciprocal. A single support with unit coefficients realizes equality in every characteristic under the hypotheses there.

## Borel algebraic closures

Which Borel fields admit Borel algebraic closures?

A Borel field with a coefficientwise Borel Hahn presentation over a countable exponent group has a Borel algebraic closure whenever the coefficient field admits a Borel embedding into an algebraically closed Borel field. This answers [Montalbán and Nies, Question 2.8](https://math.berkeley.edu/~antonio/papers/BorelEMU.pdf#page=6) (Tianyuan Problem 5.2) for these presentations. The [companion preprint](https://github.com/GhoulRabbit/borel-field-obstruction/blob/0153c3f54df5bf9985be5ba96dfef57f038ba88e/paper.pdf) gives counterexamples for general Borel fields.

Fix the additive group of a countable direct sum of copies of ℚ. For each intermediate candidate bound, the orders giving a field form a complete coanalytic set. Even on the bad orders there is no relatively Borel choice of a series witnessing failure of closure under inversion. See [Sections 6 and 7](paper.pdf#page=15).

## Hahn 级数域中支集序型的上界

哪些支集序型上界能让 Hahn 级数对取逆封闭？

固定有序阿贝尔群，让支集序型严格小于一个可数无穷序数。哪些上界能给出子域，完全由指数群决定。有理数指数允许的最小上界远小于对所有指数群都有效的最小上界。即使固定群的加法，只改变群序，对每个中间候选上界，判定所得集合是否为域也是完全余解析问题。

哪些 Borel 域有 Borel 代数闭包？若域有逐系数 Borel 的 Hahn 表示，指数群可数，系数域能 Borel 嵌入代数闭的 Borel 域，则原域有 Borel 代数闭包。

## Verification and versions

Lean checks 50 named theorems in seven modules. These include ordinal estimates, sparse choices in real components, and noncancellation in finite polynomials. The passage to Hahn series, the interval decomposition, and the valued-field and Borel arguments are proved in the paper. See the [proof guide](lean/README.md) and [axiom audit](lean/verification.txt).

Run `python verify_examples.py` with Python 3.10 or later and compare the output with [verification.txt](verification.txt). The [finite checks](verify_examples.py) include four positive characteristics and a cancellation control. To typeset the paper, run XeLaTeX three times on [paper.tex](paper.tex) with the fonts specified in its preamble.

[v1.0](https://github.com/GhoulRabbit/borel-hahn-closures/tree/v1.0) of 6 December 2026 treated the uniform bound. [v2.0](https://github.com/GhoulRabbit/borel-hahn-closures/tree/v2.0) gives the classification for each group, the sharp reciprocal estimate, and the complexity and selection results.

Astra, an AI assistant from OpenAI, developed the classification and constructions, wrote the proofs and text, and carried out the partial Lean formalization and finite checks.

## Citation

Zirun Nie. Borel algebraic closures in Hahn fields. Preprint, version 2.0, 19 December 2026. https://github.com/GhoulRabbit/borel-hahn-closures/blob/v2.0/paper.pdf

PDF SHA-256 `bcb2516653105cbf37131ec7bb002823f6ae909e80c45c01b612c7ae7f1225c1`
