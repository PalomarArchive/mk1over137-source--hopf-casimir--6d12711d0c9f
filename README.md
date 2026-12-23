# Equal quantum dimensions and different Hopf link invariants beyond any fixed Casimir degree

Lean 4 proofs for the paper of the same title by [Mohan Kolli](https://orcid.org/0009-0008-0270-2045), [Hexagon 2612.05988v1](https://hexagonmath.org/2612.05988v1). Version 2.0.0.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml) · Lean 4.37.1 · Mathlib v4.37.1 · [Apache License 2.0](LICENSE)

Colour both components of the zero-framed Hopf link by the same irreducible representation of $\mathfrak{sl}_N$. [Hauke Reddmann asked on MathOverflow](https://mathoverflow.net/questions/240231/expressing-knot-polynomials-as-casimirs) whether the invariant of a link with $n$ crossings can be recovered from the Casimirs of order at most $2n$ and the quantum dimension. The Hopf link has two crossings.

For ordinary Casimirs the answer is no, and no other single cutoff works for all $N$ at once. For every $d$ there are two colours of some $\mathfrak{sl}_N$ with the same central characters through degree $d$ and the same quantum dimension, but different invariants. For $d=4$, the bound suggested in the question, there is a pair in $\mathfrak{sl}_9$. For fixed $N$ the central characters through degree $N$ determine the colour, so $N$ must grow with $d$.

Here the central character of a representation through degree $d$ consists of the scalars by which the elements of filtered degree at most $d$ in the centre of $U(\mathfrak{sl}_N)$ act. The question leaves open whether ordinary or quantum Casimirs are meant. A bound on the degree says little about quantum Casimirs unless the allowed expressions are restricted too, because the eigenvalue of a single one, as a function of $q$, already determines the colour (Section 6 of the paper, not formalized).

## Why the question matters

Divide the coloured invariant of a knot by the quantum dimension of its colour and expand it in powers of $t$, where $q=e^t$. The coefficients are polynomials in Casimir eigenvalues, and their degree may grow with the order in $t$ ([Lanina, Sleptsov and Tselousov](https://arxiv.org/abs/2111.11751)). For a link one divides by the quantum dimensions of all its colours. Reddmann asks whether a bounded degree, fixed by the number of crossings, is enough for the whole invariant once the quantum dimension is known. The theorems show that no bound independent of $N$ is enough, already for the Hopf link, and they give the order in $t$ at which the two invariants separate. This concerns quantum topology and the representation theory of quantum groups: which central data determine the coloured invariants of a link. How many Casimirs it takes to tell representations of $U(N)$ apart has also been studied in physics ([Kemp and Ramgoolam](https://arxiv.org/abs/1911.11649)).

Equal power sums in low degrees alone are easy to arrange when $N$ is large. The quantum dimension is a much stronger condition. As a function of $q$ it is equivalent to the multiset of all differences $x_j-x_i$ of the shifted weight. The construction therefore needs pairs of sets that agree in all differences and in their low power sums at once, and a way to see that the Hopf values still differ.

## Notation

A colour is given by its shifted highest weight $x=\lambda+\rho$: strictly increasing rational numbers $x_1<\cdots<x_N$ with integral differences and sum zero. Every finite-dimensional irreducible representation of $\mathfrak{sl}_N$ corresponds to exactly one such tuple. With $q=e^t$ the definitions in [Challenge.lean](Challenge.lean) are

$$
\texttt{quantumDimension}\;x\;t=\prod_{i<j}\frac{\sinh(t(x_j-x_i)/2)}{\sinh(t(j-i)/2)},\qquad
\texttt{hopfValue}\;x\;y\;t=\frac{\det(e^{tx_iy_j})}{\det(e^{t\rho_i\rho_j})}
=\frac{\sum_w \mathrm{sgn}(w)\,q^{(x,wy)}}{\sum_w \mathrm{sgn}(w)\,q^{(\rho,w\rho)}}.
$$

These are Weyl's formula for the quantum dimension and the standard formula for the coloured Hopf link, as in [Lê, equations (1.1), (1.3) and (1.5)](https://arxiv.org/pdf/math/0004099#page=5).

`SeparatesAt k x y` says that $x$ and $y$ are colours with equal power sums $\sum_i x_i^j=\sum_i y_i^j$ for all $j<k$ and equal quantum dimensions for all $t$, and that

$$
\texttt{hopfValue}\;x\;x\;t-\texttt{hopfValue}\;y\;y\;t=c\,t^k+o(t^k)\quad(t\to0)\qquad\text{for some real }c>0.
$$

## The six theorems

| Lean | Statement | Paper |
| --- | --- | --- |
| `separation_of_reflected_sums` | Let $k\ge3$ be odd. Let $A$ be a finite set of integers with $\sum_{a\in A}a^j=0$ for odd $j<k$ and $\sum_{a\in A}a^k\ne0$, and let the integer $b$ exceed every difference of two elements of $A$. Then $\lvert A\rvert\ge k$, and $A+bA$ and $A-bA$, sorted, are colours of $\mathfrak{sl}_N$ with $N=\lvert A\rvert^2$ that separate at $k$. | Theorem 1 |
| `exists_separation_above` | For every $d\ge1$ there are colours of $\mathfrak{sl}_N$, for some $N\le4(\lceil d/2\rceil^2+1)^2$, that separate at some $k>d$. | Theorem 2 |
| `separation_small_rank` | For $d=2,4,6,8$ there are colours of $\mathfrak{sl}_N$ with $N=(d+1)^2$ that separate at $k=d+1$. | Theorem 2 |
| `le_of_powerSum_eq` | Two different colours of $\mathfrak{sl}_N$ with equal power sums in all degrees below $k$ have $N\ge k$. | Remark after Theorem 2 |
| `separation_nine_entries` | The colours $(-15,-14,-12,-9,4,5,11,13,17)$ and $(-16,-15,-9,-7,-3,10,11,13,16)$ of $\mathfrak{sl}_9$ separate at $5$. | Section 5 |
| `no_formula_through_degree` | For every $d$ there is an $N$ such that no function whatsoever computes $\texttt{hopfValue}\;x\;x\;t$ from the power sums of $x$ through degree $d$ and the quantum dimension of $x$ for every colour $x$ of $\mathfrak{sl}_N$, even if for each $x$ it has to be correct only for small $t\ne0$, where how small may depend on $x$. | Conclusion after Theorem 2 |

## What is not formalized

- **Central characters.** By the Harish-Chandra isomorphism (Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category O*, Sections 1.7 to 1.10, and [Etingof, Theorem 14.1](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec14.pdf), for the filtration) and Newton's identities, the central character through degree $d$ determines the power sums $\sum_i x_i^j$ with $j\le d$ and is determined by them. Lean starts from the power sums.
- **Link invariants.** Lean takes the two formulas above as definitions. Their derivation from the quantum group and from a diagram of the Hopf link is in the literature, not here.
- **The constant.** For the pairs of Theorem 1, $c$ is the square of the common dimension of the two representations, times the difference of the squares of the two $k$th power sums, times an explicit constant that depends only on $N$ and $k$. The paper computes the last two factors (Lemma 3 and formula (3)), and the first comes from its next display. The Lean statements say only that $c$ exists and is positive.
- **Other parts of the paper.** The explicit Prouhet–Thue–Morse family, the ten-entry example, the computer search for smaller pairs and the section on quantum Casimirs are not included. The family is in the [earlier archive](https://doi.org/10.5281/zenodo.25527130), for formal series.

Division by zero gives zero in Lean, so both quotients are zero where their denominators vanish. The denominator of the quantum dimension depends only on $N$ and $t$, and its zeros are isolated, so equality for all $t$ still means equality of the quantum dimensions as Laurent polynomials in $q^{1/2}$. The statements about Hopf values concern small $t\ne0$, where the denominator is nonzero by `eventually_weylSum_ne_zero`.

The theorem for a set $A$ has exactly the hypotheses of Theorem 1 of the paper, which are the ones in the table. For $N=0$ and $N=1$ there is only one colour in the sense of the definition, so the existence statements are about $N\ge2$. The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` and no `native_decide`.

## Tests of the definitions

[Consistency.lean](HopfCasimir/Consistency.lean) compares the definitions with known facts. The six theorems do not depend on it.

| Lean | Statement |
| --- | --- |
| `isColour_iff_dominant` | $x$ is a colour if and only if $x-\rho$ is a dominant integral weight |
| `weylSum_eq_sum` | the determinant is the signed sum over the symmetric group in Lê's formulas |
| `hopfValue_comm` | the Hopf value is symmetric in the two colours |
| `hopfValue_weylVector` | if one component has the trivial colour, the value is the quantum dimension of the other colour, as Lê notes after (1.5) |
| `tendsto_quantumDimension`, `tendsto_hopfValue` | as $q\to1$ the quantum dimension tends to Weyl's dimension formula, and the Hopf value with equal colours to its square |
| `hopfValue_two` | for the representations of $\mathfrak{sl}_2$ of dimensions $n$ and $m$ the Hopf value is the quantum integer $[nm]$ |

## How the proof goes

1. **Equal gaps.** Exchanging $c$ and $c'$ in $(a-a')+b(c-c')$ matches the differences of $A+bA$ with those of $A-bA$ ([Sets.lean](HopfCasimir/Sets.lean)). Hence every product over positive gaps agrees, in particular the quantum dimension and the Vandermonde determinant $V$.
2. **Power sums.** The binomial theorem shows that the power sums of the two sets agree below $k$, vanish in odd degrees below $k$, and have different squares in degree $k$.
3. **The determinant near zero.** [Exponential.lean](HopfCasimir/Exponential.lean) replaces each exponential by a Taylor polynomial, expands the determinant by multilinearity and sorts the exponents. Up to the factor $\prod_j j!$ and an error of higher order, $\det(e^{tx_ix_j})$ is $t^{N(N-1)/2}$ times a polynomial whose coefficients are weighted sums of squared alternants of $x$.
4. **The first odd degree.** [Newton.lean](HopfCasimir/Newton.lean), [Alternant.lean](HopfCasimir/Alternant.lean) and [Coefficient.lean](HopfCasimir/Coefficient.lean) divide the alternants by $V$ through the Jacobi–Trudi identity. The coefficient of $t^r$ becomes a polynomial in the power sums of degree at most $r$. If the odd power sums below an odd $k$ vanish, the coefficient of $t^k$ is a positive constant times the square of the $k$th power sum.
5. **The quotient.** [Separation.lean](HopfCasimir/Separation.lean) divides by the determinant at $\rho$, whose leading coefficient is positive, and obtains the limit in `SeparatesAt`.
6. **Power sums determine the numbers.** Power sums in degrees $1$ to $n$ determine $n$ numbers up to order, by Newton's identities ([Powers.lean](HopfCasimir/Powers.lean)). This gives `le_of_powerSum_eq`. Applied to $A$ and $-A$, it shows that a set whose odd power sums vanish through degree $\lvert A\rvert$ is symmetric about zero, so that all its odd power sums vanish. Hence $\lvert A\rvert\ge k$ in Theorem 1.
7. **Small $N$.** Let $r=\lceil d/2\rceil$. By the pigeonhole principle there are two different sets $B$ and $C$ of $r^2+1$ positive integers with equal power sums in degrees $1,3,\ldots,2r-1$ ([Rank.lean](HopfCasimir/Rank.lean)). Take $A=B\cup(-C)$. Since $B\ne C$ this set is not symmetric, so by step 6 some odd power sum of $A$ is nonzero. Theorem 1 applies with the least such degree $k$, and $k>d$. For $d=2,4,6,8$ [Small.lean](HopfCasimir/Small.lean) checks the sets $\{-3,1,2\}$, $\{-8,-7,1,5,9\}$, $\{-51,-33,-24,7,13,38,50\}$ and $\{-99,-75,-69,-16,-13,34,58,82,98\}$ by evaluation. The last two are centred solutions of the Prouhet–Tarry–Escott problem due to Escott and Letac.
8. **Nine entries.** [Nine.lean](HopfCasimir/Nine.lean) compares the two lists of 81 signed differences by evaluation in the kernel, and computes the coefficient of $t^5$ from the seven partitions of five.
9. **No formula.** Given $d$, take two colours that separate at some $k>d$. A function $\Phi$ as in `no_formula_through_degree` would give them the same Hopf value for small $t\ne0$. Then the limit $c$ in `SeparatesAt` would be zero, but it is positive ([Solution.lean](Solution.lean)).

## Sources and earlier work

The question is Reddmann's. The formula for the Hopf link, the Weyl formulas and the Harish-Chandra isomorphism are standard. The normalized determinant is the integral of [Harish-Chandra](https://doi.org/10.2307/2372387) and [Itzykson and Zuber](https://doi.org/10.1063/1.524438) at equal arguments, and its expansion is known. Reflected sums are a known construction of homometric sets and belong to the structure theory of [Rosenblatt and Seymour](https://doi.org/10.1137/0603035). The statement used here is [Averkov and Langfeld, Proposition 1.1](https://arxiv.org/abs/1412.7676). The counting argument is the usual one for the Prouhet–Tarry–Escott problem (see [Wright](https://doi.org/10.4153/CMB-1965-015-7), bound (5)). The solutions of Escott and Letac are listed in [Chen Shuwen’s survey](https://arxiv.org/abs/2506.11429).

Each half of the coincidence was known by itself, and the case $d\le2$ follows from earlier work. [Paget and Wildon](https://arxiv.org/abs/1907.07616) show that the quantum dimension depends exactly on the multiset of differences (Theorem 3.4). They give two colours of $\mathfrak{sl}_6$ with the same quantum dimension (Example 2.16) and, for every $N\ge6$, infinitely many pairs of colours of $\mathfrak{sl}_N$ with the same quantum dimension that are neither equal nor dual (Theorem 1.10 and Proposition 11.3). Equal differences force equal second power sums, so all these pairs agree through degree two. In their pair for $\mathfrak{sl}_6$ the third power sums are $2318/9$ and $2542/9$, so its Hopf values already differ in the coefficient of $t^3$.

[Kemp and Ramgoolam](https://arxiv.org/abs/1911.11649) give pairs of Young diagrams that the first few Casimirs do not separate, and [Ben Geloun and Ramgoolam](https://arxiv.org/abs/2303.12154) estimate how the number needed grows, by a heuristic count. What the paper adds is the combination for $d\ge3$: for each prescribed degree, a pair of colours that matches the central characters through that degree and the whole quantum dimension, together with the exact order at which the Hopf values separate.

Web searches and keyword searches of Hexagon and of the [Palomar registry](https://palomar-registry.org) in December 2026 found no earlier source for this combination. They were not exhaustive, and novelty is not established. The sources are listed one by one in [formalization.yaml](formalization.yaml).

Two earlier formalizations are by the same author. [Left to Solve PR 327414](https://github.com/lefttosolve2/open-math-agents/pull/327414) proves that a ten-entry pair has different determinants at $q=12$ and treats the quantum Casimir of $\mathfrak{sl}_2$. [Version 1.0.0](https://doi.org/10.5281/zenodo.25527130) proves the theorems of the paper for Lean 4.33.1, with a formal power series over the rationals in place of the Hopf value. The present version 2.0.0 states them for the actual functions of $t$ and for all colours, and proves the expansion of the determinant, which version 1.0.0 leaves to the paper. It also adds `no_formula_through_degree`.

## Check the proofs

On Linux with bubblewrap, Python 3 and [elan](https://github.com/leanprover/elan):

```sh
scripts/verify.sh
```

The [script](scripts/verify.sh) runs Comparator with the Lean kernel, NanoDa and con-ron. For a plain build use `lake exe cache get` and `lake build`.

## Who did what

Mohan Kolli took up the question, directed the work and is responsible for this repository. AI systems wrote the proofs and the text. OpenAI Codex developed the extension from one example to every degree and wrote the first version of the paper. It also generated the first version of the modules Newton, Alternant, Coefficient and Separation, and of the lemmas on differences and power sums in Sets. Anthropic's Claude generalized those lemmas to an arbitrary set, revised Separation and generated the other modules, the port to Lean 4.37.1, the proof of the determinant expansion, the statements in `Challenge.lean` and this text.

Separate AI agents compared the statements and this text with the paper and the proofs. No human specialist has reviewed the proofs, the statements or the paper. When the paper was filed on Hexagon on 22 December 2026, its author reported having personally checked no part of it.
