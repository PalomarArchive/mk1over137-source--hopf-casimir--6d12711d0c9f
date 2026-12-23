-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

/-!
# Equal quantum dimensions and different Hopf link invariants

This file states the results of the paper *Equal quantum dimensions and different Hopf link
invariants beyond any fixed Casimir degree*, https://hexagonmath.org/2612.05988v1. The proofs are
in `Solution.lean` and the modules it imports.

Colour both components of the zero-framed Hopf link by the same irreducible representation of
`sl_N`. H. Reddmann asked on MathOverflow (question 240231) whether the invariant of a link with
`n` crossings can be recovered from the Casimirs of order at most `2 n` together with the quantum
dimension. The Hopf link has two crossings and was the first linked example. The question leaves
open whether ordinary or quantum Casimirs are meant. The theorems below concern the ordinary ones,
the elements of the centre of `U(sl_N)`. They show that no single cutoff works for this link and
all `N` at once: for every `d` there are two colours of some `sl_N` with the same central
characters through degree `d` and the same quantum dimension, but different invariants.

After division by the quantum dimensions of the colours, the coefficients of a coloured link
invariant in powers of `t` are polynomials in the Casimir eigenvalues of the colours, and their
degree may grow with the order. The theorems show that already for two crossings no bounded degree
carries the whole invariant, uniformly in `N`, and they give the order in `t` at which the two
invariants separate.

## From the paper to these statements

* The paper describes a colour by its shifted highest weight `x = λ + ρ`. `IsColour` is this
  description.
* The central character of the representation through degree `d` consists of the scalars by which
  the elements of filtered degree at most `d` in the centre of `U(sl_N)` act. By the
  Harish-Chandra isomorphism (J. E. Humphreys, *Representations of Semisimple Lie Algebras in the
  BGG Category O*, Sections 1.7 to 1.10; P. Etingof, MIT 18.757, Lecture 14, Theorem 14.1, for the
  filtration) these scalars are the values at `x` of the symmetric polynomials of degree at most
  `d`. By Newton's identities they amount to the power sums `∑ i, x i ^ j` for `j ≤ d`. The
  statements use the power sums.
* The quantum dimension and the invariant of the Hopf link are defined by their standard formulas,
  as functions of a complex number `t` with `q = exp t`. They are equations (1.1), (1.3) and (1.5)
  of T. T. Q. Lê, *Quantum invariants of 3-manifolds: integrality, splitting, and perturbative
  expansion*, https://arxiv.org/abs/math/0004099, for the Lie algebra `sl_N`.

The Harish-Chandra isomorphism and the derivation of the two formulas from the quantum group or
from a link diagram are not formalized. The orientation convention is the one of Lê. Reversing
one component replaces its colour by the dual one, which amounts to replacing `t` by `-t`, so the
order at which two invariants separate does not change.

Division by zero in Lean gives zero. The two quotients therefore have the value zero at the values
of `t` where the denominator vanishes, such as `t = 0` for `N ≥ 2`. The statements about Hopf
values concern small `t ≠ 0`, where the denominator does not vanish. The denominator of the quantum
dimension depends only on `N` and `t`, and its zeros are isolated. So equality of two of these
functions for all `t` means equality of the quantum dimensions as Laurent polynomials in `q^(1/2)`.

For `N = 0` and `N = 1` exactly one tuple satisfies `IsColour`. Then `SeparatesAt` never holds, and
a function `Φ` as in the last theorem exists trivially. The existence statements are therefore
about `N ≥ 2`.
-/

@[expose] public section

namespace HopfCasimir
open Filter Topology

variable {N : ℕ}

/-- A colour of `sl_N`, that is, an isomorphism class of finite-dimensional irreducible
representations. It is given by the coordinates `x = λ + ρ` of its shifted highest weight in the
hyperplane of sum zero, listed in increasing order. These are exactly the strictly increasing
rational tuples with integral differences and sum zero. -/
structure IsColour (x : Fin N → ℚ) : Prop where
  strictMono : StrictMono x
  integral : ∀ i j, ∃ m : ℤ, x j - x i = m
  sum_eq_zero : ∑ i, x i = 0

/-- The Weyl vector `ρ` of `sl_N` in increasing order: `-(N-1)/2, -(N-3)/2, …, (N-1)/2`.
It is the colour of the trivial representation. -/
def weylVector (N : ℕ) (i : Fin N) : ℚ := i - (N - 1) / 2

/-- The quantum dimension of the colour `x` at `q = exp t`, by Weyl's product formula
`∏_{i<j} (q^((x_j - x_i)/2) - q^(-(x_j - x_i)/2)) / (q^((j - i)/2) - q^(-(j - i)/2))`,
which is Lê's equation (1.1) with (1.3) for `sl_N`. -/
noncomputable def quantumDimension (x : Fin N → ℚ) (t : ℂ) : ℂ :=
  ∏ i, ∏ j > i, Complex.sinh (t * (x j - x i) / 2) / Complex.sinh (t * (j - i) / 2)

/-- The alternating Weyl sum `∑_w sgn(w) q^((x, w y))` at `q = exp t`, where `w` runs over the
permutations of the coordinates. It is the determinant of the matrix `(q^(x_i y_j))`. -/
noncomputable def weylSum (x y : Fin N → ℚ) (t : ℂ) : ℂ :=
  (Matrix.of fun i j => Complex.exp (t * (x i * y j))).det

/-- The `sl_N` Reshetikhin–Turaev invariant of the zero-framed Hopf link whose components have
the colours `x` and `y`, at `q = exp t`, by its standard formula
`(∑_w sgn(w) q^((x, w y))) / (∑_w sgn(w) q^((ρ, w ρ)))`, which is Lê's equation (1.5) with (1.3)
for `sl_N`. -/
noncomputable def hopfValue (x y : Fin N → ℚ) (t : ℂ) : ℂ :=
  weylSum x y t / weylSum (weylVector N) (weylVector N) t

/-- The colours `x` and `y` have the same power sums `∑ i, x i ^ j` in every degree `j < k` and
the same quantum dimension as a function of `t`, but different invariants of the Hopf link with
equal colours on its two components. These first differ in degree `k`: as `t → 0`,
`hopfValue x x t - hopfValue y y t = c t^k + o(t^k)` for some real number `c > 0`. -/
structure SeparatesAt (k : ℕ) (x y : Fin N → ℚ) : Prop where
  left : IsColour x
  right : IsColour y
  powerSum_eq : ∀ j < k, ∑ i, x i ^ j = ∑ i, y i ^ j
  quantumDimension_eq : ∀ t : ℂ, quantumDimension x t = quantumDimension y t
  hopfValue_sub : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t : ℂ => (hopfValue x x t - hopfValue y y t) / t ^ k) (𝓝[≠] 0) (𝓝 (c : ℂ))

/-- **Theorem 1 of the paper.** Let `k ≥ 3` be odd, and let `A` be a finite set of integers whose
power sums vanish in every odd degree below `k` but not in degree `k`. Let `b` be an integer
larger than every difference of two elements of `A`. Then `A` has at least `k` elements, and the
sets `A + b A` and `A - b A`, listed in increasing order, are two colours of `sl_N` with
`N = |A|²` that have the same power sums below degree `k` and the same quantum dimension, while
their equal-colour Hopf invariants first differ in the coefficient of `t^k`. -/
theorem separation_of_reflected_sums {A : Finset ℤ} {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hzero : ∀ j < k, Odd j → ∑ a ∈ A, a ^ j = 0) (hne : ∑ a ∈ A, a ^ k ≠ 0)
    {b : ℤ} (hb : ∀ a ∈ A, ∀ c ∈ A, a - c < b) :
    k ≤ A.card ∧ ∃ x y : Fin (A.card ^ 2) → ℚ,
      Set.range x = {(a + b * c : ℚ) | (a ∈ A) (c ∈ A)} ∧
      Set.range y = {(a - b * c : ℚ) | (a ∈ A) (c ∈ A)} ∧
      SeparatesAt k x y := by
  sorry

/-- **Theorem 2 of the paper, for every degree.** For every `d ≥ 1` there are two colours of
`sl_N`, for some `N ≤ 4 (⌈d/2⌉² + 1)²`, that have the same power sums through degree `d` and the
same quantum dimension but different equal-colour Hopf invariants. -/
theorem exists_separation_above {d : ℕ} (hd : 1 ≤ d) :
    ∃ N ≤ 4 * (⌈(d : ℚ) / 2⌉₊ ^ 2 + 1) ^ 2, ∃ k > d, ∃ x y : Fin N → ℚ, SeparatesAt k x y := by
  sorry

/-- **Theorem 2 of the paper, for small degrees.** For `d = 2, 4, 6, 8` one can take
`N = (d + 1)²`. The invariants first differ in degree `k = d + 1`. -/
theorem separation_small_rank :
    (∃ x y : Fin 9 → ℚ, SeparatesAt 3 x y) ∧ (∃ x y : Fin 25 → ℚ, SeparatesAt 5 x y) ∧
    (∃ x y : Fin 49 → ℚ, SeparatesAt 7 x y) ∧ (∃ x y : Fin 81 → ℚ, SeparatesAt 9 x y) := by
  sorry

/-- **`N` must grow.** Two different colours of `sl_N` with the same power sums in every degree
below `k` have `N ≥ k`. So two colours that agree through degree `d` and have different Hopf
invariants need `N ≥ d + 1`, and for fixed `N` the power sums through degree `N` determine the
colour. -/
theorem le_of_powerSum_eq {N k : ℕ} {x y : Fin N → ℚ} (hx : IsColour x) (hy : IsColour y)
    (hne : x ≠ y) (h : ∀ j < k, ∑ i, x i ^ j = ∑ i, y i ^ j) : k ≤ N := by
  sorry

/-- **The pair of colours of `sl_9` in Section 5 of the paper.** These two colours have the same
power sums through degree four and the same quantum dimension, and their equal-colour Hopf
invariants first differ in the coefficient of `t^5`. Degree four is the bound suggested in the
question for a link with two crossings. -/
theorem separation_nine_entries :
    SeparatesAt 5 ![-15, -14, -12, -9, 4, 5, 11, 13, 17]
      ![-16, -15, -9, -7, -3, 10, 11, 13, 16] := by
  sorry

/-- **No cutoff is uniform in `N`.** For every `d` there is an `N` for which no function `Φ`
whatsoever computes the equal-colour Hopf invariant of every colour of `sl_N` from its power sums
through degree `d` and its quantum dimension. This holds even if, for each colour, the value of
`Φ` has to be correct only for small `t ≠ 0`, where how small may depend on the colour. The
function `Φ` may use the whole quantum dimension as a function of `t`. -/
theorem no_formula_through_degree (d : ℕ) :
    ∃ N, ¬ ∃ Φ : (Fin (d + 1) → ℚ) → (ℂ → ℂ) → (ℂ → ℂ), ∀ x : Fin N → ℚ, IsColour x →
      ∀ᶠ t in 𝓝[≠] 0, hopfValue x x t = Φ (fun j => ∑ i, x i ^ (j : ℕ)) (quantumDimension x) t := by
  sorry

end HopfCasimir
