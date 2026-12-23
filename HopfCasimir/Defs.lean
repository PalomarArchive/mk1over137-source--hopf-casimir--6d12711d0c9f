-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

/-!
# Colours, quantum dimensions and Hopf values

The definitions used in the statements. `Challenge.lean` repeats them word for
word, and Comparator checks that the two copies agree.
-/

@[expose] public section

namespace HopfCasimir
open Filter Topology

-- BEGIN DEFINITIONS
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
-- END DEFINITIONS

end HopfCasimir
