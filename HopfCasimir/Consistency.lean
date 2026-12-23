-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Separation

/-!
# Consistency of the definitions

These facts are not used in the main proofs. They compare the definitions with
the usual descriptions: a colour is a dominant integral weight shifted by the
Weyl vector, the Hopf value is symmetric in its two colours, giving one
component the trivial colour leaves the quantum dimension of the other, the
limits as q → 1 are the Weyl dimension and its square, and for sl_2 the
Hopf value is the quantum integer [n m].
-/

public section

namespace HopfCasimir
open Finset Filter Topology

variable {N : ℕ}

/-- The Weyl vector is the colour of the trivial representation. -/
theorem isColour_weylVector (N : ℕ) : IsColour (weylVector N) where
  strictMono i j h := by
    have : (i.val : ℚ) < j.val := by exact_mod_cast h
    simp only [weylVector]
    linarith
  integral i j := ⟨(j.val : ℤ) - i.val, by simp [weylVector]⟩
  sum_eq_zero := by
    simp only [weylVector, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℚ)) N]
    have h := congrArg (Nat.cast : ℕ → ℚ) (sum_range_id_mul_two N)
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · push_cast [Nat.cast_sub hN] at h
      linarith

/-- A tuple is a colour if and only if `x - ρ` is a dominant integral weight: its entries weakly
increase by integers and have sum zero. -/
theorem isColour_iff_dominant (x : Fin N → ℚ) : IsColour x ↔
    (∀ i j, i ≤ j → ∃ m : ℕ, (x j - weylVector N j) - (x i - weylVector N i) = m) ∧
      ∑ i, (x i - weylVector N i) = 0 := by
  rw [sum_sub_distrib, (isColour_weylVector N).sum_eq_zero, sub_zero]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, h.sum_eq_zero⟩
    have hgap (n : ℕ) : ∀ i j : Fin N, i.val + n = j.val → (n : ℚ) ≤ x j - x i := by
      induction n with
      | zero => intro i j e; simp [Fin.ext (show i.val = j.val by omega)]
      | succ n ih =>
        intro i j e
        let l : Fin N := ⟨i.val + n, by omega⟩
        have h1 := ih i l rfl
        obtain ⟨m, hm⟩ := h.integral l j
        have h2 : x l < x j := h.strictMono (Fin.lt_def.mpr (by simp only [l]; omega))
        have h3 : (0 : ℚ) < m := by rw [← hm]; linarith
        have h4 : (1 : ℚ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m from by exact_mod_cast h3)
        push_cast
        linarith
    obtain ⟨m, hm⟩ := h.integral i j
    have hij' : i.val ≤ j.val := hij
    have h1 := hgap (j.val - i.val) i j (by omega)
    rw [hm, Nat.cast_sub hij'] at h1
    have h2 : (0 : ℤ) ≤ m - (j.val - i.val) := by
      have : ((j.val : ℤ) - i.val : ℚ) ≤ m := by exact_mod_cast h1
      have : ((j.val : ℤ) - i.val) ≤ m := by exact_mod_cast this
      omega
    refine ⟨(m - (j.val - i.val)).toNat, ?_⟩
    have h3 : (((m - (j.val - i.val)).toNat : ℤ) : ℚ) = ((m - (j.val - i.val) : ℤ) : ℚ) := by
      rw [Int.toNat_of_nonneg h2]
    rw [Int.cast_natCast] at h3
    rw [h3]
    push_cast [weylVector]
    linarith
  · rintro ⟨h, hs⟩
    refine ⟨fun i j hij => ?_, fun i j => ?_, hs⟩
    · obtain ⟨m, hm⟩ := h i j hij.le
      have h1 : (i.val : ℚ) < j.val := by exact_mod_cast hij
      have h2 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      simp only [weylVector] at hm
      linarith
    · rcases le_total i j with hij | hij
      · obtain ⟨m, hm⟩ := h i j hij
        refine ⟨m + (j.val - i.val), ?_⟩
        simp only [weylVector] at hm
        push_cast
        linarith
      · obtain ⟨m, hm⟩ := h j i hij
        refine ⟨-m + (j.val - i.val), ?_⟩
        simp only [weylVector] at hm
        push_cast
        linarith

theorem weylSum_eq_sum (x y : Fin N → ℚ) (t : ℂ) :
    weylSum x y t = ∑ w : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign w : ℤ) : ℂ) * Complex.exp (t * ((∑ i, x i * y (w i) : ℚ) : ℂ)) := by
  rw [weylSum, ← Matrix.det_transpose, Matrix.det_apply']
  refine sum_congr rfl fun w _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [← Complex.exp_sum, ← mul_sum]
  push_cast
  rfl

/-- The invariant of the Hopf link is symmetric in the two colours. -/
theorem hopfValue_comm (x y : Fin N → ℚ) (t : ℂ) : hopfValue x y t = hopfValue y x t := by
  rw [hopfValue, hopfValue]
  congr 1
  rw [weylSum, weylSum, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [mul_comm]

private theorem sum_pairs (x : Fin N → ℂ) :
    ∑ i, ∑ j > i, (x j + x i) = ((N : ℂ) - 1) * ∑ i, x i := by
  have h1 : ∑ i, ∑ j > i, x j = ∑ j : Fin N, (j.val : ℂ) * x j := by
    rw [sum_comm' (t' := univ) (s' := fun j => Iio j) (by simp)]
    simp
  have h2 : ∑ i, ∑ _j > i, x i = ∑ i : Fin N, ((N : ℂ) - 1 - i.val) * x i := by
    refine sum_congr rfl fun i _ => ?_
    have : 1 + i.val ≤ N := by omega
    rw [sum_const, Fin.card_Ioi, nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub this]
    push_cast
    ring
  simp only [sum_add_distrib]
  rw [h1, h2, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Weyl's denominator formula at the Weyl vector. -/
theorem weylSum_weylVector {x : Fin N → ℚ} (hx : ∑ i, x i = 0) (t : ℂ) :
    weylSum x (weylVector N) t = ∏ i, ∏ j > i, (2 * Complex.sinh (t * (x j - x i) / 2)) := by
  have hx' : ∑ i, (x i : ℂ) = 0 := by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) hx
  have hm : (Matrix.of fun i j : Fin N => Complex.exp (t * (x i * weylVector N j))) =
      Matrix.of fun i j => Complex.exp (-(t * ((N : ℂ) - 1) / 2) * x i) *
        Matrix.vandermonde (fun i => Complex.exp (t * x i)) i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast [weylVector]
    ring
  rw [weylSum, hm, Matrix.det_mul_column, ← Complex.exp_sum, ← mul_sum, hx', mul_zero,
    Complex.exp_zero, one_mul, Matrix.det_vandermonde]
  have hp (i j : Fin N) : Complex.exp (t * x j) - Complex.exp (t * x i) =
      2 * Complex.sinh (t * (x j - x i) / 2) * Complex.exp (t / 2 * (x j + x i)) := by
    rw [Complex.two_sinh, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  simp only [hp, prod_mul_distrib]
  rw [show (∏ i, ∏ j > i, Complex.exp (t / 2 * ((x j : ℂ) + x i))) = 1 by
    simp only [← Complex.exp_sum, ← mul_sum]
    rw [sum_pairs fun i => (x i : ℂ), hx', mul_zero, mul_zero, Complex.exp_zero], mul_one]

/-- If one component carries the trivial colour, the Hopf value is the quantum dimension of
the other colour, as for the unknot. -/
theorem hopfValue_weylVector {x : Fin N → ℚ} (hx : IsColour x) (t : ℂ) :
    hopfValue x (weylVector N) t = quantumDimension x t := by
  rw [hopfValue, weylSum_weylVector hx.sum_eq_zero,
    weylSum_weylVector (isColour_weylVector N).sum_eq_zero, quantumDimension]
  simp only [← prod_div_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [mul_div_mul_left _ _ two_ne_zero]
  congr 3
  push_cast [weylVector]
  ring

/-- The denominator of the Hopf value does not vanish at small t ≠ 0. -/
theorem eventually_weylSum_ne_zero (N : ℕ) :
    ∀ᶠ t in 𝓝[≠] 0, weylSum (weylVector N) (weylVector N) t ≠ 0 := by
  have h0 : (HopfAlternant.slice (weylVector N) 0 : ℂ) ≠ 0 := by
    exact_mod_cast (HopfSeparation.slice_zero_pos (HopfSeparation.weylVector_injective N)).ne'
  filter_upwards [(HopfExponential.reduced_tendsto (weylVector N)).eventually_ne h0] with t ht h
  have h : HopfExponential.expDet (weylVector N) t = 0 := h
  exact ht (by rw [HopfExponential.reduced, h, mul_zero, zero_div])

private theorem tendsto_sinh (a : ℂ) :
    Tendsto (fun t : ℂ => Complex.sinh (t * a / 2) / t) (𝓝[≠] 0) (𝓝 (a / 2)) := by
  have h : HasDerivAt (fun t : ℂ => Complex.sinh (t * a / 2)) (a / 2) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t * a / 2) (a / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const a).div_const 2
    simpa using h1.csinh
  have := h.tendsto_slope_zero
  simpa [div_eq_inv_mul] using this

/-- As q → 1 the quantum dimension tends to the dimension of the representation, by Weyl's
formula. -/
theorem tendsto_quantumDimension (x : Fin N → ℚ) :
    Tendsto (quantumDimension x) (𝓝[≠] 0) (𝓝 ((∏ i, ∏ j > i, (x j - x i) / (j - i) : ℚ) : ℂ)) := by
  push_cast
  refine tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j hj => ?_
  have hij : ((j.val : ℂ) - i.val) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (Fin.lt_def.mp (mem_Ioi.mp hj)).ne'
  have h := (tendsto_sinh ((x j : ℂ) - x i)).div (tendsto_sinh ((j.val : ℂ) - i.val))
    (div_ne_zero hij two_ne_zero)
  rw [div_div_div_cancel_right₀ two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [Pi.div_apply, div_div_div_cancel_right₀ ht]

/-- As q → 1 the Hopf value with equal colours tends to the square of the dimension. -/
theorem tendsto_hopfValue (x : Fin N → ℚ) :
    Tendsto (hopfValue x x) (𝓝[≠] 0)
      (𝓝 (((∏ i, ∏ j > i, (x j - x i) / (j - i) : ℚ) : ℂ) ^ 2)) := by
  have hd (y : Fin N → ℚ) : HopfAlternant.slice y 0 = (∏ i, ∏ j > i, (y j - y i)) ^ 2 := by
    rw [HopfAlternant.slice_eq, HopfCoefficient.coeff_zero, one_mul, HopfAlternant.alt_zero,
      Matrix.det_vandermonde]
  have h0 := HopfSeparation.slice_zero_pos (HopfSeparation.weylVector_injective N)
  have h := (HopfExponential.reduced_tendsto x).div
    (HopfExponential.reduced_tendsto (weylVector N)) (by exact_mod_cast h0.ne')
  have he : (HopfAlternant.slice x 0 : ℂ) / (HopfAlternant.slice (weylVector N) 0 : ℂ) =
      ((∏ i, ∏ j > i, (x j - x i) / (j - i) : ℚ) : ℂ) ^ 2 := by
    rw [hd, hd]
    simp only [prod_div_distrib]
    push_cast [weylVector]
    simp only [sub_sub_sub_cancel_right, div_pow]
  rw [← he]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Pi.div_apply, HopfSeparation.hopfValue_eq x ht]

/-- For `sl_2` the colour of the n-dimensional representation is `(-n/2, n/2)`, and the Hopf
value of the colours of dimensions n and m is the quantum integer [n m]. -/
theorem hopfValue_two (n m : ℕ) (t : ℂ) :
    hopfValue ![-(n : ℚ) / 2, n / 2] ![-(m : ℚ) / 2, m / 2] t =
      Complex.sinh (t * (n * m) / 2) / Complex.sinh (t / 2) := by
  have h (a b : ℚ) : weylSum ![-a / 2, a / 2] ![-b / 2, b / 2] t =
      2 * Complex.sinh (t * (a * b) / 2) := by
    rw [weylSum, Matrix.det_fin_two, Complex.two_sinh]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 2 <;> ring
  have hr : weylVector 2 = ![-1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [weylVector]
  rw [hopfValue, hr, h, h, mul_div_mul_left _ _ two_ne_zero]
  norm_num

end HopfCasimir
