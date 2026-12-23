-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Coefficient

/-!
# Removing one variable in Newton coordinates

In the complete homogeneous series, deleting x corresponds to multiplication
by (1 - x t). We prove the coefficient identity directly by finite sums.
-/

@[expose] public section

namespace HopfNewton

open HopfCoefficient Finset

private theorem newton (p : ℕ → ℚ) (r : ℕ) :
    (∑ j ∈ range r, p (j+1) * complete p (r-1-j)) = r * complete p r := by
  cases r with
  | zero => simp
  | succ r =>
    conv_rhs => arg 2; rw [complete]
    rw [Nat.succ_sub_one, Nat.cast_succ]
    field_simp

theorem remove (p : ℕ → ℚ) (x : ℚ) (r : ℕ) :
    complete (fun j => p j - x^j) (r+1) = complete p (r+1) - x * complete p r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    let q : ℕ → ℚ := fun j => p j - x^j
    have collect (f : ℕ → ℚ) :
        (∑ j ∈ range (r+1), f (j+1) * complete q (r-j)) =
        (∑ j ∈ range (r+1), f (j+1) * complete p (r-j)) -
          x * ∑ j ∈ range r, f (j+1) * complete p (r-1-j) := by
      rw [sum_range_succ, sum_range_succ, Nat.sub_self, complete_zero, complete_zero,
        add_sub_right_comm, mul_sum, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have h : complete q (r-j) = complete p (r-j) - x * complete p (r-1-j) := by
        have h' := ih (r-1-j) (by omega)
        rw [show r-1-j+1 = r-j by omega] at h'
        exact h'
      rw [h]
      ring
    have hp : (∑ j ∈ range (r+1), p (j+1) * complete p (r-j)) =
        (r+1 : ℚ) * complete p (r+1) := by
      simpa only [Nat.succ_sub_one, Nat.cast_succ] using newton p (r+1)
    have hx : (∑ j ∈ range (r+1), x^(j+1) * complete q (r-j)) = x * complete p r := by
      rw [collect (fun i => x^i), sum_range_succ', Nat.sub_zero, pow_one]
      have h : (∑ j ∈ range r, x^(j+1+1) * complete p (r-(j+1))) =
          x * ∑ j ∈ range r, x^(j+1) * complete p (r-1-j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [show r-(j+1) = r-1-j by omega, pow_succ x (j+1)]
        ring
      rw [h]
      ring
    change complete q (r+1) = _
    rw [complete, div_eq_iff (by positivity : (r+1 : ℚ) ≠ 0)]
    have hq (j : ℕ) : q (j+1) = p (j+1) - x^(j+1) := rfl
    simp only [hq, sub_mul, sum_sub_distrib]
    rw [hx, collect p, hp, newton]
    ring

theorem singleton (x : ℚ) (r : ℕ) :
    complete (fun j => x^j) r = x^r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [complete, div_eq_iff (by positivity : (r+1 : ℚ) ≠ 0)]
      have h : (∑ j ∈ range (r+1), x^(j+1) * complete (fun i => x^i) (r-j)) =
          ∑ _ ∈ range (r+1), x^(r+1) := by
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [ih (r-j) (by omega), ← pow_add, show j+1+(r-j) = r+1 by omega]
      rw [h, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, mul_comm]

end HopfNewton
