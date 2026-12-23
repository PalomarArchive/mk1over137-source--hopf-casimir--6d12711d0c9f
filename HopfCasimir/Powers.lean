-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

/-!
# Power sums determine a finite family

In characteristic zero, two families of n numbers with equal power sums in
degrees 1 to n are equal up to order. The elementary symmetric functions
agree by Newton's identities, so the monic polynomials with these roots agree.
-/

@[expose] public section

namespace HopfPowers
open Finset MvPolynomial

variable {n : ℕ}

private theorem esymm_eq {x y : Fin n → ℚ}
    (h : ∀ j, 0 < j → j ≤ n → ∑ i, x i ^ j = ∑ i, y i ^ j) {j : ℕ} (hj : j ≤ n) :
    aeval x (esymm (Fin n) ℚ j) = aeval y (esymm (Fin n) ℚ j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp
    have hx := congrArg (aeval x) (mul_esymm_eq_sum (Fin n) ℚ j)
    have hy := congrArg (aeval y) (mul_esymm_eq_sum (Fin n) ℚ j)
    simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at hx hy
    have key : (j : ℚ) * aeval x (esymm (Fin n) ℚ j) = j * aeval y (esymm (Fin n) ℚ j) := by
      rw [hx, hy]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨hs, hl⟩ := mem_filter.mp ha
      have hs' : a.1 + a.2 = j := mem_antidiagonal.mp hs
      rw [ih a.1 hl (by omega)]
      congr 1
      simpa [psum] using h a.2 (by omega) (by omega)
    exact mul_left_cancel₀ (by positivity) key

/-- Equal power sums in degrees 1 to n give equal families up to order. -/
theorem map_eq {x y : Fin n → ℚ}
    (h : ∀ j, 0 < j → j ≤ n → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    (univ : Finset (Fin n)).val.map x = univ.val.map y := by
  have hp : ((univ.val.map x).map fun r => Polynomial.X - Polynomial.C r).prod =
      ((univ.val.map y).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin]
    refine sum_congr rfl fun j hj => ?_
    have := esymm_eq h (Nat.lt_succ_iff.mp (mem_range.mp hj))
    rw [aeval_esymm_eq_multiset_esymm, aeval_esymm_eq_multiset_esymm] at this
    rw [this]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp

/-- A finite set of integers whose odd power sums vanish through its
cardinality is symmetric about zero. -/
theorem symmetric {A : Finset ℤ} (h : ∀ j ≤ A.card, Odd j → ∑ a ∈ A, a ^ j = 0) :
    A.map (Equiv.neg ℤ).toEmbedding = A := by
  let e := A.equivFin.symm
  have sums (j : ℕ) (f : ℤ → ℤ) :
      ∑ i, ((f (e i) : ℤ) : ℚ) ^ j = ((∑ a ∈ A, f a ^ j : ℤ) : ℚ) := by
    push_cast
    rw [e.sum_comp (fun a : A => ((f a : ℤ) : ℚ) ^ j),
      ← sum_coe_sort A (fun a => ((f a : ℤ) : ℚ) ^ j)]
  have hm := map_eq (x := fun i => ((-(e i : ℤ) : ℤ) : ℚ)) (y := fun i => ((e i : ℤ) : ℚ)) (by
    intro j _ hj
    rw [sums j Neg.neg, show ∑ i, ((e i : ℤ) : ℚ) ^ j = _ from sums j id]
    congr 1
    rcases Nat.even_or_odd j with he | ho
    · simp [he.neg_pow]
    · simp [ho.neg_pow, h j hj ho])
  ext z
  have hz := congrArg (fun s => (z : ℚ) ∈ s) hm
  simp only [Multiset.mem_map, mem_val, mem_univ, true_and, Int.cast_inj, eq_iff_iff] at hz
  have mem (w : ℤ) : (∃ i, (e i : ℤ) = w) ↔ w ∈ A :=
    ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hw => ⟨e.symm ⟨w, hw⟩, by simp⟩⟩
  rw [mem] at hz
  rw [← hz]
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.neg_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ((mem a).mpr ha).imp fun i hi => by rw [hi]
  · rintro ⟨i, hi⟩
    exact ⟨e i, (e i).2, hi⟩

end HopfPowers
