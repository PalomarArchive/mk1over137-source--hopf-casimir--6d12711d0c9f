-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Separation

/-!
# Two colours of sl_9 that agree through degree four

The tuples `left` and `right` have the same signed differences and the same
power sums through degree four. The seven partitions of five give the
degree-five coefficients of their normalized determinants, which differ by
233280.
-/

@[expose] public section

namespace HopfNine
open Finset HopfSets HopfSeparation HopfCasimir HopfCoefficient

def left : Fin 9 → ℤ := ![-15, -14, -12, -9, 4, 5, 11, 13, 17]

def right : Fin 9 → ℤ := ![-16, -15, -9, -7, -3, 10, 11, 13, 16]

/-- Equal multisets of signed differences give a bijection between the pairs. -/
theorem homometric_of_map {ι : Type} [Fintype ι] {x y : ι → ℤ}
    (h : (univ : Finset (ι × ι)).val.map (fun z : ι × ι => x z.1 - x z.2) =
      (univ : Finset (ι × ι)).val.map fun z : ι × ι => y z.1 - y z.2) : Homometric x y := by
  classical
  have hc (c : ℤ) : Fintype.card {z : ι × ι // x z.1 - x z.2 = c} =
      Fintype.card {z : ι × ι // y z.1 - y z.2 = c} := by
    have := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at this
    simpa [Fintype.card_subtype, Finset.card_def, eq_comm] using this
  refine ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun z => ?_⟩
  exact (Equiv.ofFiberEquiv_map (f := fun z : ι × ι => x z.1 - x z.2)
    (g := fun z : ι × ι => y z.1 - y z.2) (fun c => Fintype.equivOfCardEq (hc c)) z).symm

theorem homometric : Homometric left right := homometric_of_map (by decide +kernel)

/-- A last row of length zero does not change the determinant. -/
theorem det_last {N : ℕ} (p : ℕ → ℚ) (a : Fin (N+1) → ℕ) (h : a (Fin.last N) = 0) :
    (jt p a).det = (jt p fun i => a i.castSucc).det := by
  rw [Matrix.det_succ_row _ (Fin.last N), sum_eq_single_of_mem (Fin.last N) (mem_univ _)]
  · rw [Fin.succAbove_last]
    have he : (jt p a) (Fin.last N) (Fin.last N) = 1 := by simp [jt, entry, h]
    rw [he, Even.neg_one_pow ⟨N, by simp⟩, one_mul, one_mul]
    rfl
  · intro j _ hj
    have hlt : j.val < N := Fin.lt_last_iff_ne_last.mpr hj
    have he : (jt p a) (Fin.last N) j = 0 := by
      simp only [jt, Matrix.of_apply, entry, h, Fin.val_last]
      exact ite_eq_left (by omega)
    rw [he, mul_zero, zero_mul]

private theorem five_rows : ∀ r s t u v : Fin 6, s.val ≤ r → t.val ≤ s → u.val ≤ t →
    v.val ≤ u → r.val + s + t + u + v = 5 → ![r, s, t, u, v, 0, 0, 0, 0] ∈
    ({![5,0,0,0,0,0,0,0,0], ![4,1,0,0,0,0,0,0,0], ![3,2,0,0,0,0,0,0,0],
      ![3,1,1,0,0,0,0,0,0], ![2,2,1,0,0,0,0,0,0], ![2,1,1,1,0,0,0,0,0],
      ![1,1,1,1,1,0,0,0,0]} : Finset (Fin 9 → Fin 6)) := by
  decide +kernel

/-- The partitions of five, padded with zeros to nine rows. -/
theorem shapes_five : shapes 9 5 =
    {![5,0,0,0,0,0,0,0,0], ![4,1,0,0,0,0,0,0,0], ![3,2,0,0,0,0,0,0,0],
     ![3,1,1,0,0,0,0,0,0], ![2,2,1,0,0,0,0,0,0], ![2,1,1,1,0,0,0,0,0],
     ![1,1,1,1,1,0,0,0,0]} := by
  ext a
  constructor
  · intro ha
    obtain ⟨-, hm, hs⟩ := mem_filter.mp ha
    have h0 : (a 1).val ≤ a 0 := hm (by decide)
    have h1 : (a 2).val ≤ a 1 := hm (by decide)
    have h2 : (a 3).val ≤ a 2 := hm (by decide)
    have h3 : (a 4).val ≤ a 3 := hm (by decide)
    have h4 : (a 5).val ≤ a 4 := hm (by decide)
    have h5 : (a 6).val ≤ a 5 := hm (by decide)
    have h6 : (a 7).val ≤ a 6 := hm (by decide)
    have h7 : (a 8).val ≤ a 7 := hm (by decide)
    have hs' : (a 0).val + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 = 5 := by
      have := hs
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at this
      simpa [add_assoc] using this
    have e5 : a 5 = 0 := Fin.ext (show (a 5).val = 0 by omega)
    have e6 : a 6 = 0 := Fin.ext (show (a 6).val = 0 by omega)
    have e7 : a 7 = 0 := Fin.ext (show (a 7).val = 0 by omega)
    have e8 : a 8 = 0 := Fin.ext (show (a 8).val = 0 by omega)
    have he : a = ![a 0, a 1, a 2, a 3, a 4, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> simp [e5, e6, e7, e8]
    have hs5 : (a 0).val + a 1 + a 2 + a 3 + a 4 = 5 := by omega
    rw [he]
    exact five_rows _ _ _ _ _ h0 h1 h2 h3 hs5
  · intro ha
    revert a
    simp only [mem_insert, mem_singleton]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact mem_filter.mpr ⟨mem_univ _, by decide, by decide⟩

/-- With vanishing first power sum, the seven squares in degree five depend
only on the complete functions of degrees two, three and five. -/
theorem coeff_five {p : ℕ → ℚ} (h1 : p 1 = 0) : coeff 9 p 5 =
    (weight (N := 9) (r := 5) ![5,0,0,0,0,0,0,0,0] +
      weight (N := 9) (r := 5) ![4,1,0,0,0,0,0,0,0]) * complete p 5 ^ 2 +
    (weight (N := 9) (r := 5) ![3,2,0,0,0,0,0,0,0] +
      weight (N := 9) (r := 5) ![2,2,1,0,0,0,0,0,0]) * (complete p 2 * complete p 3) ^ 2 +
    weight (N := 9) (r := 5) ![3,1,1,0,0,0,0,0,0] *
      (complete p 5 - complete p 2 * complete p 3) ^ 2 +
    (weight (N := 9) (r := 5) ![2,1,1,1,0,0,0,0,0] +
      weight (N := 9) (r := 5) ![1,1,1,1,1,0,0,0,0]) *
      (complete p 5 - 2 * complete p 2 * complete p 3) ^ 2 := by
  have hc : complete p 1 = 0 := by simp [complete, h1]
  have a1 : (jt p fun i => ((![5,0,0,0,0,0,0,0,0] : Fin 9 → Fin 6) i).val).det =
      complete p 5 := by
    iterate 8 rw [det_last _ _ rfl]
    simp [jt, entry]
  have a2 : (jt p fun i => ((![4,1,0,0,0,0,0,0,0] : Fin 9 → Fin 6) i).val).det =
      -complete p 5 := by
    iterate 7 rw [det_last _ _ rfl]
    simp [jt, entry, Matrix.det_fin_two, hc]
  have a3 : (jt p fun i => ((![3,2,0,0,0,0,0,0,0] : Fin 9 → Fin 6) i).val).det =
      complete p 2 * complete p 3 := by
    iterate 7 rw [det_last _ _ rfl]
    simp [jt, entry, Matrix.det_fin_two, hc, mul_comm]
  have a4 : (jt p fun i => ((![3,1,1,0,0,0,0,0,0] : Fin 9 → Fin 6) i).val).det =
      complete p 5 - complete p 2 * complete p 3 := by
    iterate 6 rw [det_last _ _ rfl]
    simp [jt, entry, Matrix.det_fin_three, hc]
    ring
  have a5 : (jt p fun i => ((![2,2,1,0,0,0,0,0,0] : Fin 9 → Fin 6) i).val).det =
      -(complete p 2 * complete p 3) := by
    iterate 6 rw [det_last _ _ rfl]
    simp [jt, entry, Matrix.det_fin_three, hc]
  have a6 : (jt p fun i => ((![2,1,1,1,0,0,0,0,0] : Fin 9 → Fin 6) i).val).det =
      -(complete p 5 - 2 * complete p 2 * complete p 3) := by
    iterate 5 rw [det_last _ _ rfl]
    simp [jt, entry, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hc]
    ring
  have a7 : (jt p fun i => ((![1,1,1,1,1,0,0,0,0] : Fin 9 → Fin 6) i).val).det =
      complete p 5 - 2 * complete p 2 * complete p 3 := by
    iterate 4 rw [det_last _ _ rfl]
    simp [jt, entry, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hc]
    ring
  rw [coeff, shapes_five]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton, a1, a2, a3, a4, a5, a6, a7]
  ring

/-- The degree-five coefficient for nine entries with sum zero. -/
theorem numerator_five {x : Fin 9 → ℤ} (hx : Function.Injective x) (h1 : moment x 1 = 0) :
    numerator x 5 = 43 / 8008000 * (moment x 5 : ℚ) ^ 2 -
      79 / 14414400 * (moment x 2 * moment x 3 * moment x 5 : ℚ) +
      439 / 103783680 * (moment x 2 * moment x 3 : ℚ) ^ 2 := by
  have h2 : complete (fun j => (moment x j : ℚ)) 2 = moment x 2 / 2 := by
    simp [complete, sum_range_succ, h1]
    ring
  have h3 : complete (fun j => (moment x j : ℚ)) 3 = moment x 3 / 3 := by
    simp [complete, sum_range_succ, h1]
    ring
  have h5 : complete (fun j => (moment x j : ℚ)) 5 =
      moment x 5 / 5 + moment x 2 * moment x 3 / 6 := by
    simp [complete, sum_range_succ, h1]
    ring
  rw [numerator_eq hx, coeff_five (by simp [h1]), h2, h3, h5]
  simp [weight, Fin.prod_univ_succ, Nat.factorial]
  ring

theorem left_mono : StrictMono left := by decide

theorem right_mono : StrictMono right := by decide

theorem moments : ∀ j < 5, moment left j = moment right j := by decide

/-- The numerators first differ in degree five, by 233280. -/
theorem gap : numerator left 5 - numerator right 5 = 233280 := by
  rw [numerator_five left_mono.injective (by decide),
    numerator_five right_mono.injective (by decide),
    show moment left 2 = 1266 by decide, show moment left 3 = 54 by decide,
    show moment left 5 = 351270 by decide, show moment right 2 = 1266 by decide,
    show moment right 3 = 54 by decide, show moment right 5 = -203130 by decide]
  norm_num

/-- For sl_9, agreement through degree four and equal quantum dimensions
do not determine the Hopf value. -/
theorem separates : SeparatesAt 5 (fun i => (left i : ℚ)) (fun i => (right i : ℚ)) := by
  refine separates_of_numerator left_mono right_mono (by decide) homometric
    moments ⟨fun j hj => ?_, ?_⟩
  · rw [numerator_eq left_mono.injective, numerator_eq right_mono.injective]
    exact coeff_congr 9 fun i _ hi => by rw [moments i (by omega)]
  · have := gap
    linarith

end HopfNine
