-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

/-!
# Coefficients in power-sum coordinates

The coefficients are weighted sums of squared Jacobi–Trudi determinants. They
are defined by Newton's recurrence for a sequence p that stands for the power
sums. `Alternant.lean` relates them to squared alternants, and
`Exponential.lean` relates those to the determinant of exponentials.
-/

@[expose] public section

namespace HopfCoefficient

open Finset
noncomputable section

/-- Complete homogeneous functions, in power-sum coordinates. -/
def complete (p : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => (∑ j ∈ range (r + 1), p (j + 1) * complete p (r - j)) / (r + 1 : ℚ)
termination_by r => r
decreasing_by omega

@[simp] theorem complete_zero (p : ℕ → ℚ) : complete p 0 = 1 := by rw [complete]

theorem complete_congr {p q : ℕ → ℚ} {r : ℕ} (h : ∀ j, 0 < j → j ≤ r → p j = q j) :
    complete p r = complete q r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [complete, complete]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [h (j + 1) (by omega) (by omega),
        ih (r-j) (by omega) (fun i hi _ => h i hi (by omega))]

/-- At the first potentially nonzero odd index, Newton's recurrence
has just one surviving term. This also covers a zero at that index. -/
theorem complete_odd {p : ℕ → ℚ} {k : ℕ} (hk : Odd k)
    (hp : ∀ j < k, Odd j → p j = 0) : complete p k = p k / k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp at hk
    | succ r =>
      rw [complete, sum_eq_single_of_mem r (mem_range.mpr (by omega))]
      · simp
      intro j hj hne
      have hj' := mem_range.mp hj
      rcases Nat.even_or_odd (j+1) with he | ho
      · have hodd : Odd (r - j) := by
          rw [show r - j = (r + 1) - (j+1) by omega]
          exact (Nat.odd_sub (by omega)).mpr (iff_of_true hk he)
        rw [ih (r-j) (by omega) hodd (fun i hi => hp i (by omega)),
            hp (r-j) (by omega) hodd, zero_div, mul_zero]
      · rw [hp (j+1) (by omega) ho, zero_mul]

def entry (p : ℕ → ℚ) (z : ℤ) : ℚ := if z < 0 then 0 else complete p z.toNat

def spike (k j : ℕ) : ℚ := if j = k then 1 else 0

private theorem complete_spike {k : ℕ} (hk : 0 < k) : complete (spike k) k = 1 / k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [complete, sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · simp [spike]
  intro j _ hj
  simp [spike, hj]

variable {N : ℕ}

private theorem product_of_negative {d : Fin N → ℤ} (h : ∃ i, d i < 0) (p : ℕ → ℚ) :
    ∏ i, entry p (d i) = 0 := by
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [entry, hi])

/-- A determinant monomial of odd total weight either vanishes, or has
one index k with all other indices zero. -/
theorem product_odd (d : Fin N → ℤ) {k : ℕ} (hs : ∑ i, d i = k)
    (hk : Odd k) {p : ℕ → ℚ} (hp : ∀ j < k, Odd j → p j = 0) :
    ∏ i, entry p (d i) = p k * ∏ i, entry (spike k) (d i) := by
  classical
  have hu : ∀ j < k, Odd j → spike k j = 0 := fun j hj _ => ite_eq_right (by omega)
  by_cases hneg : ∃ i, d i < 0
  · rw [product_of_negative hneg, product_of_negative hneg, mul_zero]
  push Not at hneg
  by_cases htop : ∃ i, (k : ℤ) ≤ d i
  · obtain ⟨i, hi⟩ := htop
    have hu' := single_le_sum (s := univ) (f := d) (fun j _ => hneg j) (mem_univ i)
    have hdi : d i = k := by omega
    have rest : ∑ j ∈ univ.erase i, d j = 0 := by
      have he := sum_erase_add (univ : Finset (Fin N)) d (mem_univ i)
      omega
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hneg j)).mp rest
    have hprod (q : ℕ → ℚ) : ∏ j, entry q (d j) = complete q k := by
      rw [prod_eq_single_of_mem i (mem_univ i), hdi]
      · simp [entry]
      intro j hj hji
      simp [hz j (mem_erase.mpr ⟨hji,hj⟩), entry]
    rw [hprod, hprod, complete_odd hk hp, complete_spike hk.pos]
    simp [div_eq_mul_inv]
  push Not at htop
  have oddIndex : ∃ i, Odd (d i) := by
    by_contra! h
    have e : Even (∑ i, d i) := even_sum d fun i _ => by simpa using h i
    rw [hs, Int.even_natCast] at e
    exact Nat.not_even_iff_odd.mpr hk e
  obtain ⟨i, hi⟩ := oddIndex
  have hi' : Odd (d i).toNat := by
    rw [← Int.odd_natCast, Int.toNat_of_nonneg (hneg i)]
    exact hi
  have hz (q : ℕ → ℚ) (hq : ∀ j < k, Odd j → q j = 0) : ∏ j, entry q (d j) = 0 := by
    apply prod_eq_zero (mem_univ i)
    have lt : (d i).toNat < k := by have := htop i; have := hneg i; omega
    simp [entry, not_lt.mpr (hneg i), complete_odd hi' (fun j hj => hq j (by omega)),
          hq _ lt hi']
  rw [hz p hp, hz _ hu, mul_zero]

def jt (p : ℕ → ℚ) (a : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => entry p (↑(a i) + (j.val : ℤ) - i.val)

theorem degree (a : Fin N → ℕ) (s : Equiv.Perm (Fin N)) :
    (∑ i, ((a (s i) : ℤ) + i.val - (s i).val)) = ↑(∑ i, a i) := by
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp s (fun i => (a i : ℤ)),
      Equiv.sum_comp s (fun i => (i.val : ℤ))]
  simp

theorem det_odd {a : Fin N → ℕ} {k : ℕ} (ha : ∑ i, a i = k)
    (hk : Odd k) {p : ℕ → ℚ} (hp : ∀ j < k, Odd j → p j = 0) :
    (jt p a).det = p k * (jt (spike k) a).det := by
  rw [Matrix.det_apply', Matrix.det_apply', mul_sum]
  apply sum_congr rfl
  intro s _
  have h := degree a s
  rw [ha] at h
  simp only [jt, Matrix.of_apply, product_odd _ h hk hp]
  ring

theorem det_congr {p q : ℕ → ℚ} {a : Fin N → ℕ} {r : ℕ}
    (ha : ∑ i, a i ≤ r) (hp : ∀ j, 0 < j → j ≤ r → p j = q j) :
    (jt p a).det = (jt q a).det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply sum_congr rfl
  intro s _
  congr 1
  let d (i : Fin N) : ℤ := (a (s i) : ℤ) + i.val - (s i).val
  change (∏ i, entry p (d i)) = ∏ i, entry q (d i)
  by_cases hneg : ∃ i, d i < 0
  · rw [product_of_negative hneg, product_of_negative hneg]
  push Not at hneg
  apply prod_congr rfl
  intro i _
  have hle := single_le_sum (s := univ) (f := d) (fun j _ => hneg j) (mem_univ i)
  have hs : (∑ i, d i) ≤ (r : ℤ) := (degree a s).le.trans (by exact_mod_cast ha)
  have hd := hneg i
  simp only [entry, ite_eq_right (not_lt.mpr hd)]
  exact complete_congr (fun j hj _ => hp j hj (by omega))

/-- Partitions of r padded with zeros to N rows. -/
def shapes (N r : ℕ) : Finset (Fin N → Fin (r + 1)) :=
  univ.filter fun a => Antitone a ∧ ∑ i, (a i).val = r

def weight {r : ℕ} (a : Fin N → Fin (r + 1)) : ℚ :=
  ∏ i, (Nat.factorial (N - 1 - i.val) : ℚ) /
    (Nat.factorial (N - 1 - i.val + (a i).val) : ℚ)

theorem weight_pos {r : ℕ} (a : Fin N → Fin (r + 1)) : 0 < weight a := by
  apply prod_pos
  intro i _
  exact div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

/-- The degree r coefficient computed by the finite sum of Schur squares. -/
def coeff (N : ℕ) (p : ℕ → ℚ) (r : ℕ) : ℚ :=
  ∑ a ∈ shapes N r, weight a * (jt p fun i => (a i).val).det ^ 2

theorem coeff_congr (N : ℕ) {r : ℕ} {p q : ℕ → ℚ} (h : ∀ j, 0 < j → j ≤ r → p j = q j) :
    coeff N p r = coeff N q r := by
  apply sum_congr rfl
  intro a ha
  have hs := (mem_filter.mp ha).2.2
  rw [det_congr (a := fun i => (a i).val) hs.le h]

theorem factor (N : ℕ) {k : ℕ} (hk : Odd k) {p : ℕ → ℚ}
    (hp : ∀ j < k, Odd j → p j = 0) :
    coeff N p k = coeff N (spike k) k * p k ^ 2 := by
  unfold coeff
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  have hs := (mem_filter.mp ha).2.2
  rw [det_odd (a := fun i => (a i).val) hs hk hp]
  ring

def oneRow (N k : ℕ) (i : Fin N) : Fin (k+1) :=
  if i.val = 0 then ⟨k, by omega⟩ else 0

theorem row_mem (hN : 0 < N) (k : ℕ) : oneRow N k ∈ shapes N k := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j.val = 0
    · have hi : i.val = 0 := by omega
      simp [oneRow, hi, hj]
    · simp [oneRow, hj]
  · rw [sum_eq_single_of_mem (⟨0,hN⟩ : Fin N) (mem_univ _)]
    · simp [oneRow]
    intro j _ hj
    have hn : j.val ≠ 0 := by intro h; exact hj (Fin.ext h)
    simp [oneRow, hn]

theorem row_det (hN : 0 < N) (k : ℕ) (p : ℕ → ℚ) :
    (jt p fun i => (oneRow N k i).val).det = complete p k := by
  have ht : (jt p fun i => (oneRow N k i).val).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hn : i.val ≠ 0 := by omega
    simp [jt, entry, oneRow, hn, hij]
  rw [Matrix.det_of_isUpperTriangular ht, prod_eq_single_of_mem (⟨0,hN⟩ : Fin N) (mem_univ _)]
  · simp [jt, entry, oneRow]
  intro j _ hj
  have hn : j.val ≠ 0 := by intro h; exact hj (Fin.ext h)
  simp [jt, entry, oneRow, hn]

@[simp] theorem coeff_zero (N : ℕ) (p : ℕ → ℚ) : coeff N p 0 = 1 := by
  by_cases hN : 0 < N
  case neg =>
    have : N = 0 := by omega
    subst N
    simp [coeff, shapes, weight, Matrix.det_isEmpty, Antitone]
  unfold coeff
  rw [sum_eq_single_of_mem _ (row_mem hN 0), row_det hN]
  · have hw : weight (oneRow N 0) = 1 := by
      apply prod_eq_one
      intro i _
      have hi : (oneRow N 0 i).val = 0 := by omega
      simp only [hi, add_zero]
      apply div_self
      positivity
    rw [hw, complete_zero, one_pow, one_mul]
  intro a _ ha
  exact (ha (by funext i; apply Fin.ext; omega)).elim

theorem constant_positive (hN : 0 < N) (k : ℕ) :
    0 < coeff N (spike k) k := by
  by_cases hk : 0 < k
  case neg =>
    have : k = 0 := by omega
    simp [this]
  apply sum_pos'
  · intro a _
    exact mul_nonneg (weight_pos a).le (sq_nonneg _)
  refine ⟨oneRow N k, row_mem hN k, mul_pos (weight_pos _) ?_⟩
  rw [row_det hN, complete_spike hk]
  positivity

theorem separation (hN : 0 < N) {k : ℕ} (hk : Odd k) {p q : ℕ → ℚ}
    (he : ∀ j, 0 < j → j < k → p j = q j) (hz : ∀ j < k, Odd j → p j = 0)
    (hlt : q k ^ 2 < p k ^ 2) :
    (∀ j < k, coeff N p j = coeff N q j) ∧ coeff N q k < coeff N p k := by
  refine ⟨fun j hj => coeff_congr N (fun i hi _ => he i hi (by omega)), ?_⟩
  have hz' : ∀ j < k, Odd j → q j = 0 :=
    fun j hj ho => (he j ho.pos hj).symm.trans (hz j hj ho)
  rw [factor N hk hz, factor N hk hz']
  exact mul_lt_mul_of_pos_left hlt (constant_positive hN k)

end
end HopfCoefficient
