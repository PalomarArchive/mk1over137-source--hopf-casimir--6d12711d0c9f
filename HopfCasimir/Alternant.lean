-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Newton

/-!
# The Jacobi–Trudi quotient for the actual power matrices

Peel all variables except one out of the complete functions. The resulting
column operation has the same determinant for every offset sequence. Evaluate
it at zero offset to recover the ordinary alternant. The identity
`jacobi_trudi` needs no division and no distinct coordinates. Only
`normalized_eq`, which divides by the squared Vandermonde determinant, assumes
that they are distinct.
-/

@[expose] public section
namespace HopfAlternant
open HopfCoefficient Finset
noncomputable section

private theorem peel (p : ℕ → ℚ) (x : ℚ) (r : ℤ) :
    entry (fun j => p j - x^j) r = entry p r - x * entry p (r-1) := by
  by_cases h : r < 0
  · have h' : r-1 < 0 := by omega
    simp [entry, h, h']
  by_cases h0 : r = 0
  · simp [h0, entry]
  have h' : ¬ r - 1 < 0 := by omega
  simp only [entry, ite_eq_right h, ite_eq_right h']
  have e : r.toNat = (r-1).toNat + 1 := by omega
  rw [e, HopfNewton.remove]

/-- Truncated convolution after one further linear factor. -/
private theorem step (p : ℕ → ℚ) (x : ℚ) (m : ℕ) (c : ℕ → ℚ) :
    ∃ b : ℕ → ℚ, ∀ r : ℤ,
      (∑ j ∈ range m, entry (fun t => p t - x^t) (r - j) * c j) =
       ∑ j ∈ range (m+1), entry p (r - j) * b j := by
  let u (j : ℕ) := if j < m then c j else 0
  let v (j : ℕ) := if j = 0 then 0 else x * c (j-1)
  refine ⟨fun j => u j - v j, fun r => ?_⟩
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_range_succ, sum_range_succ' (fun j => entry p (r - j) * v j)]
  simp only [show u m = 0 by simp [u], show v 0 = 0 by simp [v], mul_zero, add_zero,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hu : u j = c j := ite_eq_left (mem_range.mp hj)
  have hv : v (j+1) = x*c j := by simp [v]
  rw [peel, hu, hv, Nat.cast_add, Nat.cast_one, ← sub_sub]
  ring

variable {N : ℕ}

def powers (x : Fin N → ℚ) (j : ℕ) := ∑ i, x i ^ j

private theorem column_aux (x : Fin N → ℚ) (l : Fin N) (s : Finset (Fin N)) :
    ∃ c : ℕ → ℚ, ∀ r : ℕ, x l ^ r =
      ∑ j ∈ range (s.card + 1),
        entry (fun t => x l ^ t + ∑ i ∈ s, x i ^ t) ((r : ℤ) - j) * c j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun r => ?_⟩
    simp [entry, HopfNewton.singleton]
  | @insert a s ha ih =>
    obtain ⟨c,hc⟩ := ih
    let p (t : ℕ) := x l ^ t + ∑ i ∈ insert a s, x i ^ t
    have hp : (fun t => p t - x a ^ t) = (fun t => x l ^ t + ∑ i ∈ s, x i ^ t) := by
      funext t
      simp only [p, sum_insert ha]
      ring
    obtain ⟨b,hb⟩ := step p (x a) (s.card+1) c
    rw [hp] at hb
    refine ⟨b, fun r => ?_⟩
    rw [card_insert_of_notMem ha]
    exact (hc r).trans (hb r)

private theorem column (x : Fin N → ℚ) (l : Fin N) :
    ∃ c : Fin N → ℚ, ∀ r : ℕ,
      x l ^ r = ∑ j : Fin N, entry (powers x) ((r : ℤ) - j.val) * c j := by
  obtain ⟨c,hc⟩ := column_aux x l (univ.erase l)
  have hp : (fun t => x l ^ t + ∑ i ∈ univ.erase l, x i ^ t) = powers x := by
    funext t
    exact (add_comm _ _).trans (sum_erase_add univ (fun i => x i ^ t) (mem_univ l))
  have hn : (univ.erase l).card + 1 = N := by
    rw [card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
    have := l.isLt
    omega
  rw [hp, hn] at hc
  refine ⟨fun i => c i.val, fun r => ?_⟩
  exact (hc r).trans (Fin.sum_univ_eq_sum_range
    (fun j => entry (powers x) ((r : ℤ) - j) * c j) N).symm

/-- Rows correspond to descending exponents N−1−i+aᵢ, columns to nodes. -/
def alt (x : Fin N → ℚ) (a : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i l => x l ^ (a i + i.rev.val)

theorem factorization (x : Fin N → ℚ) :
    ∃ R : Matrix (Fin N) (Fin N) ℚ, ∀ a, alt x a = jt (powers x) a * R := by
  choose c hc using column x
  refine ⟨Matrix.of fun j l => c l j.rev, fun a => ?_⟩
  ext i l
  rw [alt, Matrix.of_apply, hc, Matrix.mul_apply, ← Equiv.sum_comp
    (Fin.revPerm (n := N)) (fun j : Fin N =>
      entry (powers x) (↑(a i + i.rev.val) - j.val) * c l j)]
  apply sum_congr rfl
  intro j _
  have he : ((↑(a i + i.rev.val) : ℤ) - j.rev.val) = ↑(a i) + (j.val : ℤ) - i.val := by
    simp only [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, he, jt, Matrix.of_apply]

theorem base (p : ℕ → ℚ) : (jt p (fun _ : Fin N => 0)).det = 1 := by
  have ht : (jt p (fun _ : Fin N => 0)).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [jt, entry, h]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [jt, entry]

theorem jacobi_trudi (x : Fin N → ℚ) (a : Fin N → ℕ) :
    (alt x a).det = (jt (powers x) a).det * (alt x (fun _ => 0)).det := by
  obtain ⟨R,hR⟩ := factorization x
  rw [hR a, hR (fun _ => 0), Matrix.det_mul, Matrix.det_mul, base, one_mul]

/-- Finite sum of squared power determinants in the Cauchy–Binet expansion. -/
def slice (x : Fin N → ℚ) (r : ℕ) : ℚ :=
  ∑ a ∈ shapes N r, weight a * (alt x fun i => (a i).val).det ^ 2

theorem slice_eq (x : Fin N → ℚ) (r : ℕ) :
    slice x r = coeff N (powers x) r * (alt x (fun _ => 0)).det ^ 2 := by
  unfold slice coeff
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [jacobi_trudi x (fun i => (a i).val), mul_pow, mul_assoc]

theorem alt_zero (x : Fin N → ℚ) :
    (alt x (fun _ => 0)).det ^ 2 = (Matrix.vandermonde x).det ^ 2 := by
  have h : alt x (fun _ => 0) =
      (Matrix.vandermonde x).transpose.submatrix (Fin.revPerm (n := N)) id := by
    ext i j
    simp [alt, Matrix.vandermonde_apply]
  rw [h, Matrix.det_permute, Matrix.det_transpose, mul_pow]
  have hs : ((↑(Equiv.Perm.sign (Fin.revPerm (n := N))) : ℤ) : ℚ) ^ 2 = 1 := by
    have h := Int.units_sq (Equiv.Perm.sign (Fin.revPerm (n := N)))
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, h]
    norm_num
  rw [hs, one_mul]

def normalizedSlice (x : Fin N → ℚ) (r : ℕ) :=
  slice x r / (Matrix.vandermonde x).det ^ 2

theorem normalized_eq {x : Fin N → ℚ} (hx : Function.Injective x) :
    normalizedSlice x = coeff N (powers x) := by
  funext r
  unfold normalizedSlice
  rw [slice_eq, alt_zero]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hx))

end
end HopfAlternant
