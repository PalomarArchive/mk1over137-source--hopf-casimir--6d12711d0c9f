-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Alternant

/-!
# The determinant of exponentials near zero

For rational nodes y the determinant of the matrix exp(t yᵢ yⱼ) is expanded at
t = 0. Truncate every exponential, expand the determinant by multilinearity and
collect the exponent sequences. A sequence with a repeated entry contributes
nothing. The others are permutations of strictly decreasing sequences.
Subtracting the smallest possible exponents N-1, ..., 1, 0 leaves the weakly
decreasing shapes used in `HopfCoefficient`. The sum over the permutations is
a second determinant, so every shape contributes a square. This is the
Cauchy–Binet formula with the terms already sorted by degree.
-/

@[expose] public section

namespace HopfExponential
open Finset HopfCoefficient HopfAlternant Filter Topology Asymptotics
noncomputable section

variable {N : ℕ}

/-- The determinant with entries exp(t yᵢ yⱼ). -/
def expDet (y : Fin N → ℚ) (t : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin N => Complex.exp (t * ((y i : ℂ) * (y j : ℂ)))).det

/-- The same determinant with every exponential cut off at degree M. -/
def truncDet (y : Fin N → ℚ) (M : ℕ) (t : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin N =>
    ∑ m ∈ range M, (t * ((y i : ℂ) * (y j : ℂ))) ^ m / (m.factorial : ℂ)).det

/-- The order of vanishing at zero, N(N-1)/2, as a sum of the smallest exponents. -/
def order (N : ℕ) : ℕ := ∑ i : Fin N, i.rev.val

/-- The contribution of one sequence of exponents. -/
def term (y : Fin N → ℚ) (p : Fin N → ℕ) : ℚ :=
  (∏ i, y i ^ p i / ((p i).factorial : ℚ)) * (Matrix.of fun i j : Fin N => y j ^ p i).det

theorem prod_sub_isBigO {ι : Type} [DecidableEq ι] (s : Finset ι) {l : Filter ℂ} {f g : ι → ℂ → ℂ}
    {h : ℂ → ℂ} (hfg : ∀ i, (fun t => f i t - g i t) =O[l] h)
    (hf : ∀ i, f i =O[l] fun _ => (1 : ℂ)) (hg : ∀ i, g i =O[l] fun _ => (1 : ℂ)) :
    (fun t => ∏ i ∈ s, f i t - ∏ i ∈ s, g i t) =O[l] h := by
  have hprod : ∀ s : Finset ι, (fun t => ∏ i ∈ s, g i t) =O[l] fun _ => (1 : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isBigO_refl (fun _ : ℂ => (1 : ℂ)) l
    | insert a s ha ih =>
      simp only [prod_insert ha]
      simpa using (hg a).mul ih
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero _ _
  | insert a s ha ih =>
    simp only [prod_insert ha]
    have h1 : (fun t => f a t * (∏ i ∈ s, f i t - ∏ i ∈ s, g i t)) =O[l] h := by
      simpa using (hf a).mul ih
    have h2 : (fun t => (f a t - g a t) * ∏ i ∈ s, g i t) =O[l] h := by
      simpa using (hfg a).mul (hprod s)
    refine (h1.add h2).congr_left fun t => ?_
    ring

theorem det_sub_isBigO {l : Filter ℂ} {f g : Fin N → Fin N → ℂ → ℂ} {h : ℂ → ℂ}
    (hfg : ∀ i j, (fun t => f i j t - g i j t) =O[l] h)
    (hf : ∀ i j, f i j =O[l] fun _ => (1 : ℂ)) (hg : ∀ i j, g i j =O[l] fun _ => (1 : ℂ)) :
    (fun t => (Matrix.of fun i j => f i j t).det - (Matrix.of fun i j => g i j t).det) =O[l] h := by
  simp only [Matrix.det_apply', Matrix.of_apply, ← sum_sub_distrib, ← mul_sub]
  exact IsBigO.fun_sum fun σ _ => (prod_sub_isBigO univ (fun i => hfg (σ i) i)
    (fun i => hf (σ i) i) (fun i => hg (σ i) i)).const_mul_left _

theorem expDet_sub_truncDet (y : Fin N → ℚ) (M : ℕ) :
    (fun t => expDet y t - truncDet y M t) =O[𝓝 0] fun t => t ^ M := by
  have hlim (c : ℂ) : Tendsto (fun t : ℂ => t * c) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_mul_const c).tendsto 0
  refine det_sub_isBigO (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
  · refine ((Complex.exp_sub_sum_range_isBigO_pow M).comp_tendsto (hlim _)).trans ?_
    refine IsBigO.of_bound (‖((y i : ℂ) * (y j : ℂ)) ^ M‖) (Eventually.of_forall fun t => ?_)
    rw [Function.comp_apply, mul_pow, norm_mul, mul_comm]
  · exact ((Complex.continuous_exp.comp (continuous_mul_const _)).tendsto 0).isBigO_one ℂ
  · have hc : Continuous fun t : ℂ =>
        ∑ m ∈ range M, (t * ((y i : ℂ) * (y j : ℂ))) ^ m / (m.factorial : ℂ) := by fun_prop
    exact (hc.tendsto 0).isBigO_one ℂ

theorem truncDet_eq (y : Fin N → ℚ) (M : ℕ) (t : ℂ) :
    truncDet y M t =
      ∑ p ∈ Fintype.piFinset fun _ : Fin N => range M, t ^ (∑ i, p i) * (term y p : ℂ) := by
  have hrow : (Matrix.of fun i j : Fin N =>
      ∑ m ∈ range M, (t * ((y i : ℂ) * (y j : ℂ))) ^ m / (m.factorial : ℂ)) =
      fun i => ∑ m ∈ range M, (t ^ m * ((y i : ℂ) ^ m / (m.factorial : ℂ))) •
        fun j => (y j : ℂ) ^ m := by
    funext i j
    simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [truncDet, hrow]
  change Matrix.detRowAlternating.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum_finset]
  refine sum_congr rfl fun p _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc]
  congr 1
  rw [term]
  push_cast
  congr 1
  change Matrix.det _ = _
  congr 1
  ext i j
  simp

/-- A repeated exponent gives two equal rows. -/
theorem term_eq_zero (y : Fin N → ℚ) {p : Fin N → ℕ} (hp : ¬ Function.Injective p) :
    term y p = 0 := by
  simp only [Function.Injective, not_forall] at hp
  obtain ⟨i, j, hij, hne⟩ := hp
  rw [term, Matrix.det_zero_of_row_eq hne (by funext l; simp [hij]), mul_zero]

/-- Exponents of the shape a, permuted by σ. -/
def exponents {r : ℕ} (z : (Fin N → Fin (r + 1)) × Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  (z.1 (z.2 i)).val + (z.2 i).rev.val

theorem strictAnti_shape {r : ℕ} {a : Fin N → Fin (r + 1)} (ha : Antitone a) :
    StrictAnti fun i : Fin N => (a i).val + i.rev.val := by
  intro i j hij
  have h1 : (a j).val ≤ (a i).val := ha hij.le
  have h2 : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
  dsimp only
  omega

/-- A strictly decreasing sequence of natural numbers dominates the smallest one. -/
theorem rev_le {q : Fin N → ℕ} (hq : StrictAnti q) (i : Fin N) : i.rev.val ≤ q i := by
  have hs : StrictMono fun i : Fin N => q i.rev := fun i j h => hq (Fin.rev_lt_rev.mpr h)
  have h : ∀ n (hn : n < N), n ≤ q (Fin.rev ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := @hs ⟨n, by omega⟩ ⟨n + 1, hn⟩ (Fin.mk_lt_mk.mpr n.lt_succ_self)
      dsimp only at h2
      omega
  have h1 := h i.rev.val i.rev.isLt
  rwa [Fin.eta, Fin.rev_rev] at h1

/-- A strictly decreasing sequence drops by at least one in every step. -/
theorem add_le_of_strictAnti {q : Fin N → ℕ} (hq : StrictAnti q) {i j : Fin N} (hij : i ≤ j) :
    q j + (j.val - i.val) ≤ q i := by
  have h : ∀ n (hn : n < N), i.val ≤ n → q ⟨n, hn⟩ + (n - i.val) ≤ q i := by
    intro n
    induction n with
    | zero =>
      intro hn hi
      have : i = ⟨0, hn⟩ := Fin.ext (by simpa using hi)
      simp [this]
    | succ n ih =>
      intro hn hi
      rcases Nat.lt_or_ge n i.val with h | h
      · have : i = ⟨n + 1, hn⟩ := Fin.ext (by dsimp only; omega)
        simp [this]
      · have h1 := ih (by omega) h
        have h2 := @hq ⟨n, by omega⟩ ⟨n + 1, hn⟩ (Fin.mk_lt_mk.mpr n.lt_succ_self)
        omega
  exact h j.val j.isLt hij

/-- Every injective sequence is a permutation of a strictly decreasing one. -/
theorem exists_sort {p : Fin N → ℕ} (hp : Function.Injective p) :
    ∃ σ : Equiv.Perm (Fin N), StrictAnti (p ∘ σ) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort p), fun i j hij => ?_⟩
  exact ((Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Tuple.sort p).injective))
    (Fin.rev_lt_rev.mpr hij)

theorem order_le {p : Fin N → ℕ} (hp : Function.Injective p) : order N ≤ ∑ i, p i := by
  obtain ⟨σ, hσ⟩ := exists_sort hp
  rw [← Equiv.sum_comp σ p]
  exact sum_le_sum fun i _ => rev_le hσ i

/-- Summing over all permutations of one shape produces a square. -/
theorem sum_perm (y : Fin N → ℚ) {r : ℕ} (a : Fin N → Fin (r + 1)) :
    (∏ i : Fin N, (i.rev.val.factorial : ℚ)) * ∑ σ : Equiv.Perm (Fin N), term y (exponents (a, σ)) =
      weight a * (alt y fun i => (a i).val).det ^ 2 := by
  have hdet (σ : Equiv.Perm (Fin N)) :
      (Matrix.of fun i j : Fin N => y j ^ exponents (a, σ) i).det =
        ((Equiv.Perm.sign σ : ℤ) : ℚ) * (alt y fun i => (a i).val).det := by
    rw [← Matrix.det_permute]
    rfl
  have hfac (σ : Equiv.Perm (Fin N)) :
      (∏ i, y i ^ exponents (a, σ) i / ((exponents (a, σ) i).factorial : ℚ)) =
        (∏ i, y i ^ exponents (a, σ) i) / ∏ i, (((a i).val + i.rev.val).factorial : ℚ) := by
    rw [prod_div_distrib]
    congr 1
    exact Equiv.prod_comp σ fun i => (((a i).val + i.rev.val).factorial : ℚ)
  have hw : weight a = (∏ i : Fin N, (i.rev.val.factorial : ℚ)) /
      ∏ i, (((a i).val + i.rev.val).factorial : ℚ) := by
    rw [weight, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h : N - 1 - i.val = i.rev.val := by rw [Fin.val_rev]; omega
    rw [h, add_comm]
  simp only [term, hdet, hfac]
  rw [hw, sq, Matrix.det_apply' (alt y fun i => (a i).val), sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [alt, Matrix.of_apply, exponents]
  ring

/-- The part of the expansion of degree N(N-1)/2 + r. -/
theorem sum_degree (y : Fin N → ℚ) {r M : ℕ} (hM : order N + r < M) :
    (∏ i : Fin N, (i.rev.val.factorial : ℚ)) *
      ∑ p ∈ (Fintype.piFinset fun _ : Fin N => range M) with ∑ i, p i = order N + r, term y p =
        slice y r := by
  classical
  have key : ∑ p ∈ (Fintype.piFinset fun _ : Fin N => range M) with ∑ i, p i = order N + r,
      term y p =
        ∑ z ∈ shapes N r ×ˢ (univ : Finset (Equiv.Perm (Fin N))), term y (exponents z) := by
    rw [← sum_filter_of_ne (p := Function.Injective)
      (fun p _ hp => by_contra fun h => hp (term_eq_zero y h))]
    symm
    refine sum_bij (fun z _ => exponents z) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨a, σ⟩ hz
      obtain ⟨-, ha, hs⟩ := mem_filter.mp (mem_product.mp hz).1
      have hsum : ∑ i, exponents (a, σ) i = order N + r := by
        have := Equiv.sum_comp σ fun i => (a i).val + i.rev.val
        simp only [exponents]
        rw [this, sum_add_distrib, hs, order, add_comm]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsum⟩, ?_⟩
      · have := single_le_sum (f := exponents (a, σ)) (fun _ _ => Nat.zero_le _) (mem_univ i)
        exact mem_range.mpr (by omega)
      · exact (strictAnti_shape ha).injective.comp σ.injective
    · rintro ⟨a, σ⟩ hz ⟨b, τ⟩ hz' h
      obtain ⟨-, ha, -⟩ := mem_filter.mp (mem_product.mp hz).1
      obtain ⟨-, hb, -⟩ := mem_filter.mp (mem_product.mp hz').1
      have h' : (fun i : Fin N => (a i).val + i.rev.val) ∘ σ =
          (fun i : Fin N => (b i).val + i.rev.val) ∘ τ := h
      have hr : Set.range (fun i : Fin N => (a i).val + i.rev.val) =
          Set.range (fun i : Fin N => (b i).val + i.rev.val) := by
        rw [← σ.surjective.range_comp, h', τ.surjective.range_comp]
      have hab : (fun i : Fin N => (a i).val + i.rev.val) =
          fun i : Fin N => (b i).val + i.rev.val :=
        ((strictAnti_shape ha).range_inj_of_wellFoundedGT (strictAnti_shape hb)).mp hr
      have hab' : a = b := by
        funext i
        have := congrFun hab i
        exact Fin.ext (by omega)
      subst hab'
      refine Prod.ext rfl (Equiv.ext fun i => ?_)
      exact (strictAnti_shape ha).injective (congrFun h' i)
    · intro p hp
      obtain ⟨hp, hinj⟩ := mem_filter.mp hp
      obtain ⟨-, hs⟩ := mem_filter.mp hp
      obtain ⟨σ, hσ⟩ := exists_sort hinj
      have hle := rev_le hσ
      have hs' : ∑ i, (p (σ i) - i.rev.val) = r := by
        have h1 : ∑ i, (p (σ i) - i.rev.val) + ∑ i : Fin N, i.rev.val = ∑ i, p (σ i) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
        rw [Equiv.sum_comp σ p, hs, order] at h1
        omega
      have hlt (i : Fin N) : p (σ i) - i.rev.val < r + 1 := by
        have := single_le_sum (f := fun i => p (σ i) - i.rev.val) (fun _ _ => Nat.zero_le _)
          (mem_univ i)
        omega
      refine ⟨(fun i => ⟨p (σ i) - i.rev.val, hlt i⟩, σ⁻¹), mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, ?_, hs'⟩, mem_univ _⟩, ?_⟩
      · intro i j hij
        have h1 := add_le_of_strictAnti hσ hij
        have h2 : j.rev.val + (j.val - i.val) = i.rev.val := by
          have : i.val ≤ j.val := hij
          rw [Fin.val_rev, Fin.val_rev]
          omega
        rw [Fin.mk_le_mk]
        dsimp only [Function.comp_apply] at h1
        omega
      · funext i
        have h1 := hle (σ⁻¹ i)
        have h2 : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
        dsimp only [exponents, Function.comp_apply] at h1 ⊢
        rw [h2] at h1 ⊢
        omega
  rw [key, sum_product, mul_sum, HopfAlternant.slice]
  exact sum_congr rfl fun a _ => sum_perm y a

/-- Up to the factor `∏ j!`, the determinant is `t^(N(N-1)/2)` times the series of squared
alternants, through any given degree. -/
theorem expansion (y : Fin N → ℚ) (k : ℕ) :
    (fun t : ℂ => ((∏ i : Fin N, (i.rev.val.factorial : ℚ) : ℚ) : ℂ) * expDet y t -
      t ^ order N * ∑ r ∈ range (k + 1), (HopfAlternant.slice y r : ℂ) * t ^ r)
      =O[𝓝 0] fun t => t ^ (order N + (k + 1)) := by
  classical
  set C : ℚ := ∏ i : Fin N, (i.rev.val.factorial : ℚ) with hC
  let M := order N + (k + 1)
  let P := Fintype.piFinset fun _ : Fin N => range M
  let f (t : ℂ) (p : Fin N → ℕ) : ℂ := t ^ (∑ i, p i) * (term y p : ℂ)
  have low (t : ℂ) : (C : ℂ) * ∑ p ∈ P with ∑ i, p i ∈ range M, f t p =
      t ^ order N * ∑ r ∈ range (k + 1), (HopfAlternant.slice y r : ℂ) * t ^ r := by
    rw [← sum_fiberwise_eq_sum_filter P (range M) (fun p => ∑ i, p i) (f t),
      sum_range_add _ (order N) (k + 1), sum_eq_zero, zero_add, mul_sum, mul_sum]
    · refine sum_congr rfl fun r hr => ?_
      have hr' := mem_range.mp hr
      rw [← sum_degree y (r := r) (M := M) (by omega), ← hC]
      push_cast
      rw [sum_congr rfl (g := fun p => t ^ (order N + r) * (term y p : ℂ))
        (fun p hp => by dsimp only [f]; rw [(mem_filter.mp hp).2]), ← mul_sum, pow_add]
      ring
    · intro s hs
      refine sum_eq_zero fun p hp => ?_
      dsimp only [f]
      rw [term_eq_zero y, Rat.cast_zero, mul_zero]
      intro hinj
      have h1 := order_le hinj
      have h2 := (mem_filter.mp hp).2
      have h3 := mem_range.mp hs
      omega
  have high : (fun t : ℂ => ∑ p ∈ P with ∑ i, p i ∉ range M, f t p) =O[𝓝 0] fun t => t ^ M := by
    refine IsBigO.fun_sum fun p hp => ?_
    have h : M ≤ ∑ i, p i := by simpa using (mem_filter.mp hp).2
    refine IsBigO.of_bound ‖(term y p : ℂ)‖ ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with t ht
    have ht : ‖t‖ ≤ 1 := by simpa using ht
    dsimp only [f]
    rw [norm_mul, mul_comm, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg t) ht h) (norm_nonneg _)
  have h := ((expDet_sub_truncDet y M).const_mul_left (C : ℂ)).add (high.const_mul_left (C : ℂ))
  refine h.congr_left fun t => ?_
  rw [← low t, truncDet_eq, ← sum_filter_add_sum_filter_not P fun p => ∑ i, p i ∈ range M]
  ring

/-- The determinant after removing its zero at t = 0. -/
def reduced (y : Fin N → ℚ) (t : ℂ) : ℂ :=
  ((∏ i : Fin N, (i.rev.val.factorial : ℚ) : ℚ) : ℂ) * expDet y t / t ^ order N

theorem reduced_expansion (y : Fin N → ℚ) (k : ℕ) :
    Tendsto (fun t : ℂ => (reduced y t -
      ∑ r ∈ range (k + 1), (HopfAlternant.slice y r : ℂ) * t ^ r) / t ^ k) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : (fun t : ℂ => (reduced y t -
      ∑ r ∈ range (k + 1), (HopfAlternant.slice y r : ℂ) * t ^ r) / t ^ k)
      =O[𝓝[≠] 0] fun t => t := by
    have h := ((expansion y k).mono nhdsWithin_le_nhds).mul
      (isBigO_refl (fun t : ℂ => (t ^ order N * t ^ k)⁻¹) (𝓝[≠] 0))
    refine (h.congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      rw [reduced]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      field_simp
      ring
  exact h1.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem reduced_tendsto (y : Fin N → ℚ) :
    Tendsto (reduced y) (𝓝[≠] 0) (𝓝 (HopfAlternant.slice y 0 : ℂ)) := by
  have h := (reduced_expansion y 0).add_const (HopfAlternant.slice y 0 : ℂ)
  simpa using h

/-- Two determinants whose expansions agree below degree k. -/
theorem reduced_sub_tendsto {y z : Fin N → ℚ} {k : ℕ}
    (h : ∀ r < k, HopfAlternant.slice y r = HopfAlternant.slice z r) :
    Tendsto (fun t : ℂ => (reduced y t - reduced z t) / t ^ k) (𝓝[≠] 0)
      (𝓝 (((HopfAlternant.slice y k - HopfAlternant.slice z k : ℚ)) : ℂ)) := by
  have h1 := ((reduced_expansion y k).sub (reduced_expansion z k)).add_const
    (((HopfAlternant.slice y k - HopfAlternant.slice z k : ℚ)) : ℂ)
  rw [sub_zero, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  have hs : ∑ r ∈ range k, (HopfAlternant.slice y r : ℂ) * t ^ r =
      ∑ r ∈ range k, (HopfAlternant.slice z r : ℂ) * t ^ r :=
    sum_congr rfl fun r hr => by rw [h r (mem_range.mp hr)]
  rw [sum_range_succ, sum_range_succ, hs]
  push_cast
  field_simp
  ring

end
end HopfExponential
