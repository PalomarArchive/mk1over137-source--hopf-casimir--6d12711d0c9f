-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Defs
public import HopfCasimir.Exponential
public import HopfCasimir.Sets

/-!
# First separation of the Hopf values

The Hopf value is a quotient of two determinants of exponentials. After the
common zero at t = 0 is removed, the numerators of two homometric colours have
the same factor V(x)² and differ first where the sums of squared Schur
polynomials differ. The denominator tends to a positive number.
-/

@[expose] public section

noncomputable section
namespace HopfSeparation
open HopfSets HopfCasimir HopfExponential Filter Topology

variable {N : ℕ}

/-- Coefficients of the normalized determinant: sums of squared Schur polynomials. -/
def numerator (x : Fin N → ℤ) : ℕ → ℚ :=
  HopfAlternant.normalizedSlice (fun i => (x i : ℚ))

theorem cast_injective {x : Fin N → ℤ} (hx : Function.Injective x) :
    Function.Injective (fun i => (x i : ℚ)) :=
  Int.cast_injective.comp hx

theorem numerator_eq {x : Fin N → ℤ} (hx : Function.Injective x) :
    numerator x = HopfCoefficient.coeff N (fun j => (moment x j : ℚ)) := by
  rw [numerator, HopfAlternant.normalized_eq (cast_injective hx)]
  congr 1
  funext j
  simp [HopfAlternant.powers, moment]

theorem weylVector_injective (N : ℕ) : Function.Injective (weylVector N) := by
  intro i j h
  apply Fin.ext
  unfold weylVector at h
  exact_mod_cast sub_left_inj.mp h

theorem slice_eq_numerator {x : Fin N → ℤ} (hx : Function.Injective x) (r : ℕ) :
    HopfAlternant.slice (fun i => (x i : ℚ)) r =
      numerator x r * (Matrix.vandermonde fun i => (x i : ℚ)).det ^ 2 :=
  (div_mul_cancel₀ _ (pow_ne_zero 2
    (Matrix.det_vandermonde_ne_zero_iff.mpr (cast_injective hx)))).symm

theorem slice_zero_pos {y : Fin N → ℚ} (hy : Function.Injective y) :
    0 < HopfAlternant.slice y 0 := by
  rw [HopfAlternant.slice_eq, HopfCoefficient.coeff_zero, one_mul, HopfAlternant.alt_zero]
  exact sq_pos_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hy)

/-- The Hopf value is the quotient of the two reduced determinants. -/
theorem hopfValue_eq (x : Fin N → ℚ) {t : ℂ} (ht : t ≠ 0) :
    hopfValue x x t = reduced x t / reduced (weylVector N) t := by
  have hC : ((∏ i : Fin N, (i.rev.val.factorial : ℚ) : ℚ) : ℂ) ≠ 0 := by
    rw [Rat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
  change expDet x t / expDet (weylVector N) t = _
  rw [reduced, reduced, div_div_div_cancel_right₀ (pow_ne_zero _ ht),
    mul_div_mul_left _ _ hC]

/-- Sorted integers with sum zero are a colour. -/
theorem isColour_cast {x : Fin N → ℤ} (hx : StrictMono x) (hs : ∑ i, x i = 0) :
    IsColour (fun i => (x i : ℚ)) :=
  ⟨fun _ _ h => by exact_mod_cast hx h, fun i j => ⟨x j - x i, by push_cast; rfl⟩,
    by exact_mod_cast hs⟩

/-- The coefficients in degrees zero and one are the smallest possible for a
tuple with sum zero, so a larger one occurs only in higher degree. -/
private theorem numerator_degree {k : ℕ} {x y : Fin N → ℤ} (hx : StrictMono x)
    (hy : StrictMono y) (hs : ∑ i, x i = 0) (h : numerator y k < numerator x k) : 1 < k := by
  by_contra! hk
  rw [numerator_eq hx.injective, numerator_eq hy.injective] at h
  have hnonneg (p : ℕ → ℚ) (r : ℕ) : 0 ≤ HopfCoefficient.coeff N p r :=
    Finset.sum_nonneg fun a _ => mul_nonneg (HopfCoefficient.weight_pos a).le (sq_nonneg _)
  interval_cases k
  · simp at h
  · rw [HopfCoefficient.factor N odd_one (p := fun j => (moment x j : ℚ))
      (fun j hj ho => absurd ho.pos (by omega))] at h
    have h1 : moment x 1 = 0 := by simpa [moment] using hs
    rw [h1, Int.cast_zero, zero_pow two_ne_zero, mul_zero] at h
    exact h.not_ge (hnonneg _ _)

theorem quantumDimension_eq {x y : Fin N → ℤ} (hg : Homometric x y) (hx : StrictMono x)
    (hy : StrictMono y) (t : ℂ) :
    quantumDimension (fun i => (x i : ℚ)) t = quantumDimension (fun i => (y i : ℚ)) t := by
  unfold quantumDimension
  simp only [Finset.prod_div_distrib]
  congr 1
  simpa using hg.prod_eq hx hy fun d => Complex.sinh (t * (d : ℂ) / 2)

/-- Homometric tuples separate in degree k once their numerators do. -/
theorem separates_of_numerator {k : ℕ} {x y : Fin N → ℤ}
    (hx : StrictMono x) (hy : StrictMono y) (hs : ∑ i, x i = 0) (hg : Homometric x y)
    (he : ∀ j < k, moment x j = moment y j)
    (sep : (∀ j < k, numerator x j = numerator y j) ∧ numerator y k < numerator x k) :
    SeparatesAt k (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) := by
  have hk : 1 < k := numerator_degree hx hy hs sep.2
  have h1 : ∑ i, y i = 0 := by simpa [moment, hs] using (he 1 hk).symm
  have hv : (Matrix.vandermonde fun i => (x i : ℚ)).det =
      (Matrix.vandermonde fun i => (y i : ℚ)).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
    simpa using hg.prod_eq hx hy fun d => (d : ℚ)
  have hV := sq_pos_of_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr (cast_injective hx.injective))
  have hlow : ∀ r < k, HopfAlternant.slice (fun i => (x i : ℚ)) r =
      HopfAlternant.slice (fun i => (y i : ℚ)) r := fun r hr => by
    rw [slice_eq_numerator hx.injective, slice_eq_numerator hy.injective, sep.1 r hr, hv]
  have hgap : 0 < HopfAlternant.slice (fun i => (x i : ℚ)) k -
      HopfAlternant.slice (fun i => (y i : ℚ)) k := by
    rw [slice_eq_numerator hx.injective, slice_eq_numerator hy.injective, ← hv, ← sub_mul]
    exact mul_pos (sub_pos.mpr sep.2) hV
  have hrho := slice_zero_pos (weylVector_injective N)
  refine ⟨isColour_cast hx hs, isColour_cast hy h1,
    fun j hj => by exact_mod_cast he j hj, quantumDimension_eq hg hx hy,
    (((HopfAlternant.slice (fun i => (x i : ℚ)) k -
      HopfAlternant.slice (fun i => (y i : ℚ)) k) / HopfAlternant.slice (weylVector N) 0 : ℚ) : ℝ),
    by exact_mod_cast div_pos hgap hrho, ?_⟩
  have h := (reduced_sub_tendsto hlow).div (reduced_tendsto (weylVector N))
    (by exact_mod_cast hrho.ne')
  have hc : (((((HopfAlternant.slice (fun i => (x i : ℚ)) k -
      HopfAlternant.slice (fun i => (y i : ℚ)) k) /
        HopfAlternant.slice (weylVector N) 0 : ℚ) : ℝ)) : ℂ) =
      ((HopfAlternant.slice (fun i => (x i : ℚ)) k -
        HopfAlternant.slice (fun i => (y i : ℚ)) k : ℚ) : ℂ) /
        (HopfAlternant.slice (weylVector N) 0 : ℂ) := by
    push_cast
    rfl
  rw [hc]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [Pi.div_apply, hopfValue_eq _ ht, hopfValue_eq _ ht, ← sub_div, div_right_comm]

/-- The reflected sums of a set of integers whose odd power sums vanish below
an odd k ≥ 3, but not at k. The set has at least k elements. -/
theorem set_separation {A : Finset ℤ} {k : ℕ} (hN : A.card ^ 2 = N) (hk : 3 ≤ k) (ho : Odd k)
    (hz : ∀ j < k, Odd j → ∑ a ∈ A, a ^ j = 0) (ht : ∑ a ∈ A, a ^ k ≠ 0)
    {b : ℤ} (hb : ∀ a ∈ A, ∀ c ∈ A, a - c < b) :
    k ≤ A.card ∧ ∃ x y : Fin N → ℤ,
      Set.range x = Set.range (tuple A b) ∧ Set.range y = Set.range (tuple A (-b)) ∧
      SeparatesAt k (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) := by
  refine ⟨degree_le_card hz ho ht, ?_⟩
  obtain ⟨x, y, hx, hy, hrx, hry, hg, he, ho', hl⟩ := sorted_sums hN hz ho ht hb
  have hn : 0 < N := by
    rw [← hN]
    have := degree_le_card hz ho ht
    exact pow_pos (by omega) 2
  refine ⟨x, y, hrx, hry, separates_of_numerator hx hy
    (by simpa [moment] using ho' 1 (by omega) odd_one) hg he ?_⟩
  rw [numerator_eq hx.injective, numerator_eq hy.injective]
  apply HopfCoefficient.separation hn ho
  · intro j _ hj
    exact_mod_cast he j hj
  · intro j hj hj'
    exact_mod_cast ho' j hj hj'
  · exact_mod_cast hl

end HopfSeparation
