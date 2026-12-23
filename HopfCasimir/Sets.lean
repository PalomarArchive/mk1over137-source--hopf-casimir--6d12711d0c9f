-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Powers

/-!
# Reflected sums of a finite set of integers

Let A be a finite set of integers whose power sums vanish in every odd degree
below k, for an odd k. For b larger than the diameter of A the tuples a + b c
and a - b c, with a and c in A, are injective. A bijection preserves all
signed differences. Their power sums agree below k, vanish in lower odd
degrees and have strictly different squares at k if A has a nonzero power
sum there.
-/

@[expose] public section

namespace HopfSets
open Finset

/-- Power sum on any finitely indexed tuple. -/
def moment {ι : Type} [Fintype ι] (x : ι → ℤ) (j : ℕ) : ℤ :=
  ∑ i, x i ^ j

/-- A bijection on ordered pairs carrying every signed difference to itself. -/
def Homometric {ι : Type} (x y : ι → ℤ) : Prop :=
  ∃ e : (ι × ι) ≃ (ι × ι), ∀ z, x z.1 - x z.2 = y (e z).1 - y (e z).2

/-- Power sum of a finite set of integers. -/
def sums (A : Finset ℤ) (j : ℕ) : ℤ := ∑ a ∈ A, a ^ j

/-- The reflected sums a + b c, indexed by pairs of elements of A. -/
def tuple (A : Finset ℤ) (b : ℤ) (x : A × A) : ℤ := x.1 + b * x.2

theorem tuple_injective {A : Finset ℤ} {b : ℤ} (hb : ∀ a ∈ A, ∀ c ∈ A, a - c < |b|) :
    Function.Injective (tuple A b) := by
  rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ h
  simp only [tuple] at h
  have h1 : a' - a = b * (c - c') := by linarith
  have h2 : c = c' := by
    by_contra hne
    have h3 : (1 : ℤ) ≤ |c - c'| := Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
    have h4 : |a' - a| < |b| := abs_lt.mpr ⟨by linarith [hb a ha a' ha'], hb a' ha' a ha⟩
    rw [h1, abs_mul] at h4
    exact (not_le.mpr h4) (le_mul_of_one_le_right (abs_nonneg _) h3)
  have h5 : a = a' := by rw [h2, sub_self, mul_zero] at h1; omega
  subst a' c'
  rfl

theorem tuple_homometric (A : Finset ℤ) (b : ℤ) : Homometric (tuple A b) (tuple A (-b)) := by
  let swap : (A × A) × (A × A) → (A × A) × (A × A) :=
    fun z => ((z.1.1, z.2.2), (z.2.1, z.1.2))
  refine ⟨⟨swap, swap, fun _ => rfl, fun _ => rfl⟩, fun z => ?_⟩
  dsimp only [tuple, swap, Equiv.coe_fn_mk]
  ring

theorem tuple_moment (A : Finset ℤ) (b : ℤ) (j : ℕ) :
    moment (tuple A b) j =
      ∑ i ∈ range (j+1), b^i * (j.choose i : ℤ) * sums A i * sums A (j-i) := by
  unfold moment
  rw [Fintype.sum_prod_type]
  simp only [tuple, add_comm (Subtype.val _), add_pow, mul_pow]
  simp_rw [sum_comm (s := univ) (t := range (j+1))]
  refine sum_congr rfl fun i _ => ?_
  unfold sums
  rw [← sum_coe_sort A (fun a => a ^ i), ← sum_coe_sort A (fun a => a ^ (j-i)), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

variable {A : Finset ℤ} {k : ℕ}

theorem tuple_lower (hz : ∀ j < k, Odd j → sums A j = 0) (b : ℤ) {j : ℕ} (hj : j < k) :
    moment (tuple A b) j = moment (tuple A (-b)) j := by
  rw [tuple_moment, tuple_moment]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_pow]
  · simp [hz i (by omega) ho]

theorem tuple_lower_odd (hz : ∀ j < k, Odd j → sums A j = 0) (b : ℤ) {j : ℕ} (hj : j < k)
    (ho : Odd j) : moment (tuple A b) j = 0 := by
  rw [tuple_moment]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  rcases Nat.even_or_odd i with he | hi'
  · have hodd : Odd (j - i) := (Nat.odd_sub (by omega)).mpr (iff_of_true ho he)
    rw [hz (j-i) (by omega) hodd, mul_zero]
  · simp [hz i (by omega) hi']

theorem tuple_top (hz : ∀ j < k, Odd j → sums A j = 0) (b : ℤ) (ho : Odd k) :
    moment (tuple A b) k = A.card * (1+b^k) * sums A k := by
  have h0 : sums A 0 = A.card := by simp [sums]
  rw [tuple_moment, sum_range_succ, sum_eq_single 0]
  · simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, Nat.sub_self, h0]
    ring
  · intro i hi hi0
    rw [mem_range] at hi
    rcases Nat.even_or_odd i with he | hi'
    · have hodd : Odd (k - i) := (Nat.odd_sub (by omega)).mpr (iff_of_true ho he)
      rw [hz (k-i) (by omega) hodd, mul_zero]
    · simp [hz i hi hi']
  · simp [ho.pos]

theorem tuple_gap (hz : ∀ j < k, Odd j → sums A j = 0) (b : ℤ) (ho : Odd k) :
    moment (tuple A b) k ^ 2 - moment (tuple A (-b)) k ^ 2 =
      4 * (A.card : ℤ) ^ 2 * b^k * sums A k ^ 2 := by
  rw [tuple_top hz b ho, tuple_top hz (-b) ho, ho.neg_pow]
  ring

theorem tuple_separate (hz : ∀ j < k, Odd j → sums A j = 0) (ho : Odd k)
    (ht : sums A k ≠ 0) {b : ℤ} (hb : 0 < b) :
    moment (tuple A (-b)) k ^ 2 < moment (tuple A b) k ^ 2 := by
  rw [← sub_pos, tuple_gap hz b ho]
  have h1 : 0 < A.card := by
    rw [card_pos, ← ne_empty_iff_nonempty]
    rintro rfl
    simp [sums] at ht
  have h2 := sq_pos_of_ne_zero ht
  positivity

/-- The first odd degree with a nonzero power sum is at most the size of the set. -/
theorem degree_le_card (hz : ∀ j < k, Odd j → sums A j = 0) (ho : Odd k)
    (ht : sums A k ≠ 0) : k ≤ A.card := by
  by_contra! hk
  have h := HopfPowers.symmetric (A := A) fun j hj hodd => hz j (by omega) hodd
  have hs : sums A k = -sums A k := by
    conv_lhs => rw [← h]
    simp [sums, sum_map, ho.neg_pow]
  omega

theorem Homometric.reindex {ι κ : Type} {x y : ι → ℤ}
    (h : Homometric x y) (e f : κ ≃ ι) : Homometric (x ∘ e) (y ∘ f) := by
  obtain ⟨s, hs⟩ := h
  let E := e.prodCongr e
  refine ⟨(E.trans s).trans (f.prodCongr f).symm, fun z => ?_⟩
  change x (E z).1 - x (E z).2 =
    y (f (f.symm (s (E z)).1)) - y (f (f.symm (s (E z)).2))
  rw [f.apply_symm_apply, f.apply_symm_apply]
  exact hs (E z)

theorem moment_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℤ)
    (e : κ ≃ ι) (j : ℕ) : moment (x ∘ e) j = moment x j :=
  e.sum_comp fun i => x i ^ j

/-- Increasing tuples of the reflected sums. -/
theorem sorted_sums {N : ℕ} (hN : A.card ^ 2 = N) (hz : ∀ j < k, Odd j → sums A j = 0)
    (ho : Odd k) (ht : sums A k ≠ 0) {b : ℤ} (hb : ∀ a ∈ A, ∀ c ∈ A, a - c < b) :
    ∃ x y : Fin N → ℤ, StrictMono x ∧ StrictMono y ∧
      Set.range x = Set.range (tuple A b) ∧ Set.range y = Set.range (tuple A (-b)) ∧
      Homometric x y ∧ (∀ j < k, moment x j = moment y j) ∧
      (∀ j < k, Odd j → moment x j = 0) ∧ (moment y k)^2 < (moment x k)^2 := by
  have hb0 : 0 < b := by
    have hne : A.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      simp [sums] at ht
    obtain ⟨a, ha⟩ := hne
    simpa using hb a ha a ha
  have hinj : Function.Injective (tuple A b) := tuple_injective (by rwa [abs_of_pos hb0])
  have hinj' : Function.Injective (tuple A (-b)) :=
    tuple_injective (by rwa [abs_neg, abs_of_pos hb0])
  have hc : Fintype.card (A × A) = N := by
    rw [Fintype.card_prod, Fintype.card_coe, ← sq, hN]
  let e : Fin N ≃ A × A := (Fintype.equivFinOfCardEq hc).symm
  let f := (Tuple.sort (tuple A b ∘ e)).trans e
  let g := (Tuple.sort (tuple A (-b) ∘ e)).trans e
  refine ⟨tuple A b ∘ f, tuple A (-b) ∘ g,
    (Tuple.monotone_sort (tuple A b ∘ e)).strictMono_of_injective (hinj.comp f.injective),
    (Tuple.monotone_sort (tuple A (-b) ∘ e)).strictMono_of_injective (hinj'.comp g.injective),
    f.surjective.range_comp _, g.surjective.range_comp _,
    (tuple_homometric A b).reindex f g, ?_, ?_, ?_⟩
  · intro j hj
    rw [moment_reindex, moment_reindex, tuple_lower hz b hj]
  · intro j hj hj'
    rw [moment_reindex, tuple_lower_odd hz b hj hj']
  · rw [moment_reindex, moment_reindex]
    exact tuple_separate hz ho ht hb0

section Gaps
variable {n : ℕ} {x y : Fin n → ℤ}

private theorem prod_pos_differences {M : Type} [CommMonoid M]
    (hx : StrictMono x) (f : ℤ → M) :
    (∏ z : Fin n × Fin n, if 0 < x z.1 - x z.2 then f (x z.1 - x z.2) else 1) =
    ∏ i, ∏ j > i, f (x j - x i) := by
  rw [Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun i _ => ?_
  have hs : Ioi i = univ.filter (fun j => 0 < x j - x i) := by
    ext j
    simp only [mem_Ioi, mem_filter, mem_univ, true_and, sub_pos, hx.lt_iff_lt]
  rw [hs, prod_filter]

/-- Equality for every multiplicative specialization of the positive gap multiset. -/
theorem Homometric.prod_eq {M : Type} [CommMonoid M] (hg : Homometric x y)
    (hx : StrictMono x) (hy : StrictMono y) (f : ℤ → M) :
    (∏ i, ∏ j > i, f (x j - x i)) = ∏ i, ∏ j > i, f (y j - y i) := by
  rw [← prod_pos_differences hx f, ← prod_pos_differences hy f]
  obtain ⟨e, he⟩ := hg
  rw [← e.prod_comp (fun z => if 0 < y z.1 - y z.2 then f (y z.1 - y z.2) else 1)]
  refine prod_congr rfl fun z _ => ?_
  rw [he z]

end Gaps

end HopfSets
