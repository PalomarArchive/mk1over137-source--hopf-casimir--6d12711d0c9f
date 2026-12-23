-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Separation

/-!
# A bound on N for every degree

The pigeonhole argument for the Prouhet–Tarry–Escott problem gives two
different sets of r² + 1 positive integers with equal power sums in the odd
degrees 1, 3, ..., 2r-1. The union of one with the negative of the other has
vanishing odd power sums in these degrees. Its reflected sums separate in some
odd degree above 2r-1, with (2(r²+1))² entries.
-/

@[expose] public section

namespace HopfRank
open Finset HopfSets HopfSeparation HopfCasimir

private theorem odd_sum (r : ℕ) : ∑ i ∈ range r, (2*i+1) = r^2 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sum_range_succ, ih]; ring

/-- The number of possible vectors of odd power sums is below the number of
sets, for a suitable range of integers. -/
private theorem count (r : ℕ) : ∃ M, ∏ i ∈ range r, ((r^2+1) * M^(2*i+1) + 1) <
    M.choose (r^2+1) := by
  let m := r^2+1
  let K := m.factorial * (2*m)^r * 2^(r^2) + m
  have hK : m ≤ K := Nat.le_add_left _ _
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨2*K, ?_⟩
  have upper : ∏ i ∈ range r, (m * (2*K)^(2*i+1) + 1) ≤ (2*m)^r * (2*K)^(r^2) := by
    calc ∏ i ∈ range r, (m * (2*K)^(2*i+1) + 1)
        ≤ ∏ i ∈ range r, (2*m) * (2*K)^(2*i+1) := by
          refine prod_le_prod fun i _ => ?_
          have : 0 < m * (2*K)^(2*i+1) := by positivity
          rw [mul_assoc]
          omega
      _ = (2*m)^r * (2*K)^(r^2) := by
          rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]
          rw [odd_sum]
  have lower : K^m ≤ m.factorial * (2*K).choose m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_sub_le_descFactorial (2*K) m)
  refine lt_of_le_of_lt upper (lt_of_mul_lt_mul_left (a := m.factorial) ?_ (Nat.zero_le _))
  refine lt_of_lt_of_le ?_ lower
  calc m.factorial * ((2*m)^r * (2*K)^(r^2))
      = (m.factorial * (2*m)^r * 2^(r^2)) * K^(r^2) := by rw [mul_pow 2 K]; ring
    _ < K * K^(r^2) := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (by positivity)
        omega
    _ = K^m := by rw [← pow_succ']

/-- Two different sets of r² + 1 positive integers with equal odd power sums. -/
private theorem equal_sums (r : ℕ) : ∃ B C : Finset ℕ, B ≠ C ∧ B.card = r^2+1 ∧ C.card = r^2+1 ∧
    (∀ b ∈ B, 0 < b) ∧ (∀ c ∈ C, 0 < c) ∧
    ∀ i < r, ∑ b ∈ B, b^(2*i+1) = ∑ c ∈ C, c^(2*i+1) := by
  obtain ⟨M, hM⟩ := count r
  let S := powersetCard (r^2+1) (Icc 1 M)
  let T := Fintype.piFinset fun i : Fin r => range ((r^2+1) * M^(2*i.val+1) + 1)
  let f : Finset ℕ → Fin r → ℕ := fun B i => ∑ b ∈ B, b^(2*i.val+1)
  have hcard : T.card < S.card := by
    rw [Fintype.card_piFinset, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
    simpa only [card_range, Fin.prod_univ_eq_prod_range
      (fun i => (r^2+1) * M^(2*i+1) + 1)] using hM
  have hmaps : ∀ B ∈ S, f B ∈ T := by
    intro B hB
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)
    rw [← hc, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun b hb =>
      Nat.pow_le_pow_left (mem_Icc.mp (hs hb)).2 _
  obtain ⟨B, hB, C, hC, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
  obtain ⟨hs', hc'⟩ := mem_powersetCard.mp hC
  exact ⟨B, C, hne, hc, hc', fun b hb => (mem_Icc.mp (hs hb)).1,
    fun c hc => (mem_Icc.mp (hs' hc)).1, fun i hi => congrFun he ⟨i, hi⟩⟩

/-- The set B together with the negatives of C. -/
private def signed (B C : Finset ℕ) : Finset ℤ :=
  B.map Nat.castEmbedding ∪ C.map (Nat.castEmbedding.trans (Equiv.neg ℤ).toEmbedding)

private theorem mem_signed {B C : Finset ℕ} {z : ℤ} :
    z ∈ signed B C ↔ (∃ b ∈ B, (b : ℤ) = z) ∨ ∃ c ∈ C, -(c : ℤ) = z := by
  simp [signed]

private theorem signed_disjoint {B C : Finset ℕ} (pB : ∀ b ∈ B, 0 < b) :
    Disjoint (B.map Nat.castEmbedding : Finset ℤ)
      (C.map (Nat.castEmbedding.trans (Equiv.neg ℤ).toEmbedding)) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
  obtain ⟨c, _, h⟩ := mem_map.mp hz'
  have := pB b hb
  change -(c : ℤ) = b at h
  omega

private theorem signed_sums {B C : Finset ℕ} (pB : ∀ b ∈ B, 0 < b) {j : ℕ} (hj : Odd j) :
    sums (signed B C) j = ((∑ b ∈ B, b^j : ℕ) : ℤ) - ((∑ c ∈ C, c^j : ℕ) : ℤ) := by
  rw [sums, signed, sum_union (signed_disjoint pB)]
  simp [sum_map, hj.neg_pow, sub_eq_add_neg]

/-- If this union is symmetric about zero, the two sets are equal. -/
private theorem eq_of_symmetric {B C : Finset ℕ} (pB : ∀ b ∈ B, 0 < b) (pC : ∀ c ∈ C, 0 < c)
    (h : (signed B C).map (Equiv.neg ℤ).toEmbedding = signed B C) : B = C := by
  have mem (z : ℤ) : z ∈ signed B C ↔ -z ∈ signed B C := by
    conv_lhs => rw [← h]
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.neg_apply]
    exact ⟨fun ⟨a, ha, h⟩ => by rwa [← h, neg_neg], fun h => ⟨-z, h, neg_neg z⟩⟩
  have pos (n : ℕ) (hn : 0 < n) : (n : ℤ) ∈ signed B C ↔ n ∈ B := by
    rw [mem_signed]
    constructor
    · rintro (⟨b, hb, h⟩ | ⟨c, _, h⟩)
      · rwa [← Int.natCast_inj.mp h]
      · omega
    · exact fun h => Or.inl ⟨n, h, rfl⟩
  have neg (n : ℕ) (hn : 0 < n) : -(n : ℤ) ∈ signed B C ↔ n ∈ C := by
    rw [mem_signed]
    constructor
    · rintro (⟨b, _, h⟩ | ⟨c, hc, h⟩)
      · omega
      · rwa [← show c = n by omega]
    · exact fun h => Or.inr ⟨n, h, rfl⟩
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_false (fun h => (pB 0 h).ne rfl) (fun h => (pC 0 h).ne rfl)
  · rw [← pos n hn, mem, neg n hn]

/-- For every r there is a set of 2(r²+1) integers whose power sums vanish in
the odd degrees below 2r, but not in every odd degree. -/
theorem odd_set (r : ℕ) : ∃ A : Finset ℤ, A.card = 2*(r^2+1) ∧
    (∀ j < 2*r, Odd j → sums A j = 0) ∧ ∃ j, Odd j ∧ sums A j ≠ 0 := by
  obtain ⟨B, C, hne, hB, hC, pB, pC, he⟩ := equal_sums r
  refine ⟨signed B C, ?_, ?_, ?_⟩
  · rw [signed, card_union_of_disjoint (signed_disjoint pB), card_map, card_map, hB, hC]
    ring
  · rintro j hj ⟨i, rfl⟩
    rw [signed_sums pB ⟨i, rfl⟩, he i (by omega), sub_self]
  · by_contra! h
    exact hne (eq_of_symmetric pB pC (HopfPowers.symmetric fun j _ hj => h j hj))

/-- For every d ≥ 1 there are two colours of sl_N, with N ≤ 4(⌈d/2⌉²+1)², that
agree through degree d, with equal quantum dimensions and different Hopf
values. Here ⌈d/2⌉ is written (d+1)/2 with integer division. -/
theorem rank_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ N ≤ 4 * (((d+1)/2)^2+1)^2, ∃ k > d, ∃ x y : Fin N → ℚ, SeparatesAt k x y := by
  classical
  obtain ⟨A, hc, hz, hn⟩ := odd_set ((d+1)/2)
  let k := Nat.find hn
  obtain ⟨ho, ht⟩ : Odd k ∧ sums A k ≠ 0 := Nat.find_spec hn
  have hmin : ∀ j < k, Odd j → sums A j = 0 := fun j hj hj' => by
    by_contra h
    exact Nat.find_min hn hj ⟨hj', h⟩
  have hk : 2 * ((d+1)/2) ≤ k := by
    by_contra! h
    exact ht (hz k h ho)
  have hk' : d < k := by
    obtain ⟨i, hi⟩ := ho
    omega
  have hb : ∀ a ∈ A, ∀ c ∈ A, a - c < 2 * (∑ a ∈ A, |a|) + 1 := by
    intro a ha c hc
    have h1 := single_le_sum (f := fun a : ℤ => |a|) (fun a _ => abs_nonneg a) ha
    have h2 := single_le_sum (f := fun a : ℤ => |a|) (fun a _ => abs_nonneg a) hc
    have h3 := le_abs_self a
    have h4 := neg_abs_le c
    omega
  obtain ⟨-, _, _, -, -, h⟩ := set_separation (N := A.card^2) rfl
    (by obtain ⟨i, hi⟩ := ho; omega) ho hmin ht hb
  refine ⟨A.card^2, ?_, k, hk', _, _, h⟩
  rw [hc]
  exact le_of_eq (by ring)

end HopfRank
