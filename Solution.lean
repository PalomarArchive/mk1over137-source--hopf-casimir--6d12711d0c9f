-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir

/-!
# Proofs of the statements in `Challenge.lean`

The definitions come from `HopfCasimir.Defs`. The main proofs are in the other
modules of `HopfCasimir`. The last theorem is deduced here from
`HopfRank.rank_bound`.
-/

public section

namespace HopfCasimir
open Filter Topology

theorem separation_of_reflected_sums {A : Finset ℤ} {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hzero : ∀ j < k, Odd j → ∑ a ∈ A, a ^ j = 0) (hne : ∑ a ∈ A, a ^ k ≠ 0)
    {b : ℤ} (hb : ∀ a ∈ A, ∀ c ∈ A, a - c < b) :
    k ≤ A.card ∧ ∃ x y : Fin (A.card ^ 2) → ℚ,
      Set.range x = {(a + b * c : ℚ) | (a ∈ A) (c ∈ A)} ∧
      Set.range y = {(a - b * c : ℚ) | (a ∈ A) (c ∈ A)} ∧
      SeparatesAt k x y := by
  obtain ⟨hcard, x, y, hx, hy, h⟩ := HopfSeparation.set_separation rfl hk hodd hzero hne hb
  have cast {z : Fin (A.card ^ 2) → ℤ} {c : ℤ}
      (hz : Set.range z = Set.range (HopfSets.tuple A c)) :
      Set.range (fun i => (z i : ℚ)) = {(a + c * e : ℚ) | (a ∈ A) (e ∈ A)} := by
    rw [show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Set.range_comp, hz]
    ext r
    simp [HopfSets.tuple]
  refine ⟨hcard, _, _, cast hx, (cast hy).trans ?_, h⟩
  ext r
  simp [sub_eq_add_neg]

theorem exists_separation_above {d : ℕ} (hd : 1 ≤ d) :
    ∃ N ≤ 4 * (⌈(d : ℚ) / 2⌉₊ ^ 2 + 1) ^ 2, ∃ k > d, ∃ x y : Fin N → ℚ, SeparatesAt k x y := by
  have h : ⌈(d : ℚ) / 2⌉₊ = (d + 1) / 2 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [lt_div_iff₀ two_pos]
      have : ((d + 1) / 2 - 1) * 2 < d := by omega
      exact_mod_cast this
    · rw [div_le_iff₀ two_pos]
      have : d ≤ (d + 1) / 2 * 2 := by omega
      exact_mod_cast this
  rw [h]
  exact HopfRank.rank_bound hd

theorem separation_small_rank :
    (∃ x y : Fin 9 → ℚ, SeparatesAt 3 x y) ∧ (∃ x y : Fin 25 → ℚ, SeparatesAt 5 x y) ∧
    (∃ x y : Fin 49 → ℚ, SeparatesAt 7 x y) ∧ (∃ x y : Fin 81 → ℚ, SeparatesAt 9 x y) :=
  ⟨HopfSmall.two, HopfSmall.four, HopfSmall.six, HopfSmall.eight⟩

theorem le_of_powerSum_eq {N k : ℕ} {x y : Fin N → ℚ} (hx : IsColour x) (hy : IsColour y)
    (hne : x ≠ y) (h : ∀ j < k, ∑ i, x i ^ j = ∑ i, y i ^ j) : k ≤ N :=
  HopfSmall.le_of_powerSum_eq hx hy hne h

theorem separation_nine_entries :
    SeparatesAt 5 ![-15, -14, -12, -9, 4, 5, 11, 13, 17]
      ![-16, -15, -9, -7, -3, 10, 11, 13, 16] := by
  convert HopfNine.separates using 1 <;> ext i <;> fin_cases i <;>
    norm_num [HopfNine.left, HopfNine.right]

theorem no_formula_through_degree (d : ℕ) :
    ∃ N, ¬ ∃ Φ : (Fin (d + 1) → ℚ) → (ℂ → ℂ) → (ℂ → ℂ), ∀ x : Fin N → ℚ, IsColour x →
      ∀ᶠ t in 𝓝[≠] 0, hopfValue x x t = Φ (fun j => ∑ i, x i ^ (j : ℕ)) (quantumDimension x) t := by
  obtain ⟨N, -, k, hk, x, y, h⟩ := HopfRank.rank_bound (d := d + 1) (by omega)
  refine ⟨N, fun ⟨Φ, hΦ⟩ => ?_⟩
  have hp : (fun j : Fin (d + 1) => ∑ i, x i ^ (j : ℕ)) =
      fun j : Fin (d + 1) => ∑ i, y i ^ (j : ℕ) :=
    funext fun j => h.powerSum_eq j (by have := j.isLt; omega)
  have hx := hΦ x h.left
  rw [hp, funext h.quantumDimension_eq] at hx
  obtain ⟨c, hc, hlim⟩ := h.hopfValue_sub
  have h0 : (c : ℂ) = 0 := by
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hx, hΦ y h.right] with t h1 h2
    rw [h1, h2, sub_self, zero_div]
  exact hc.ne' (by exact_mod_cast h0)

end HopfCasimir
