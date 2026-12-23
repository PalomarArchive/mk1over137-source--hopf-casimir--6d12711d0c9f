-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import HopfCasimir.Separation

/-!
# Explicit small sets and the necessary N

Sets with d + 1 elements for d = 2, 4, 6 and 8 give colours of sl_N with
N = (d+1)². The sets for d = 6 and d = 8 are centred solutions of Escott and
Letac. In the other direction, two different colours of sl_N with equal power
sums below degree k need N ≥ k.
-/

@[expose] public section

namespace HopfSmall
open Finset HopfSets HopfSeparation HopfCasimir

theorem two : ∃ x y : Fin 9 → ℚ, SeparatesAt 3 x y :=
  let ⟨_, _, _, _, _, h⟩ := set_separation (N := 9) (A := {-3, 1, 2}) (k := 3) (b := 6)
    rfl le_rfl (by decide) (by decide) (by decide) (by decide)
  ⟨_, _, h⟩

theorem four : ∃ x y : Fin 25 → ℚ, SeparatesAt 5 x y :=
  let ⟨_, _, _, _, _, h⟩ := set_separation (N := 25) (A := {-8, -7, 1, 5, 9}) (k := 5) (b := 18)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  ⟨_, _, h⟩

theorem six : ∃ x y : Fin 49 → ℚ, SeparatesAt 7 x y :=
  let ⟨_, _, _, _, _, h⟩ := set_separation (N := 49)
    (A := {-51, -33, -24, 7, 13, 38, 50}) (k := 7) (b := 102)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  ⟨_, _, h⟩

theorem eight : ∃ x y : Fin 81 → ℚ, SeparatesAt 9 x y :=
  let ⟨_, _, _, _, _, h⟩ := set_separation (N := 81)
    (A := {-99, -75, -69, -16, -13, 34, 58, 82, 98}) (k := 9) (b := 198)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  ⟨_, _, h⟩

/-- Power sums through degree N determine the colour. -/
theorem le_of_powerSum_eq {N k : ℕ} {x y : Fin N → ℚ} (hx : IsColour x) (hy : IsColour y)
    (hne : x ≠ y) (h : ∀ j < k, ∑ i, x i ^ j = ∑ i, y i ^ j) : k ≤ N := by
  by_contra! hk
  have hm := HopfPowers.map_eq (x := x) (y := y) fun j _ hj => h j (by omega)
  refine hne ((hx.strictMono.range_inj_of_wellFoundedLT hy.strictMono).mp ?_)
  ext z
  simpa using congrArg (fun s => z ∈ s) hm

end HopfSmall
