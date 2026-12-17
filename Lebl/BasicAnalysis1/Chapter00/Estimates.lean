import Mathlib.Data.Real.Basic

/-! §§0.1–0.2. A local formula and estimates at arbitrary positive scales. -/

namespace Lebl.BasicAnalysis1.Chapter00

noncomputable section

def p006_l24 (x : ℝ) := x ^ 2

abbrev LocalSquare := p006_l24

theorem p007_l32 (x : ℝ) (h : ∀ ε : ℝ, 0 < ε → x < ε) : x ≤ 0 :=
  le_of_not_gt fun hx => (lt_irrefl x) (h x hx)

abbrev NonpositiveOfEveryUpperEstimate := p007_l32

theorem p007_l35 (x : ℝ) (h : ∀ ε : ℝ, 0 < ε → -ε < x) : 0 ≤ x := by
  apply le_of_not_gt
  intro hx
  have bad := h (-x) (neg_pos.mpr hx)
  rw [neg_neg] at bad
  exact (lt_irrefl x) bad

abbrev NonnegativeOfEveryLowerEstimate := p007_l35

theorem p007_l34 (x : ℝ) :
    x = 0 ↔ (∀ ε : ℝ, 0 < ε → x < ε) ∧ (∀ ε : ℝ, 0 < ε → -ε < x) := by
  constructor
  · rintro rfl
    exact ⟨fun _ h => h, fun _ h => neg_neg_of_pos h⟩
  · exact fun h => le_antisymm (p007_l32 x h.1) (p007_l35 x h.2)

abbrev ZeroByTwoEstimates := p007_l34

end

end Lebl.BasicAnalysis1.Chapter00
