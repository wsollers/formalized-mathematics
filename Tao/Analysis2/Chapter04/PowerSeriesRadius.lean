import Tao.Analysis2.Chapter04.PowerSeriesCenter
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.EReal.Operations

/-! Definition 4.1.3 and Remark 4.1.4 (PDF 79–80). The constant coefficient is
excluded before taking roots of the positive-degree coefficients. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open scoped ENNReal

/-- Entry i corresponds to degree 1+i, starting at degree one. -/
def coefficientRoots (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  |c (1+i)| ^ (((i+1 : ℕ) : ℝ)⁻¹)

/-- The infimum of the suprema of the tails, allowing infinite values. -/
def rootUpperLimit (u : ℕ → ℝ) : EReal :=
  ⨅ N : ℕ, ⨆ i ≥ N, (u i : EReal)

def definition_4_1_3 (c : ℕ → ℝ) : ℝ≥0∞ :=
  (rootUpperLimit (coefficientRoots c)).toENNReal⁻¹

abbrev Radius := definition_4_1_3

theorem p080_l04 (c : ℕ → ℝ) :
    (rootUpperLimit (coefficientRoots c) = 0 → Radius c = ∞) ∧
    (rootUpperLimit (coefficientRoots c) = ⊤ → Radius c = 0) := by
  constructor
  · intro zeroGrowth
    rw [Radius, definition_4_1_3, zeroGrowth, EReal.toENNReal_zero, ENNReal.inv_zero]
  · intro infiniteGrowth
    rw [Radius, definition_4_1_3, infiniteGrowth, EReal.toENNReal_top, ENNReal.inv_top]

abbrev RadiusEndpointConventions := p080_l04

theorem remark_4_1_4 (c : ℕ → ℝ) :
    (∀ i, 0 ≤ coefficientRoots c i) ∧ 0 ≤ rootUpperLimit (coefficientRoots c) ∧
    ((Radius c)⁻¹ : ℝ≥0∞) = (rootUpperLimit (coefficientRoots c)).toENNReal := by
  have nonnegative (i : ℕ) : 0 ≤ coefficientRoots c i :=
    Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨nonnegative, ?_, inv_inv _⟩
  -- Each tail contains its first root, so zero bounds every supremum below.
  apply le_iInf
  intro N
  have first : 0 ≤ (coefficientRoots c N : EReal) := by
    exact_mod_cast nonnegative N
  exact first.trans (le_iSup_of_le N (le_iSup_of_le le_rfl le_rfl))

abbrev RootGrowthNonnegative := remark_4_1_4

variable {c : ℕ → ℝ} {r : ℝ}

theorem insideRadiusIff (hr : 0 < r) :
    ENNReal.ofReal r < Radius c ↔ rootUpperLimit (coefficientRoots c) < ((r⁻¹:ℝ):EReal) := by
  rw [Radius, definition_4_1_3, ENNReal.lt_inv_iff_lt_inv,← ENNReal.ofReal_inv_of_pos hr,
    ← EReal.coe_ennreal_lt_coe_ennreal_iff,EReal.coe_toENNReal (remark_4_1_4 c).2.1,
    EReal.coe_ennreal_ofReal]
  simp [max_eq_left (inv_nonneg.mpr hr.le)]

theorem outsideRadiusIff (hr : 0 < r) :
    Radius c < ENNReal.ofReal r ↔ ((r⁻¹:ℝ):EReal) < rootUpperLimit (coefficientRoots c) := by
  rw [Radius, definition_4_1_3, ENNReal.inv_lt_iff_inv_lt,← ENNReal.ofReal_inv_of_pos hr,
    ← EReal.coe_ennreal_lt_coe_ennreal_iff,EReal.coe_toENNReal (remark_4_1_4 c).2.1,
    EReal.coe_ennreal_ofReal]
  simp [max_eq_left (inv_nonneg.mpr hr.le)]

end

end Tao.Analysis2.Chapter04
