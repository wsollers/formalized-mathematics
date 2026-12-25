import Tao.Analysis2.Chapter04.PowerSeriesCenter
import Tao.Analysis1.Chapter07.RootTest
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.EReal.Operations

/-! The radius of convergence of a formal power series (PDF 79–80). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

def definition_4_1_3 (c : ℕ → ℝ) : ℝ≥0∞ :=
  (UpperLimit (LabelledRoots 0 c)).toENNReal⁻¹

abbrev Radius := definition_4_1_3

theorem p080_l04 (c : ℕ → ℝ) :
    (UpperLimit (LabelledRoots 0 c) = 0 → Radius c = ∞) ∧
    (UpperLimit (LabelledRoots 0 c) = ⊤ → Radius c = 0) := by
  constructor <;> intro h <;> simp [Radius,definition_4_1_3,h]

abbrev RadiusEndpointConventions := p080_l04

theorem remark_4_1_4 (c : ℕ → ℝ) :
    (∀ i, 0 ≤ LabelledRoots 0 c i) ∧ 0 ≤ UpperLimit (LabelledRoots 0 c) ∧
    ((Radius c)⁻¹ : ℝ≥0∞) = (UpperLimit (LabelledRoots 0 c)).toENNReal := by
  exact ⟨(p195_l18 _ _).1,(p195_l18 _ _).2.2,inv_inv _⟩

abbrev RootGrowthNonnegative := remark_4_1_4

theorem positiveLabelRoot (c : ℕ → ℝ) (i : ℕ) :
    LabelledRoots 0 c i = |c (i+1)| ^ ((((i+1:ℕ):ℝ))⁻¹) := by
  simp [LabelledRoots,theorem_7_5_1_roots,rootTail,dropTerms,Nat.add_comm]

theorem termRoot (a : ℝ) (c : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    LabelledRoots 0 (terms a c x) i = LabelledRoots 0 c i * |x-a| := by
  rw [positiveLabelRoot,positiveLabelRoot,terms,PowerTerm,definition_4_1_1,
    abs_mul,abs_pow,Real.mul_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) (by omega : i+1 ≠ 0)]

end

end Tao.Analysis2.Chapter04
