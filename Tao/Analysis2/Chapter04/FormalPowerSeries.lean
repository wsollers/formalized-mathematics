import Tao.Analysis2.Chapter03.FunctionSeries
import Tao.Analysis1.Chapter07.RootTest
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.EReal.Operations

/-! Formal power series, center values and radius of convergence (PDF 79–80). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

def definition_4_1_1 (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) := c n * (x-a)^n

abbrev PowerTerm := definition_4_1_1

def definition_4_1_1_formal (a : ℝ) (F : ℕ → ℝ → ℝ) := ∃ c, F = PowerTerm a c

abbrev FormalPowerSeriesAt := definition_4_1_1_formal

theorem example_4_1_2 :
    FormalPowerSeriesAt 2 (fun n x => n.factorial * (x-2)^n) ∧
    ∀ a, ¬ FormalPowerSeriesAt a (fun n x => 2*x*(x-3)^n) := by
  refine ⟨⟨fun n => n.factorial,rfl⟩,?_⟩
  rintro a ⟨c,he⟩
  have h₀ := congrFun (congrFun he 0) 0
  have h₁ := congrFun (congrFun he 0) 1
  norm_num [PowerTerm,definition_4_1_1] at h₀ h₁
  linarith

abbrev FormalFactorialVariableCoefficientExcluded := example_4_1_2

def terms (a : ℝ) (c : ℕ → ℝ) (x : ℝ) := fun n => PowerTerm a c n x

theorem p079_l25 (a : ℝ) (c : ℕ → ℝ) :
    SumsTo (terms a c a) (c 0) ∧ Absolute (terms a c a) := by
  have he : terms a c a = fun i => if i = 0 then c 0 else 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [terms,PowerTerm,definition_4_1_1,hi]
  rw [he]
  have h (x : ℝ) : SumsTo (fun i => if i = 0 then x else 0) x := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [Prefix,definition_7_2_2_prefix,hn]
  refine ⟨h _,|c 0|,?_⟩
  simp only [apply_ite abs,abs_zero]
  exact h _

abbrev PowerSeriesAtCenter := p079_l25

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
