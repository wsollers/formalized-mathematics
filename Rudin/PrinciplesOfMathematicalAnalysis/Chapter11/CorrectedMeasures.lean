import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.MeasureDistance
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Representatives
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Stieltjes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Function
open scoped ENNReal
local notation "R" n:max => Fin n → ℝ

theorem helper_finite_component {n : ℕ} (m : OuterMeasure (R n)) (A : Set (R n)) :
    letI := helper_distance_space m
    let U := {q : SeparationQuotient (Set (R n)) | edist q (SeparationQuotient.mk A) ≠ ⊤}
    ∃ M : MetricSpace U, ∀ x y : U, M.dist x y = (edist x.val y.val).toReal := by
  letI := helper_distance_space m
  let U := {q : SeparationQuotient (Set (R n)) | edist q (SeparationQuotient.mk A) ≠ ⊤}
  have finite (x y : U) : edist x y ≠ ⊤ := by
    have hy : edist (SeparationQuotient.mk A) y.val ≠ ⊤ := (edist_comm _ _).trans_ne y.property
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨x.property,hy⟩)
      (edist_triangle x.val (SeparationQuotient.mk A) y.val)
  exact ⟨EMetricSpace.toMetricSpace finite,fun _ _ => rfl⟩
noncomputable abbrev MetricOnFiniteDistanceComponent := @helper_finite_component

theorem helper_complete_representative {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [μ.IsComplete] {f g : X → ℂ} (i : definition_11_34 μ f) (e : f =ᵐ[μ] g) :
    definition_11_34 μ g ∧ definition_11_34_norm μ (f-g) = 0 :=
  theorem_11_42_representative i (i.1.congr_ae e) e
noncomputable abbrev ArbitraryNullModificationOnCompleteSpace := @helper_complete_representative

theorem helper_open_interval_content {α : ℝ → ℝ} (h : Monotone α) {a b : ℝ} (hab : a ≤ b) :
    h.stieltjesFunction.measure.real (Ioo a b) = max (leftLim α b - rightLim α a) 0 := by
  rcases hab.eq_or_lt with rfl | lt
  · rw [max_eq_right (sub_nonpos.mpr (h.leftLim_le_rightLim le_rfl))]
    simp
  · rw [max_eq_left (sub_nonneg.mpr (h.rightLim_le_leftLim lt))]
    exact ((example_11_6_b h).2.2 a b lt.le).2.2.2 lt
noncomputable abbrev OpenStieltjesContentIncludingEmptyInterval := @helper_open_interval_content

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
