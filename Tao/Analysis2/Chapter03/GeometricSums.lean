import Tao.Analysis2.Chapter03.GeometricPartial
import Tao.Analysis1.Chapter07.Positive

/-! Exercise 3.2.2(b,c). The geometric series begins at exponent one (PDF 59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

theorem exercise_3_2_2_c_closed :
    (∀ x : ℝ, |x| = 1 → ¬ ∃ L, ConvergesIn RealDistance 1 (fun n => geometricPartial n x) L) ∧
    (¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      PointwiseIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f) ∧
    ¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      UniformLimitIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f := by
  have bad (x : ℝ) (hx : |x| = 1) :
      ¬ ∃ L, ConvergesIn RealDistance 1 (fun n => geometricPartial n x) L := by
    rintro ⟨L,h⟩
    apply (lemma_7_3_3 x).1 hx.ge
    refine ⟨L+1,(ShiftLimit _ _ 1).mpr ?_⟩
    exact ((convergenceBridge.mp h).add_const 1).congr (restoreConstant x)
  have hp : ¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      PointwiseIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f := by
    rintro ⟨f,h⟩
    exact bad 1 abs_one ⟨_,h ⟨1,by norm_num⟩⟩
  exact ⟨bad,hp,fun ⟨f,h⟩ => hp ⟨f,exercise_3_2_2_a example_1_1_4 h⟩⟩

abbrev GeometricEndpointDivergence := exercise_3_2_2_c_closed

theorem p053_l15 :
    (∀ {X Y : Type*} {ρ : Y → Y → ℝ} {F : ℕ → X → Y} {f}, MetricLaws ρ →
      UniformLimitIn ρ F f → PointwiseIn ρ F f) ∧
    ∃ F : ℕ → openSegment → ℝ, (∃ f, PointwiseIn RealDistance F f) ∧
      ¬ ∃ f, UniformLimitIn RealDistance F f :=
  ⟨fun hρ h => exercise_3_2_2_a hρ h,openPower,⟨_,exercise_3_2_2_b.1⟩,exercise_3_2_2_b.2⟩

abbrev StrictlyStrongerUniformConvergence := @p053_l15

end

end Tao.Analysis2.Chapter03
