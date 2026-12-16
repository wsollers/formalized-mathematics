import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Criterion
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open Chapter06 MeasureTheory
variable {a b x y t : ℝ} {f : ℝ → ℝ} {P Q : List ℝ}

open Metric
open scoped ENNReal

theorem helper_closed_sequence {K : Set ℝ} (c : IsClosed K) (p : K.Nonempty) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧
      (∀ n x, g n x ∈ Icc 0 1) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (K.indicator (fun _ => (1:ℝ)) x)) := by
  refine ⟨fun n x => (1 + n * infDist x K)⁻¹,fun n => ?_,fun n x => ?_,fun x => ?_⟩
  · exact (continuous_const.add (continuous_const.mul (continuous_infDist_pt K))).inv₀
      fun x => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg n) infDist_nonneg))
  · have u : 1 ≤ 1 + n * infDist x K := le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans u),inv_le_one_of_one_le₀ u⟩
  · by_cases k : x ∈ K
    · simp [infDist_zero_of_mem k,k,tendsto_const_nhds]
    · rw [indicator_of_notMem k]
      exact (tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) (tendsto_natCast_atTop_atTop.atTop_mul_const
        ((c.notMem_iff_infDist_pos p).mp k))).inv_tendsto_atTop
noncomputable abbrev ClosedIndicatorSequence := @helper_closed_sequence

theorem theorem_11_33_limit :
    ∃ (g : ℕ → ℝ → ℝ) (u : ℝ → ℝ), (∀ n, Continuous (g n)) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (u x))) ∧ ¬ RiemannIntegrable u 0 1 := by
  let A := Icc (0:ℝ) 1 \ range ((↑) : ℚ → ℝ)
  have z : volume A = 1 := by
    unfold A
    rw [measure_sdiff_null ((countable_range _).measure_zero _), Real.volume_Icc]
    norm_num
  have a : MeasurableSet A := measurableSet_Icc.diff (countable_range _).measurableSet
  obtain ⟨K,k,c,p⟩ := a.exists_isCompact_sdiff_lt (μ := volume) (by simp [z])
    (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
  have nz : volume K ≠ 0 := fun h => by rw [measure_sdiff_null h,z] at p;exact lt_irrefl _ p
  obtain ⟨g,m,_,t⟩ := helper_closed_sequence c.isClosed (nonempty_of_measure_ne_zero nz)
  let u := K.indicator (fun _ => (1:ℝ))
  refine ⟨g,u,m,t,fun h => nz ?_⟩
  have e := (theorem_11_33_b zero_le_one h.2.2.1).mp h
  rw [ae_restrict_iff' measurableSet_Icc] at e
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [e] with x hx hxK
  obtain ⟨δ,d,l⟩ := Metric.continuousAt_iff.mp (hx (k hxK).1) 1 zero_lt_one
  obtain ⟨q,q1,q2⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have v := l (x := (q:ℝ)) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr q1)];linarith)
  have nq : (q:ℝ) ∉ K := fun y => (k y).2 ⟨q,rfl⟩
  norm_num [u,hxK,nq,Real.dist_eq] at v
noncomputable abbrev ContinuousLimitFailure := @theorem_11_33_limit

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
