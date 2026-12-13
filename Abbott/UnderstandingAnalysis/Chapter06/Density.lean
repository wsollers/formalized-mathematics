import Abbott.UnderstandingAnalysis.Chapter06.Approximation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open TopologicalSpace Polynomial

theorem exercise_6_7_10 (a b : ℝ) : ∃ S : Set ℝ[X], S.Countable ∧ ∀ F : ℝ → ℝ,
    ContinuousOn F (Icc a b) → ∀ ε > (0:ℝ), ∃ p ∈ S, Near (Icc a b) F ε p := by
  let d := denseSeq C(Icc a b,ℝ)
  choose p hp using fun i n : ℕ => exists_polynomial_near_continuousMap a b (d i)
    (1/(n+1:ℝ)) (by positivity)
  refine ⟨range (Function.uncurry p),countable_range _,fun H h ε e => ?_⟩
  let w : C(Icc a b,ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp h⟩
  obtain ⟨i,hi⟩ := (denseRange_denseSeq C(Icc a b,ℝ)).exists_dist_lt w (half_pos e)
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos e))).exists
  have k : ‖(p i n).toContinuousMapOn (Icc a b) - w‖ < ε := by
    rw [← dist_eq_norm]
    apply lt_of_le_of_lt (dist_triangle _ (d i) _)
    rw [dist_eq_norm,dist_comm (d i)]
    exact (add_lt_add ((hp i n).trans hn) hi).trans_eq (add_halves _)
  refine ⟨p i n,⟨(i,n),rfl⟩,?_⟩
  exact fun y hy => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousMap.norm_lt_iff _ e).mp k ⟨y,hy⟩
abbrev CountableApproximants := @exercise_6_7_10

theorem theorem_P222L019 (h : ContinuousOn F (Icc 0 1)) {ε : ℝ} (e : 0 < ε) :
    ∃ p : ℝ[X], ∀ y ∈ Icc (0:ℝ) 1, |p.eval (y^2)-F y| < ε := by
  have q : ContinuousOn (fun y => F (Real.sqrt y)) (Icc 0 1) :=
    h.comp Real.continuous_sqrt.continuousOn fun y hy =>
      ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt hy.2⟩
  obtain ⟨p,t⟩ := theorem_6_7_1 q e
  refine ⟨p,fun y hy => ?_⟩
  simpa [Real.sqrt_sq hy.1] using t (y^2) ⟨sq_nonneg _,by nlinarith [hy.1,hy.2]⟩
abbrev EvenApproximation := @theorem_P222L019

theorem theorem_P222L023 (p : ℝ[X]) : p.eval ((-1:ℝ)^2) = p.eval ((1:ℝ)^2) := by norm_num
abbrev EvenSeparationFails := @theorem_P222L023

theorem theorem_P222L025 (h : ContinuousOn F (Icc 0 Real.pi)) {ε : ℝ} (e : 0 < ε) :
    ∃ p : ℝ[X], ∀ y ∈ Icc 0 Real.pi, |p.eval (Real.cos y)-F y| < ε := by
  have q : ContinuousOn (fun y => F (Real.arccos y)) (Icc (-1) 1) :=
    h.comp Real.continuous_arccos.continuousOn fun y _ =>
      ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  obtain ⟨p,t⟩ := theorem_6_7_1 q e
  refine ⟨p,fun y hy => ?_⟩
  simpa [Real.arccos_cos hy.1 hy.2] using t (Real.cos y) ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
abbrev CosineApproximation := @theorem_P222L025

theorem theorem_P223L025 {U : Set ℂ} {H : ℂ → ℂ} (o : IsOpen U) (d : DifferentiableOn ℂ H U)
    {z : ℂ} (hz : z ∈ U) : AnalyticAt ℂ H z := d.analyticAt (o.mem_nhds hz)
abbrev HolomorphicTaylor := @theorem_P223L025

end Abbott.UnderstandingAnalysis.Chapter06
