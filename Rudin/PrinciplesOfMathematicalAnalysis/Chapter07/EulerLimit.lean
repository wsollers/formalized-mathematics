import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Euler
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.FinePartitions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open MeasureTheory
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {F : ℝ × X → X} {M δ : ℝ} {c : X} {v : ℝ → X}

local notation "J" => Icc (0:ℝ) 1
variable {u : ℕ → ℝ → X} {g : J → X} {k : ℕ → ℕ}

theorem exercise_7_25_selection (H : ∀ n, EulerData F c M n (u n)) :
    let y := fun n (t : J) => EulerPath c (u n) t
    UniformEquicontinuous y ∧ ∃ (k : ℕ → ℕ) (g : J → X), StrictMono k ∧ Continuous g ∧
      (∀ t, ‖g t‖ ≤ ‖c‖ + M) ∧ TendstoUniformly (fun n => y (k n)) g atTop := by
  intro y
  have P := (norm_nonneg _).trans ((H 0).2.1 0)
  have B (n) (t : J) : ‖y n t‖ ≤ ‖c‖ + M := exercise_7_25_bound (H n) t.2
  have E : UniformEquicontinuous y := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε he
    obtain ⟨δ,p,D⟩ := Chapter06.helper_budget M he
    refine ⟨δ,p,fun x z h i =>
      (exercise_7_25_lipschitz (H i).1 (H i).2.1 c x z).trans_lt ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h.le P).trans_lt D
  obtain ⟨_,k,g,K,T⟩ := theorem_7_25
    (fun t => ⟨‖c‖ + M + 1,fun n => (B n t).trans_lt (lt_add_one _)⟩) E
  refine ⟨E,k,g,K,T.continuous (Eventually.of_forall
    (fun n => E.equicontinuous.continuous (k n))).frequently,fun t => ?_,T⟩
  exact le_of_tendsto (T.tendsto_at t).norm (Eventually.of_forall fun n => B (k n) t)
noncomputable abbrev EulerSelection := @exercise_7_25_selection

theorem helper_rhs_uniform (C : ContinuousOn F (J ×ˢ (univ : Set X))) (c : X) (M : ℝ) :
    UniformContinuousOn F (J ×ˢ Metric.closedBall 0 (‖c‖+M)) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
    (C.mono (prod_mono Subset.rfl (subset_univ _)))
noncomputable abbrev UniformContinuityOnEulerBox := @helper_rhs_uniform

theorem exercise_7_25_rhs (C : ContinuousOn F (J ×ˢ (univ : Set X)))
    (H : ∀ n, EulerData F c M n (u n)) (B : ∀ t, ‖g t‖ ≤ ‖c‖ + M)
    (T : TendstoUniformly (fun n (t : J) => EulerPath c (u (k n)) t) g atTop) :
    TendstoUniformly (fun n (t : J) => F (t,EulerPath c (u (k n)) t))
      (fun t : J => F (t,g t)) atTop := by
  refine UniformContinuousOn.comp_tendstoUniformly ?_ ?_ (helper_rhs_uniform C c M) ?_
    (F := fun n (t : J) => (t.val,EulerPath c (u (k n)) t))
    (f := fun t : J => (t.val,g t))
  · exact fun n t => ⟨t.2,by simpa [Metric.mem_closedBall] using exercise_7_25_bound (H (k n)) t.2⟩
  · exact fun t => ⟨t.2,by simpa [Metric.mem_closedBall] using B t⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp T ε he] with n hn t
  exact max_lt (by simpa using he : dist t.val t.val < ε) (hn t)
noncomputable abbrev EulerRightSideLimit := @exercise_7_25_rhs

theorem exercise_7_25_residual (C : ContinuousOn F (J ×ˢ (univ : Set X)))
    (H : ∀ n, EulerData F c M n (u n)) :
    TendstoUniformlyOn (fun n t => u n t - F (t,EulerPath c (u n) t))
      (fun _ => 0) atTop J := by
  have T : Tendsto EulerStep atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (lt_add_one _).le)
      tendsto_natCast_atTop_atTop)
  have U : Tendsto (fun n => M * EulerStep n) atTop (𝓝 0) := by
    simpa using T.const_mul M
  have P := (norm_nonneg _).trans ((H 0).2.1 0)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨δ,p,D⟩ := Metric.uniformContinuousOn_iff.mp (helper_rhs_uniform C c M) ε he
  filter_upwards [T.eventually (gt_mem_nhds p),U.eventually (gt_mem_nhds p)] with n hn un t ht
  obtain ⟨r,hr,R,A⟩ := helper_sample (H n) ht
  rw [dist_comm,dist_zero_right,← dist_eq_norm,A]
  have W (z) (hz : z ∈ J) : (z,EulerPath c (u n) z) ∈ J ×ˢ Metric.closedBall (0:X) (‖c‖+M) :=
    ⟨hz,by simpa [Metric.mem_closedBall] using exercise_7_25_bound (H n) hz⟩
  exact D _ (W r hr) _ (W t ht) (max_lt (R.trans_lt hn)
    ((exercise_7_25_lipschitz (H n).1 (H n).2.1 c r t).trans_lt
      ((mul_le_mul_of_nonneg_left R P).trans_lt un)))
noncomputable abbrev EulerResidualLimit := @exercise_7_25_residual
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
