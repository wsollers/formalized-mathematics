import Tao.Analysis2.Chapter05.PeriodicContinuity
import Tao.Analysis2.Chapter03.CompleteFunctions

/-! Lemma 5.1.5 and Exercise 5.1.2 (PDF 109–110). Bound the norm
on the compact unit interval before translating to the full line.
For a uniform limit pass to the limit in the translation identities. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Filter Topology Chapter01 Chapter02 Chapter03

variable {f g : ℝ → ℂ} {F : ℕ → ℝ → ℂ}

theorem exercise_5_1_2_hint (hf : ContinuousPeriodic f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ M := by
  obtain ⟨a,ha⟩ := isCompact_Icc.bddAbove_image
    (hf.2.norm.continuousOn : ContinuousOn (fun t => ‖f t‖) (Icc (0:ℝ) 1))
  exact ⟨max 1 a,zero_lt_one.trans_le (le_max_left ..),
    fun x hx => (ha ⟨x,hx,rfl⟩).trans (le_max_right ..)⟩

abbrev BoundOnClosedUnitInterval := @exercise_5_1_2_hint

theorem lemma_5_1_5_a (hf : ContinuousPeriodic f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := exercise_5_1_2_hint hf
  refine ⟨M,hM,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := p109_l09 0 hf.1 x
  rw [zero_add] at hy
  rw [he]
  exact h y ⟨hy.1,hy.2.le⟩

abbrev ContinuousPeriodicBound := @lemma_5_1_5_a

theorem lemma_5_1_5_b (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (c : ℂ) :
    ContinuousPeriodic (f+g) ∧ ContinuousPeriodic (f-g) ∧
    ContinuousPeriodic (f*g) ∧ ContinuousPeriodic (fun x => c*f x) := by
  refine ⟨⟨⟨zero_lt_one,fun x => ?_⟩,hf.2.add hg.2⟩,
    ⟨⟨zero_lt_one,fun x => ?_⟩,hf.2.sub hg.2⟩,⟨⟨zero_lt_one,fun x => ?_⟩,hf.2.mul hg.2⟩,
    ⟨zero_lt_one,fun x => ?_⟩,continuous_const.mul hf.2⟩
  all_goals simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,hf.1.2,hg.1.2]

abbrev ContinuousPeriodicAlgebra := @lemma_5_1_5_b

theorem lemma_5_1_5_c (hF : ∀ n : ℕ, 0 < n → ContinuousPeriodic (F n))
    (h : UniformLimitIn dist F f) : ContinuousPeriodic f := by
  refine ⟨⟨zero_lt_one,fun x => ?_⟩,continuousBridge.mp
    (corollary_3_3_2 (distLaws ℂ) h (fun n hn => continuousBridge.mpr (hF n hn).2))⟩
  have ht := exercise_3_2_2_a (distLaws ℂ) h
  apply tendsto_nhds_unique (convergenceBridge.mp (ht (x+1)))
  apply (convergenceBridge.mp (ht x)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ((hF n hn).1.2 x).symm

abbrev UniformLimitContinuousPeriodic := @lemma_5_1_5_c

abbrev exercise_5_1_2 := And.intro (@lemma_5_1_5_a)
  (And.intro (@lemma_5_1_5_b) (@lemma_5_1_5_c))
abbrev VerifyContinuousPeriodicProperties := exercise_5_1_2

end

end Tao.Analysis2.Chapter05
