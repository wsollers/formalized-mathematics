import Trench.IntroductionToRealAnalysis.Chapter03.Primitives

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Real

theorem example_3_3_1 :
    let f := fun x : ℝ => if x ≤ 1 then x else x+1
    let F := area f 0
    RI f 0 2 ∧ ContinuousOn F (Icc 0 2) ∧
    (∀ x ∈ Icc (0:ℝ) 1, F x = x^2/2 ∧ HasDerivWithinAt F x (Icc 0 1) x) ∧
    (∀ x ∈ Icc (1:ℝ) 2, F x = x^2/2+x-1 ∧ HasDerivWithinAt F (x+1) (Icc 1 2) x) ∧
    ¬ DifferentiableAt ℝ F 1 ∧ ¬ ContinuousWithinAt f (Icc 0 2) 1 := by
  intro f F
  have h : Monotone f := by
    intro x y h
    unfold f; split_ifs <;> linarith
  have i := exercise_5_2_14_a (by norm_num : (0:ℝ) ≤ 2) (h.monotoneOn _)
  have A (x : ℝ) : HasDerivAt (fun t => t^2/2) x x := by
    convert! ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    ring
  have B (x : ℝ) : HasDerivAt (fun t => t^2/2+t-1) (x+1) x :=
    ((A x).add (hasDerivAt_id' x)).sub_const 1
  have L : EqOn F (fun t => t^2/2) (Icc 0 1) := by
    intro x hx
    have w := theorem_3_3_12 (F := fun t => t^2/2) (by fun_prop)
      (fun t ht => by rw [show f t = t from if_pos (ht.2.le.trans hx.2)]; exact A t)
      (exercise_5_2_14_a hx.1 (h.monotoneOn _))
    simpa [F] using w
  have R : EqOn F (fun t => t^2/2+t-1) (Icc 1 2) := by
    intro x hx
    have w := theorem_3_3_12 (F := fun t => t^2/2+t-1) (by fun_prop)
      (fun t ht => by rw [show f t = t+1 from if_neg ht.1.not_ge]; exact B t)
      (exercise_5_2_14_a hx.1 (h.monotoneOn _))
    have l := L (right_mem_Icc.mpr zero_le_one)
    unfold F at *
    rw [(theorem_3_3_9 (exercise_5_2_14_a zero_le_one (h.monotoneOn _))
      (exercise_5_2_14_a hx.1 (h.monotoneOn _))).2,w,l]; ring
  have d (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt F x (Icc 0 1) x :=
    (A x).hasDerivWithinAt.congr L (L hx)
  have e (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivWithinAt F (x+1) (Icc 1 2) x :=
    (B x).hasDerivWithinAt.congr R (R hx)
  have N : ¬ DifferentiableAt ℝ F 1 := by
    intro D
    have u := right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
    have v := left_mem_Icc.mpr (show (1:ℝ) ≤ 2 by norm_num)
    have l := ((d 1 u).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 u)).symm.trans (D.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 u))
    have r := ((e 1 v).derivWithin (uniqueDiffOn_Icc one_lt_two 1 v)).symm.trans (D.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_lt_two 1 v))
    linarith
  exact ⟨i,(theorem_5_3_3 i).1,fun _ hx => ⟨L hx,d _ hx⟩,fun _ hx => ⟨R hx,e _ hx⟩,N,
    fun C => N (((theorem_5_3_3 i).2 1 ⟨zero_le_one,one_le_two⟩ C).hasDerivAt
      (Icc_mem_nhds zero_lt_one one_lt_two)).differentiableAt⟩
abbrev JoinedParabolasWithDistinctSlopes := example_3_3_1 -- 152:3-58

theorem example_3_3_2 :
    area (fun x => (1-2*x^2)/√(1-x^2)) (-(1/√2)) (1/√2) = 1 := by
  let c := π/4
  let f := fun x : ℝ => (1-2*x^2)/√(1-x^2)
  have P := pi_pos
  have e : -c ≤ c := by unfold c; linarith
  have S : Icc (-c) c ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc (by unfold c; linarith) (by unfold c; linarith)
  have D : MapsTo sin (Icc (-c) c) (Icc (sin (-c)) (sin c)) := fun x hx =>
    ⟨strictMonoOn_sin.monotoneOn (S (left_mem_Icc.mpr e)) (S hx) hx.1,
      strictMonoOn_sin.monotoneOn (S hx) (S (right_mem_Icc.mpr e)) hx.2⟩
  have H : ContinuousOn f (Icc (sin (-c)) (sin c)) := by
    intro x hx
    have B : 0 < 1-x^2 := by
      rw [sin_neg] at hx
      have h : sin c < 1 := by
        rw [← sin_pi_div_two]
        exact strictMonoOn_sin (S (right_mem_Icc.mpr e))
          (right_mem_Icc.mpr (by linarith)) (by unfold c; linarith)
      nlinarith [hx.1,hx.2]
    unfold f
    fun_prop (disch := positivity)
  have W := theorem_3_3_17 (fun t _ => (hasDerivAt_sin t).hasDerivWithinAt)
    (lemma_5_2_7 e continuous_cos.continuousOn) D H
  have K := p188_l43 W.1 (g := fun t => cos (2*t)) (fun t ht => by
    have q := cos_pos_of_mem_Ioo (x := t) (by unfold c at ht; constructor <;> linarith [ht.1,ht.2])
    unfold f
    dsimp only
    rw [show 1-sin t^2 = cos t^2 by linarith [sin_sq_add_cos_sq t],sqrt_sq q.le,
      div_mul_cancel₀ _ q.ne',cos_two_mul_eq_one_sub])
  have T : sin c = 1/√2 := by
    rw [show c = π/4 from rfl,sin_pi_div_four]
    field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change area f _ _ = _
  rw [← T,← sin_neg,← W.2,← K.2,primitive e (by fun_prop) (F := fun t => sin (2*t)/2)]
  · rw [show 2*c = π/2 by unfold c; ring,mul_neg,show 2*c = π/2 by unfold c; ring,
      sin_neg,sin_pi_div_two]; norm_num
  intro t _
  convert! (((hasDerivAt_id' t).const_mul 2).sin.div_const 2) using 1
  ring
abbrev SineChangeReducesToDoubleAngle := example_3_3_2 -- 156:15-65

end Trench.IntroductionToRealAnalysis.Chapter03
