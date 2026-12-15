import Bridger.RealAnalysisConstructive.Chapter06.Patching
import Bridger.RealAnalysisConstructive.Chapter04.Oscillation

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05
variable {f : ℝ → ℝ} {a b c d e p w : ℝ}

theorem exercise_6_3_6_counterexample : (2:ℝ) < 5/2 ∧ ¬ ∃ z : ℝ, z^2 = (-1:ℝ)^5 := by
  exact ⟨by norm_num,by simpa only [show (-1:ℝ)^5 = -1 by norm_num] using p173_l40_counterexample⟩

def waveSlope (p x : ℝ) := p*wave (p-1) x-x^(p-2)*cos (1/x)

theorem exercise_6_3_6_corrected (h : 2 < p) (a : ℝ) : UD (wave p) (waveSlope p) (Icc (-a) a) := by
  have k : 0 < p-2 := by linarith
  have l : 0 < p-1 := by linarith
  have z : waveSlope p 0 = 0 := by simp [waveSlope,wave,zero_rpow k.ne']
  apply compactD
  · intro x _
    by_cases n : x = 0
    · subst x
      rw [z,p202_l04]
      have u := ((p173_l41 l).2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rw [(p173_l41 l).1] at u
      apply u.congr'
      filter_upwards [self_mem_nhdsWithin] with x i
      change x ≠ 0 at i
      simp [wave,rpow_sub_one i]; ring
    · unfold waveSlope wave
      apply ((hasDerivAt_rpow_const (p := p) (.inl n)).mul
        (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) n).sin)).congr_deriv
      simp only [Pi.div_apply,one_div,show p-2 = p-1-1 by ring,rpow_sub_one n]
      field_simp <;> ring
  · have U : Continuous (fun x : ℝ => x^(p-2)*cos (1/x)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases n : x = 0
      · subst x
        rw [ContinuousAt,zero_rpow k.ne',zero_mul]
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        refine squeeze_zero (g := fun t : ℝ => ‖t^(p-2)‖) (fun _ => norm_nonneg _) (fun t => ?_) ?_
        · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
            (show ‖cos (1/t)‖ ≤ 1 from abs_cos_le_one _))
        · simpa [zero_rpow k.ne'] using ((continuous_rpow_const k.le).norm.tendsto 0)
      · exact (continuous_rpow_const k.le).continuousAt.mul
          (continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id n))
    exact ((continuous_const.mul (p173_l41 l).2).sub U).continuousOn

theorem exercise_6_3_8_hint (o : a ≤ b) (k : 0 < w) (c : ℝ) :
    area (fun t => c*sin (w*t)) a b = c/w*(cos (w*a)-cos (w*b)) := by
  have D : UD (fun t => -c/w*cos (w*t)) (fun t => c*sin (w*t)) (Icc a b) := by
    apply compactD _ (by fun_prop)
    intro t _
    apply (((hasDerivAt_id' t).const_mul w).cos.const_mul (-c/w)).congr_deriv
    field_simp <;> ring
  rw [corollary_6_3_6 ordConnected_Icc D (left_mem_Icc.mpr o) (right_mem_Icc.mpr o)]; ring

theorem exercise_6_3_8_mesh (o : a ≤ b) (u : UC f (Icc a b)) (r : Radius f (Icc a b) e d)
    {n : ℕ} {P : ℕ → ℝ} (m : Partition a b n P) (t : Short P n d) (k : 0 < w) :
    |area (fun x => f x*sin (w*x)) a b| ≤ e*(b-a)+(∑ i ∈ Finset.range n, 2*|f (P i)|)/w := by
  let g (x : ℝ) := f x*sin (w*x)
  have C : ContinuousOn g (Icc a b) := (ucCont u).mul (by fun_prop)
  have H := corollary_5_2_2 ordConnected_Icc (contUC C) P n (fun _ l => node m l)
  rw [m.1,m.2.1] at H
  rw [H,← p183_l70 m,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i l
  have I := Finset.mem_range.mp l
  have O := m.2.2 i I
  let v (x : ℝ) := f (P i)*sin (w*x)
  have V : ContinuousOn v (Icc (P i) (P (i+1))) := by unfold v; fun_prop
  have A := areaBound (f := fun x => g x-v x) O ((C.mono (cell m I)).sub V) (B := e) (by
    intro x j
    dsimp only [g,v]
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (r.2 _ (cell m I j) _ (node m I.le) (by
        rw [abs_of_nonneg (sub_nonneg.mpr j.1)]
        have T := t i I; unfold stepSize at T; linarith [j.2])))
  rw [areaSub O (C.mono (cell m I)) V] at A
  have B : |area v (P i) (P (i+1))| ≤ 2*|f (P i)|/w := by
    rw [exercise_6_3_8_hint O k,abs_mul,abs_div,abs_of_pos k]
    have L := abs_sub (cos (w*P i)) (cos (w*P (i+1)))
    calc
      _ ≤ |f (P i)|/w*2 := by gcongr; linarith [abs_cos_le_one (w*P i),abs_cos_le_one (w*P (i+1))]
      _ = _ := by ring
  have Z := abs_sub_le (area g (P i) (P (i+1))) (area v (P i) (P (i+1))) 0
  simp only [sub_zero] at Z
  unfold stepSize; linarith

theorem exercise_6_3_8 (o : a ≤ b) (u : UC f (Icc a b)) :
    Tendsto (fun w => area (fun x => f x*sin (w*x)) a b) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e p
  have K : 0 < 2*(b-a+1) := by linarith
  obtain ⟨d,r⟩ := u _ (div_pos p K)
  obtain ⟨_,m,t⟩ := p184_l38 o r.1
  let B := ∑ i ∈ Finset.range (meshCount a b d), 2*|f (grid a b (meshCount a b d) i)|
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (B/(e/2))] with w k l
  rw [Real.dist_eq,sub_zero]
  apply (exercise_6_3_8_mesh o u r m t k).trans_lt
  have L : B/w < e/2 := (div_lt_iff₀ k).mpr (by linarith [(div_lt_iff₀ (half_pos p)).mp l])
  have H : e/(2*(b-a+1))*(b-a) < e/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ K]
    nlinarith
  exact (add_lt_add H L).trans_eq (add_halves e)

abbrev NegativeHalfPower := @exercise_6_3_6_counterexample
abbrev WaveDerivative := @exercise_6_3_6_corrected
abbrev ConstantSineIntegral := @exercise_6_3_8_hint
abbrev SineMeshEstimate := @exercise_6_3_8_mesh
abbrev RiemannLebesgue := @exercise_6_3_8

end
end Bridger.RealAnalysisConstructive.Chapter06
