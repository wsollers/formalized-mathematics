import Zorich.MathematicalAnalysis1.Chapter06.SpecialFunctions
import Mathlib.Topology.Piecewise

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {x y : ℝ}

def residual := Function.update (fun t : ℝ => 1/log t-1/(t-1)) 1 (1/2)

lemma logarithmic_residual : ContinuousAt residual 1 := by
  apply continuousAt_update_same.mpr
  have P : ∀ᶠ t in 𝓝[≠] (1:ℝ), 0 < t ∧ t ≠ 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)).and self_mem_nhdsWithin
  have L : Tendsto (fun t : ℝ => log t/(t-1)) (𝓝[≠] 1) (𝓝 1) := by
    simpa [slope_fun_def_field] using hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log one_ne_zero)
  have A : Tendsto (fun t : ℝ => (t-1-log t)/(t-1)^2) (𝓝[≠] 1) (𝓝 (1/2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => 1-1/t) (g' := fun t => 2*(t-1))
    · filter_upwards [P] with t ht
      simpa [one_div,Pi.sub_def] using ((hasDerivAt_id' t).sub_const 1).sub (hasDerivAt_log ht.1.ne')
    · exact Eventually.of_forall fun t => by
        simpa [Pi.pow_def] using ((hasDerivAt_id' t).sub_const 1).pow 2
    · exact P.mono fun t ht => mul_ne_zero (by norm_num) (sub_ne_zero.mpr ht.2)
    · have C : ContinuousAt (fun t : ℝ => t-1-log t) 1 := by fun_prop (disch := norm_num)
      simpa using (C.continuousWithinAt (s := ({1} : Set ℝ)ᶜ)).tendsto
    · have C : ContinuousAt (fun t : ℝ => (t-1)^2) 1 := by fun_prop
      simpa using (C.continuousWithinAt (s := ({1} : Set ℝ)ᶜ)).tendsto
    have T : Tendsto (fun t : ℝ => 1/(2*t)) (𝓝[≠] 1) (𝓝 (1/2)) := by
      have C : ContinuousAt (fun t : ℝ => 1/(2*t)) 1 := by fun_prop (disch := norm_num)
      simpa using (C.continuousWithinAt (s := ({1} : Set ℝ)ᶜ)).tendsto
    apply T.congr'
    filter_upwards [P] with t ht
    field_simp [ht.1.ne',sub_ne_zero.mpr ht.2] <;> ring
  have Q := A.div L one_ne_zero
  rw [div_one] at Q
  apply Q.congr'
  filter_upwards [P] with t ht
  simp only [Pi.div_apply]
  field_simp [sub_ne_zero.mpr ht.2,log_ne_zero_of_pos_of_ne_one ht.1 ht.2] <;> ring

lemma logarithmic_left (h : y ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun t => 1/log t) (Icc 0 y) ∧
    (∫ t in (0:ℝ)..y, 1/log t) = (∫ t in (0:ℝ)..y, residual t)+log (1-y) := by
  have C := log_inverse_continuity.mono (show Icc 0 y ⊆ Ico (0:ℝ) 1 from
    fun t ht => ⟨ht.1,ht.2.trans_lt h.2⟩)
  have H : ContinuousOn (fun t : ℝ => 1/(t-1)) (Icc 0 y) :=
    continuousOn_const.div (by fun_prop) (fun _ ht => sub_ne_zero.mpr (ht.2.trans_lt h.2).ne)
  have E : EqOn residual (fun t => 1/log t-1/(t-1)) (uIcc 0 y) := by
    rw [uIcc_of_le h.1.le]; exact fun t ht => Function.update_of_ne (ht.2.trans_lt h.2).ne _ _
  refine ⟨C,?_⟩
  rw [integral_congr E,integral_sub (C.intervalIntegrable_of_Icc h.1.le)
    (H.intervalIntegrable_of_Icc h.1.le),integral_comp_sub_right (fun t : ℝ => 1/t),
    integral_one_div_of_neg (by norm_num) (by linarith [h.2]),
    show (y-1)/(0-1) = 1-y by ring,sub_add_cancel]

lemma logarithmic_right (h : 1 < y) (l : y < x) :
    ContinuousOn (fun t => 1/log t) (Icc y x) ∧
    (∫ t in y..x, 1/log t) = (∫ t in y..x, residual t)+log (x-1)-log (y-1) := by
  have C : ContinuousOn (fun t => 1/log t) (Icc y x) :=
    continuousOn_const.div (fun t ht => (continuousAt_log
      ((zero_lt_one.trans h).trans_le ht.1).ne').continuousWithinAt)
      (fun _ ht => (log_pos (h.trans_le ht.1)).ne')
  have H : ContinuousOn (fun t : ℝ => 1/(t-1)) (Icc y x) :=
    continuousOn_const.div (by fun_prop) (fun _ ht => sub_ne_zero.mpr (h.trans_le ht.1).ne')
  have E : EqOn residual (fun t => 1/log t-1/(t-1)) (uIcc y x) := by
    rw [uIcc_of_le l.le]; exact fun t ht => Function.update_of_ne (h.trans_le ht.1).ne' _ _
  refine ⟨C,?_⟩
  rw [integral_congr E,integral_sub (C.intervalIntegrable_of_Icc l.le)
    (H.intervalIntegrable_of_Icc l.le),integral_comp_sub_right (fun t : ℝ => 1/t),
    integral_one_div_of_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans l)),
    log_div (sub_pos.mpr (h.trans l)).ne' (sub_pos.mpr h).ne']; ring

-- 426:46-54 claim LogarithmicPrincipalValue | The residual tends to 1/2. The two log δ terms cancel under symmetric deletion; the left truncations alone have no finite limit.
theorem p426_l46 (h : 1 < x) :
    example_6_5_21 x ((∫ t in (0:ℝ)..x, residual t)+log (x-1)) ∧
    ∀ I, ¬ p425_l44 (fun t => 1/log t) 0 x 1 I := by
  have c : ContinuousOn residual (Icc 0 x) := by
    intro t ht
    rcases lt_trichotomy t 1 with l|e|l
    · have C : ContinuousWithinAt (fun t => 1/log t) (Icc 0 x) t :=
        (log_inverse_continuity t ⟨ht.1,l⟩).mono_of_mem_nhdsWithin
          (by
            filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds l)] with y u v
            exact ⟨u.1,v⟩)
      apply (C.sub (continuousAt_const.div (continuousAt_id.sub_const 1)
        (sub_ne_zero.mpr l.ne)).continuousWithinAt).congr_of_eventuallyEq
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds l)] with y hy
        exact Function.update_of_ne (ne_of_lt hy) _ _
      exact Function.update_of_ne l.ne _ _
    · subst t; exact logarithmic_residual.continuousWithinAt
    have D : ContinuousAt (fun y : ℝ => 1/log y-1/(y-1)) t :=
      (continuousAt_const.div (continuousAt_log (one_pos.trans l).ne') (log_pos l).ne').sub
        (continuousAt_const.div (continuousAt_id.sub_const 1) (sub_ne_zero.mpr l.ne'))
    exact (D.congr (by filter_upwards [lt_mem_nhds l] with y hy
                       exact (Function.update_of_ne (ne_of_gt hy) (1/2:ℝ) (fun t : ℝ => 1/log t-1/(t-1))).symm)).continuousWithinAt
  have A := (c.mono (Icc_subset_Icc_right h.le)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have B := (c.mono (Icc_subset_Icc_left zero_le_one)).intervalIntegrable_of_Icc (μ := volume) h.le
  have L := (rightLimit (localContinuous (a := 0) (ω := .finite 1) (show (0:ℝ) < 1 from one_pos)
    (c.mono fun t ht => ⟨ht.1,(show t < 1 from ht.2).le.trans h.le⟩)) A).2
  have U := (leftLimit h (fun t ht => corollary_6_1_1 ht.2
    (c.mono (Icc_subset_Icc_left (one_pos.trans ht.1).le))) B).2.2
  have id0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have N : Tendsto (fun d : ℝ => 1-d) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using id0.const_sub (1:ℝ),
      pos.mono fun _ hd => sub_lt_self _ hd⟩
  have P : Tendsto (fun d : ℝ => 1+d) (𝓝[>] 0) (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using id0.const_add (1:ℝ),
      pos.mono fun _ hd => lt_add_of_pos_right _ hd⟩
  constructor
  · refine .inr ⟨h,one_pos,h,fun t ht => corollary_6_1_1 ht.1 (logarithmic_left ht).1,
      fun t ht => corollary_6_1_1 ht.2 (logarithmic_right ht.1 ht.2).1,?_⟩
    rw [← integral_add_adjacent_intervals A B]
    apply (((L.comp N).add (U.comp P)).add_const _).congr'
    filter_upwards [N.eventually (later (a := 0) (ω := .finite 1) (show (0:ℝ) < 1 from one_pos)),
      P.eventually (earlier (α := .finite 1) h)] with d m n
    rw [(logarithmic_left ⟨m.1,m.2⟩).2,(logarithmic_right n.2 n.1).2,
      sub_sub_cancel,add_sub_cancel_left]
    unfold Function.comp p380_l77; ring
  rintro I ⟨J,K,F,_,_⟩
  apply not_tendsto_nhds_of_tendsto_atBot tendsto_log_nhdsGT_zero (J-(∫ t in (0:ℝ)..1, residual t))
  apply ((F.2.2.comp N).sub (L.comp N)).congr'
  filter_upwards [N.eventually (later (a := 0) (ω := .finite 1) (show (0:ℝ) < 1 from one_pos))] with d m
  simp only [Function.comp_apply,p380_l77,(logarithmic_left ⟨m.1,m.2⟩).2,sub_sub_cancel]
  ring

abbrev LogarithmicPrincipalValue := @p426_l46
end
end Zorich.MathematicalAnalysis1.Chapter06
