import Bartle.RealAnalysis.Chapter04.Infinite
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The reciprocal exponential and the two branches of its shifted reciprocal. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology Real

abbrev spike (x : ℝ) := Real.exp (1/x)
abbrev stepCurve (x : ℝ) := 1/(spike x+1)

theorem p125_l12 {t : ℝ} (ht : 0 < t) : 0 < t ∧ t < exp t :=
  ⟨ht,by linarith [Real.add_one_le_exp t]⟩

theorem p125_l15 (n : ℕ) (hn : 1 ≤ n) : (n:ℝ) < spike (reciprocal n) := by
  rw [spike,p114_l51.2]
  exact (p125_l12 (Nat.cast_pos.mpr hn)).2

theorem p125_l20 {x : ℝ} (hx : x < 0) : 0 < spike x ∧ spike x < -x := by
  have p : 0 < -x := neg_pos.mpr hx
  have t := (p125_l12 (show 0 < 1/(-x) by positivity)).2
  rw [show exp (1/(-x)) = 1/spike x by rw [div_neg,exp_neg,one_div (spike x)]] at t
  exact ⟨exp_pos _,(one_div_lt_one_div p (exp_pos _)).mp t⟩

theorem example_4_3_9_b : Tendsto spike (𝓝[>] 0) atTop :=
  tendsto_atTop_mono' _ (show (fun x : ℝ => 1/x) ≤ᶠ[𝓝[>] 0] spike from
    (eventually_mem_nhdsWithin).mono fun _ h => (p125_l12 (div_pos zero_lt_one h)).2.le)
      example_4_3_9_a.1

theorem example_4_3_4_b : ¬ definition_4_2_1 (Ioi 0) 0 spike ∧
    NoLimit (Ioi 0) 0 spike ∧ Has (Iio 0) 0 spike 0 := by
  have u := unboundedOfTop (rightAccum (le_refl (0:ℝ))) (f := spike)
    (by rw [rightRay]; exact example_4_3_9_b)
  refine ⟨u,fun ⟨_,t⟩ => u (theorem_4_2_2 (rightAccum le_rfl) t),?_⟩
  refine theorem_4_2_7 (leftAccum 0) (f := fun _ => 0) tendsto_const_nhds
    (h := fun x => -x) (by simpa using (inputLim (Iio 0) 0).neg) ?_
  exact fun _ hx _ => ⟨(p125_l20 hx).1.le,(p125_l20 hx).2.le⟩

theorem p125_l27 {x : ℝ} (hx : 0 < x) :
    0 < stepCurve x ∧ stepCurve x < 1/spike x ∧ 1/spike x < x :=
  ⟨by unfold stepCurve spike; positivity,
    one_div_lt_one_div_of_lt (exp_pos _) (lt_add_one _),
    (one_div_lt (exp_pos _) hx).mpr (p125_l12 (by positivity)).2⟩

theorem example_4_3_4_c : Has (Ioi 0) 0 stepCurve 0 ∧ Has (Iio 0) 0 stepCurve 1 ∧
    NoLimit {0}ᶜ 0 stepCurve := by
  have r : Has (Ioi 0) 0 stepCurve 0 :=
    theorem_4_2_7 (rightAccum le_rfl) (f := fun _ => 0) tendsto_const_nhds (inputLim _ _)
      fun _ hx _ => ⟨(p125_l27 hx).1.le,((p125_l27 hx).2.1.trans (p125_l27 hx).2.2).le⟩
  have l : Has (Iio 0) 0 stepCurve 1 := by
    change Tendsto (fun x => 1/(spike x+1)) _ _
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1:ℝ))).div
      (example_4_3_4_b.2.2.add_const 1) (by norm_num)
  refine ⟨r,l,?_⟩
  rintro ⟨L,h⟩
  have a := theorem_4_1_5 (rightAccum le_rfl) r
    (h.mono_left (narrow (fun _ hx => ne_of_gt hx)))
  have b := theorem_4_1_5 (leftAccum 0) l (h.mono_left (narrow (fun _ hx => ne_of_lt hx)))
  exact zero_ne_one (a.trans b.symm)

theorem figure_4_3_1 :
    StrictAntiOn spike (Ioi 0) ∧ StrictAntiOn spike (Iio 0) ∧
    (∀ x > 0, 1 < spike x) ∧ (∀ x < 0, 0 < spike x ∧ spike x < 1) ∧
    Tendsto spike atTop (𝓝 1) ∧ Tendsto spike atBot (𝓝 1) := by
  refine ⟨fun x hx y hy h => exp_lt_exp.mpr ((figure_4_3_4 0).2.1 hx hy h),
    fun x hx y hy h => exp_lt_exp.mpr ((figure_4_3_4 0).2.2 hx hy h),
    fun _ hx => one_lt_exp_iff.mpr (div_pos zero_lt_one hx),
    fun _ hx => ⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_pos_of_neg zero_lt_one hx)⟩,?_,?_⟩
  · change Tendsto (fun x : ℝ => exp (1/x)) _ _
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).rexp
  · change Tendsto (fun x : ℝ => exp (1/x)) _ _
    simpa [one_div] using (tendsto_inv_atBot_zero (𝕜 := ℝ)).rexp

theorem figure_4_3_2 :
    StrictMonoOn stepCurve (Ioi 0) ∧ StrictMonoOn stepCurve (Iio 0) ∧
    (∀ x > 0, 0 < stepCurve x ∧ stepCurve x < 1/2) ∧
    (∀ x < 0, 1/2 < stepCurve x ∧ stepCurve x < 1) ∧
    Tendsto stepCurve atTop (𝓝 (1/2)) ∧ Tendsto stepCurve atBot (𝓝 (1/2)) := by
  have p (x : ℝ) : 0 < spike x+1 := add_pos (exp_pos _) zero_lt_one
  obtain ⟨hr,hl,r,l,t,u⟩ := figure_4_3_1
  refine ⟨fun _ hx y hy h => one_div_lt_one_div_of_lt (p y) (by linarith [hr hx hy h]),
    fun _ hx y hy h => one_div_lt_one_div_of_lt (p y) (by linarith [hl hx hy h]),
    fun x hx => ⟨(p125_l27 hx).1,one_div_lt_one_div_of_lt (by norm_num) (by linarith [r x hx])⟩,
    fun x hx => ⟨one_div_lt_one_div_of_lt (p x) (by linarith [(l x hx).2]),
      (div_lt_iff₀ (p x)).mpr (by linarith [(l x hx).1])⟩,?_,?_⟩
  · convert (tendsto_const_nhds (x := (1:ℝ))).div (t.add_const 1) (by norm_num) using 2
    all_goals first | rfl | norm_num
  · convert (tendsto_const_nhds (x := (1:ℝ))).div (u.add_const 1) (by norm_num) using 2
    all_goals first | rfl | norm_num

abbrev ExponentialDominatesInput := @p125_l12
abbrev ExponentialAlongReciprocals := @p125_l15
abbrev ExponentialLeftBound := @p125_l20
abbrev ExponentialRightInfinity := @example_4_3_9_b
abbrev ExponentialUnequalSides := @example_4_3_4_b
abbrev ShiftedReciprocalBound := @p125_l27
abbrev ShiftedReciprocalSides := @example_4_3_4_c
abbrev ReciprocalExponentialGraph := @figure_4_3_1
abbrev ShiftedReciprocalGraph := @figure_4_3_2

end
end Bartle.RealAnalysis.Chapter04
