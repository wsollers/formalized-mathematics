import Bartle.RealAnalysis.Chapter06.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
variable {I : Set ℝ} {a b c : ℝ} {f D : ℝ → ℝ}

abbrev basin (x : ℝ) := 2*x^4 + x^4*sin (1/x)
abbrev tilt (x : ℝ) := x+2*ripple x

theorem basinSlope (x : ℝ) : HasDerivAt basin
    (4*x^3*(2+sin (1/x))-x^2*cos (1/x)) x := by
  have d := ((hasDerivAt_pow 4 x).const_mul 2).add ((p170_l55 x).mul (example_6_1_7_e x))
  have e : basin = fun t => 2*t^4 + t^2*ripple t := by funext t; unfold basin ripple; ring
  rw [e]
  convert d using 1
  all_goals first | rfl | (unfold ripple; split_ifs <;> first | subst x; norm_num | norm_num; ring)

theorem tiltSlope (x : ℝ) (p : x ≠ 0) :
    HasDerivAt tilt (1+4*x*sin (1/x)-2*cos (1/x)) x := by
  convert (hasDerivAt_id' x).add ((example_6_1_7_e x).const_mul 2) using 1
  all_goals first | rfl | (rw [if_neg p]; ring)

theorem phaseZero (n : ℕ) (p : 0 < n) :
    0 < turn 0 n ∧ sin (1/turn 0 n) = 0 ∧ cos (1/turn 0 n) = 1 := by
  exact ⟨by unfold turn; positivity,by simpa [turn] using sin_add_nat_mul_two_pi 0 n,hint_4_2_4.2.1 n⟩

theorem phasePeak (n : ℕ) :
    0 < peakPhase n ∧ sin (1/peakPhase n) = 1 ∧ cos (1/peakPhase n) = 0 := by
  exact ⟨by unfold peakPhase; positivity,p115_l42.2 n,cos_eq_zero_iff_sin_eq.mpr (.inl (p115_l42.2 n))⟩

theorem hint_6_2_9_a :
    (∀ x : ℝ, x ≠ 0 → 0 < basin x) ∧ ∀ n : ℕ, 0 < deriv basin (peakPhase n) := by
  constructor
  · intro x hx
    have a : 0 < 2+sin (1/x) := by linarith [(abs_le.mp (abs_sin_le_one (1/x))).1]
    unfold basin
    nlinarith [mul_pos (show 0 < x^4 from by positivity) a]
  intro n
  obtain ⟨i,j,k⟩ := phasePeak n
  rw [(basinSlope _).deriv,j,k,mul_zero,sub_zero]
  positivity

theorem hint_6_2_9 (n : ℕ) (p : 2 ≤ n) :
    deriv basin (turn 0 n) < 0 ∧ 0 < deriv basin (peakPhase n) ∧
    deriv basin (-turn 0 n) < 0 ∧ 0 < deriv basin (-turn π n) := by
  obtain ⟨u,v,w⟩ := phaseZero n (by omega)
  have N : 2 ≤ (n:ℝ) := by exact_mod_cast p
  have B : turn 0 n < 1/8 := by
    unfold turn; apply one_div_lt_one_div_of_lt (by norm_num); nlinarith [pi_gt_three]
  have A : 0 < turn π n := by unfold turn; positivity
  have C : turn π n < 1/8 := by
    unfold turn; apply one_div_lt_one_div_of_lt (by norm_num); nlinarith [pi_gt_three]
  have W := hint_4_2_4.2.2.2 n
  have V : sin (1/turn π n) = 0 := sin_eq_zero_iff_cos_eq.mpr (.inr W)
  refine ⟨?_,hint_6_2_9_a.2 n,?_,?_⟩ <;>
    simp only [(basinSlope _).deriv,div_neg,sin_neg,cos_neg,v,w,W,V]
  · nlinarith [mul_pos (sq_pos_of_pos u) (show 0 < 1-8*turn 0 n by linarith)]
  · nlinarith [pow_pos u 3,sq_pos_of_pos u]
  nlinarith [mul_pos (sq_pos_of_pos A) (show 0 < 1-8*turn π n by linarith)]

theorem exercise_6_2_9 : Differentiable ℝ basin ∧ IsMinOn basin univ 0 ∧
    ∀ s ∈ 𝓝 (0:ℝ), ∀ σ ∈ ({-1,1} : Set ℝ),
      (∃ x ∈ s, 0 < σ*x ∧ deriv basin x < 0) ∧ (∃ x ∈ s, 0 < σ*x ∧ 0 < deriv basin x) := by
  refine ⟨fun x => (basinSlope x).differentiableAt,fun x _ => ?_,fun s hs σ h => ?_⟩
  · by_cases e : x = 0
    · subst x; exact (show basin 0 ≤ basin 0 from le_rfl)
    simpa [basin] using (hint_6_2_9_a.1 x e).le
  have t := hint_4_2_4.1.1
  obtain ⟨n,hn,a,b,c,d⟩ := ((eventually_ge_atTop 2).and ((t.eventually hs).and
    ((p115_l42.1.1.eventually hs).and (((show Tendsto (fun n => -turn 0 n) atTop (𝓝 0) by
      simpa using t.neg).eventually hs).and ((show Tendsto (fun n => -turn π n) atTop (𝓝 0) by
        simpa using hint_4_2_4.2.2.1.1.neg).eventually hs))))).exists
  obtain ⟨U,V,W,Z⟩ := hint_6_2_9 n hn
  have u := (phaseZero n (by omega)).1
  rcases h with rfl|rfl
  · exact ⟨⟨_,c,by simpa using u,W⟩,⟨_,d,by simp; positivity,Z⟩⟩
  exact ⟨⟨_,a,by simpa using u,U⟩,⟨_,b,by simpa using (phasePeak n).1,V⟩⟩

theorem hint_6_2_10 (n : ℕ) (h : 0 < n) : deriv tilt (turn 0 n) < 0 ∧
    0 < deriv tilt (peakPhase n) := by
  obtain ⟨u,v,w⟩ := phaseZero n h
  obtain ⟨i,j,k⟩ := phasePeak n
  rw [(tiltSlope _ u.ne').deriv,(tiltSlope _ i.ne').deriv,v,w,j,k]
  constructor <;> linarith

theorem exercise_6_2_10 : HasDerivAt tilt 1 0 ∧ ∀ s ∈ 𝓝 (0:ℝ),
    (∃ x ∈ s, deriv tilt x < 0) ∧ (∃ x ∈ s, 0 < deriv tilt x) ∧
    ¬ MonotoneOn tilt s ∧ ¬ AntitoneOn tilt s := by
  refine ⟨by simpa [tilt,Pi.add_def] using (hasDerivAt_id' (0:ℝ)).add ((example_6_1_7_e 0).const_mul 2),
    fun s hs => ?_⟩
  obtain ⟨n,p,a,b⟩ := ((eventually_gt_atTop 0).and
    ((hint_4_2_4.1.1.eventually (interior_mem_nhds.mpr hs)).and
      (p115_l42.1.1.eventually (interior_mem_nhds.mpr hs)))).exists
  obtain ⟨v,w⟩ := hint_6_2_10 n p
  refine ⟨⟨_,interior_subset a,v⟩,⟨_,interior_subset b,w⟩,fun m => v.not_ge ?_,fun m => w.not_ge ?_⟩
  · rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp a)]; exact m.derivWithin_nonneg
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp b)]; exact m.derivWithin_nonpos

theorem exercise_6_2_11 : UniformContinuousOn sqrt (Icc 0 1) ∧ DifferentiableOn ℝ sqrt (Ioo 0 1) ∧
    ¬ BddAbove (deriv sqrt '' Ioo 0 1) := by
  refine ⟨isCompact_Icc.uniformContinuousOn_of_continuous continuous_sqrt.continuousOn,
    fun x hx => (exercise_6_1_1_c hx.1).differentiableAt.differentiableWithinAt,?_⟩
  rintro ⟨b,h⟩
  let t := 1/(2*(|b|+1))
  have p : 0 < t := by unfold t; positivity
  have q : t < 1 := by unfold t; rw [div_lt_one (by positivity)]; linarith [abs_nonneg b]
  have H := h (mem_image_of_mem (deriv sqrt) (show t^2 ∈ Ioo (0:ℝ) 1 from ⟨by positivity,by nlinarith⟩))
  rw [(exercise_6_1_1_c (by positivity : 0 < t^2)).deriv,sqrt_sq p.le,
    show 1/(2*t) = |b|+1 by unfold t; field_simp] at H
  linarith [le_abs_self b]

def stepAt (x : ℝ) : ℝ := if x < 0 then 0 else 1
theorem exercise_6_2_12_a : ¬ ∃ f, ∀ x, HasDerivAt f (stepAt x) x := by
  rintro ⟨f,h⟩
  obtain ⟨x,_,e⟩ := theorem_6_2_12 (show (-1:ℝ) ≤ 1 by norm_num)
    (D := stepAt) (fun x _ => (h x).hasDerivWithinAt) (k := 1/2) (Or.inl (by norm_num [stepAt]))
  unfold stepAt at e; split at e <;> norm_num at e

theorem exercise_6_2_12_b :
    ∃ f g : ℝ → ℝ, (∀ x ≠ 0, HasDerivAt f (stepAt x) x ∧ HasDerivAt g (stepAt x) x) ∧
    ¬ ∃ c, ∀ x ≠ 0, f x = g x+c := by
  let F := fun (k x : ℝ) => if x < 0 then 0 else x+k
  have H (k x : ℝ) (h : x ≠ 0) : HasDerivAt (F k) (stepAt x) x := by
    rcases h.lt_or_gt with l|l
    · rw [stepAt,if_pos l]
      exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ((gt_mem_nhds l).mono fun _ u => if_pos u)
    rw [stepAt,if_neg l.not_gt]
    exact ((hasDerivAt_id' x).add_const k).congr_of_eventuallyEq
      ((lt_mem_nhds l).mono fun _ u => if_neg (not_lt.mpr (le_of_lt u)))
  refine ⟨F 0,F 1,fun x h => ⟨H 0 x h,H 1 x h⟩,?_⟩
  rintro ⟨c,h⟩
  have p := h (-1) (by norm_num); have q := h 1 one_ne_zero
  norm_num [F] at p q; linarith

theorem exercise_6_2_13 (i : OrdConnected I) (h : Relative f D I) (p : ∀ x ∈ I, 0 < D x) :
    StrictMonoOn f I := by
  intro x hx y hy l
  obtain ⟨z,hz,e⟩ := segment i h hx hy l
  rw [← sub_pos,e]; exact mul_pos (p z hz) (sub_pos.mpr l)

theorem exercise_6_2_14 (i : OrdConnected I) (h : Relative f D I) (p : ∀ x ∈ I, D x ≠ 0) :
    (∀ x ∈ I, 0 < D x) ∨ ∀ x ∈ I, D x < 0 := by
  by_contra! H
  obtain ⟨⟨x,hx,u⟩,y,hy,v⟩ := H
  obtain ⟨z,hz,e⟩ := (p186_l09 i h).out (mem_image_of_mem D hx) (mem_image_of_mem D hy)
    (show (0:ℝ) ∈ Icc (D x) (D y) from ⟨u,v⟩)
  exact p z hz e

theorem exercise_6_2_15 (i : OrdConnected I) (h : Relative f D I) (p : Bounded D I) : Lip f I := by
  obtain ⟨K,q,w⟩ := p
  refine ⟨K,q,fun x hx y hy => ?_⟩
  wlog l : y ≤ x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]; exact this y hy x hx (le_of_not_ge l)
  rcases l.eq_or_lt with rfl|l
  · simp
  obtain ⟨z,hz,e⟩ := segment i h hy hx l
  rw [e,abs_mul]; exact mul_le_mul_of_nonneg_right (w z hz) (abs_nonneg _)

abbrev StrictBasinAndPeaks := @hint_6_2_9_a
abbrev BasinPhases := @hint_6_2_9
abbrev OscillatingMinimum := @exercise_6_2_9
abbrev TiltPhases := @hint_6_2_10
abbrev PositiveButNotIncreasing := @exercise_6_2_10
abbrev UniformButSteep := @exercise_6_2_11
abbrev NoStepPrimitive := @exercise_6_2_12_a
abbrev DistinctStepPrimitives := @exercise_6_2_12_b
abbrev PositiveSlopeStrict := @exercise_6_2_13
abbrev ConstantDerivativeSign := @exercise_6_2_14
abbrev BoundedDerivativeLipschitz := @exercise_6_2_15

end
end Bartle.RealAnalysis.Chapter06
