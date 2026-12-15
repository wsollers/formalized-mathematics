import Bridger.RealAnalysisConstructive.Chapter05.IntegralTest
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology MeasureTheory Real Chapter04

variable {a b c s L : ℝ} {f : ℝ → ℝ}

def OpenRay (f : ℝ → ℝ) (a L : ℝ) := LocalUC f (Ioi a) ∧
  ∃ b > a, ∃ x y, Starts f a b x ∧ Upper f b y ∧ L = x+y

theorem corollary_5_3_23_1 (k : LocalUC f (Ioi a)) (h : OpenRay (fun x => |f x|) a L) :
    ∃ M, OpenRay f a M := by
  obtain ⟨u,b,o,x,y,t,r,_⟩ := h
  have z : Converges (𝓝[>] a) (area (fun x => |f x|) b) :=
    ⟨-x,t.neg.congr' (Eventually.of_forall fun v => (areaFlip _ v b).symm)⟩
  obtain ⟨X,w⟩ := dominated ordConnected_Ioi k u o self_mem_nhdsWithin (fun _ _ => le_rfl) z
  obtain ⟨Y,v⟩ := dominated ordConnected_Ioi k u o (Ioi_mem_atTop _) (fun _ _ => le_rfl)
    (l := atTop) ⟨_,r⟩
  exact ⟨_,k,b,o,-X,Y,w.neg.congr' (Eventually.of_forall fun v => (areaFlip _ b v).symm),v,rfl⟩
abbrev OpenRayAbsoluteConvergence := @corollary_5_3_23_1

def signFault (x : ℝ) := if x = 0 then -1 else (1+x^2)⁻¹

theorem corollary_5_3_23_2_counterexample :
    LocalUC signFault (Ioi 0) ∧ (∃ L, Whole (fun x => |signFault x|) L) ∧
      ¬ ∃ L, Whole signFault L := by
  have c : Continuous (fun x : ℝ => (1+x^2)⁻¹) :=
    (by fun_prop : Continuous (fun x : ℝ => 1+x^2)).inv₀ fun x => by positivity
  have r : EqOn signFault (fun x => (1+x^2)⁻¹) (Ioi 0) :=
    fun _ i => if_neg (ne_of_gt i)
  refine ⟨localOfCont ordConnected_Ioi (c.continuousOn.congr r),?_,?_⟩
  · have e : (fun x => |signFault x|) = fun x => (1+x^2)⁻¹ := by
      funext x; by_cases i : x = 0
      · simp [signFault,i]
      · simp [signFault,i,abs_of_pos (show 0 < (1+x^2)⁻¹ by positivity)]
    rw [e]
    exact wholeOfIntegrable (localOfCont ordConnected_univ c.continuousOn) integrable_inv_one_add_sq
  · rintro ⟨_,h,_⟩
    obtain ⟨d,q,w⟩ := h (mem_univ 0) (mem_univ 1) 1 one_pos
    let x := min (d/2) 1
    have p : 0 < x := lt_min (half_pos q) one_pos
    have z := w x ⟨p.le,min_le_right _ _⟩ 0 ⟨le_rfl,zero_le_one⟩
      (by rw [sub_zero,abs_of_pos p]; exact (min_le_left _ _).trans_lt (half_lt_self q))
    rw [show signFault x = (1+x^2)⁻¹ from if_neg p.ne',
      show signFault 0 = -1 from if_pos rfl,sub_neg_eq_add] at z
    have t : 0 < (1+x^2)⁻¹ := by positivity
    linarith [le_abs_self ((1+x^2)⁻¹+1)]
abbrev MissingLeftRegularity := @corollary_5_3_23_2_counterexample

lemma normEscape : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
  change Tendsto (norm : ℝ → ℝ) _ _
  exact (tendsto_norm_cocompact_atTop (E := ℝ))

lemma vanishesUniform (c : Continuous f) (h : Tendsto f (cocompact ℝ) (𝓝 0)) : UC f univ :=
  p156_l04.mpr (uniformContinuousOn_univ.mpr (c.uniformContinuous_of_tendsto_cocompact h))

lemma atBothEnds (c : Continuous f)
    (h : ∀ᶠ r : ℝ in atTop, ∀ x : ℝ, |x| = r → |f x| ≤ 1/r^2) :
    UC f univ ∧ AbsolutelyIntegrable f := by
  have z : Tendsto (fun r : ℝ => 1/r^2) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have u : LocalUC f univ := localOfCont ordConnected_univ c.continuousOn
  have rightHalf (g : ℝ → ℝ) (k : Continuous g) (w : ∀ᶠ x in atTop, |g x| ≤ invSq x) :
      AtRight (fun x => |g x|) 0 := by
    have m := localOfCont (ordConnected_Ici (a := (0:ℝ))) k.abs.continuousOn
    apply (lemma_5_3_12 m zero_le_one).1.mp
    exact dominatedEventually (localRestrict m (Ici_subset_Ici.mpr zero_le_one))
      (invSqLocal one_pos) (by simpa only [abs_abs] using w) exercise_5_3_5
  obtain ⟨A,t⟩ := rightHalf f c (by
    filter_upwards [h,eventually_ge_atTop 0] with x i j; exact i x (abs_of_nonneg j))
  obtain ⟨B,r⟩ := rightHalf (fun x => f (-x)) (by fun_prop) (by
    filter_upwards [h,eventually_ge_atTop 0] with x i j; exact i (-x) (by rw [abs_neg,abs_of_nonneg j]))
  refine ⟨vanishesUniform c (tendsto_zero_iff_norm_tendsto_zero.mpr ?_),
    u,B+A,localAbs u,0,B,A,?_,t,rfl⟩
  · refine squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg (f x))) ?_ (z.comp normEscape)
    filter_upwards [normEscape.eventually h] with x i
    rw [Real.norm_eq_abs]; exact i x rfl
  · apply (r.comp tendsto_neg_atBot_atTop).congr'
    filter_upwards [eventually_le_atBot 0] with x i
    change area (fun y => |f (-y)|) 0 (-x) = area (fun y => |f y|) x 0
    rw [areaEqUnordered (by fun_prop),areaEqUnordered c.abs.continuousOn]
    simpa using intervalIntegral.integral_comp_neg (fun y => |f y|) (a := 0) (b := -x)

theorem example_5_3_21_counterexample :
    1+(-1:ℝ)^3 = 0 ∧ (-1:ℝ) ≠ 0 ∧ ∀ x : ℝ, x < -1 → 1/x^2 < x/(1+x^3) := by
  refine ⟨by norm_num,by norm_num,fun x i => ?_⟩
  have n : 1+x^3 < 0 := by
    have w : 0 < x^2-x+1 := by nlinarith [sq_nonneg x]
    nlinarith [mul_neg_of_neg_of_pos (show x+1 < 0 by linarith) w]
  rw [lt_div_iff_of_neg n,div_mul_eq_mul_div,lt_div_iff₀ (sq_pos_of_ne_zero (by linarith : x ≠ 0))]
  linarith
abbrev CubicPoleAndWrongTail := @example_5_3_21_counterexample

theorem p197_l48 : ¬ LocalUC (fun x => x/(1+x^3)) univ := by
  intro u
  let g := fun x : ℝ => (1+x^3)*(x/(1+x^3))
  have c : ContinuousOn g (Icc (-2) 0) :=
    ContinuousOn.mul (by fun_prop) (ucCont (u (mem_univ _) (mem_univ _)))
  have t : Tendsto g (𝓝[<] (-1)) (𝓝 (g (-1))) :=
    (c (-1) (by norm_num)).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ico_mem_nhdsLT (by norm_num : (-2:ℝ) < -1))
        (fun _ i => ⟨i.1,by linarith [i.2]⟩)))
  have e : Tendsto g (𝓝[<] (-1)) (𝓝 (-1)) := by
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x j
    change x < -1 at j
    have r : 1+x^3 < 0 := by
      nlinarith [mul_neg_of_neg_of_pos (show x+1 < 0 by linarith)
          (show 0 < x^2-x+1 by nlinarith [sq_nonneg x])]
    exact (mul_div_cancel₀ _ r.ne).symm
  have v := tendsto_nhds_unique t e
  norm_num [g] at v
abbrev CubicFailsLocalUniformity := @p197_l48

theorem example_5_3_21_corrected :
    UC (fun x => x/(1+|x|^3)) univ ∧ AbsolutelyIntegrable (fun x => x/(1+|x|^3)) := by
  apply atBothEnds (Continuous.div continuous_id (by fun_prop) (fun x => by positivity))
  filter_upwards [eventually_gt_atTop 0] with r p
  intro x i
  change |x/(1+|x|^3)| ≤ 1/r^2
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+|x|^3),i,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith
abbrev AbsoluteCubicDenominator := @example_5_3_21_corrected

theorem p197_l50 (s : ℝ) : ∀ᶠ r : ℝ in atTop, r^s < exp (r/2) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_exp_mul_div_rpow_atTop s (1/2) (by norm_num)).eventually
      (eventually_gt_atTop 1)] with r p t
  rw [one_lt_div (rpow_pos_of_pos p s),show 1/2*r = r/2 by ring] at t
  exact t
abbrev HalfExponentialDominates := @p197_l50

theorem p197_l52 : ∀ᶠ r : ℝ in atTop, ∀ x : ℝ, |x| = r → |x*exp (-(x^2))| < 1/r^2 := by
  filter_upwards [eventually_gt_atTop 1,p197_l50 3] with r i k
  intro x h
  have p : 0 < r := by linarith
  have m : r^3 < exp (r/2) := by simpa only [rpow_ofNat] using k
  have t : r^3 < exp (r^2) := m.trans_le (exp_le_exp.mpr (by nlinarith))
  rw [abs_mul,abs_of_pos (exp_pos _),← sq_abs x,h,exp_neg,← div_eq_mul_inv,
    div_lt_div_iff₀ (exp_pos _) (by positivity)]
  linarith
abbrev GaussianTailBound := @p197_l52

theorem p197_l51 :
    UC (fun x => x*exp (-(x^2))) univ ∧ AbsolutelyIntegrable (fun x => x*exp (-(x^2))) :=
  atBothEnds (by fun_prop) (p197_l52.mono fun _ q x i => (q x i).le)
abbrev GaussianTimesArgument := @p197_l51

theorem p197_l54 (x : ℝ) (p : x ≠ 0) : |sin x/(1+x^2)| < 1/x^2 := by
  rw [abs_div,abs_of_pos (show 0 < 1+x^2 by positivity)]
  exact (div_le_div_of_nonneg_right (abs_sin_le_one x) (by positivity)).trans_lt
    (one_div_lt_one_div_of_lt (sq_pos_of_ne_zero p) (by linarith))
abbrev DampedSineEstimate := @p197_l54

theorem p197_l59 : AbsolutelyIntegrable (fun x => sin x/(1+x^2)) := by
  refine (atBothEnds (Continuous.div continuous_sin (by fun_prop) (fun x => by positivity)) ?_).2
  filter_upwards [eventually_gt_atTop 0] with r p
  rintro x rfl; rw [sq_abs]; exact (p197_l54 x (abs_pos.mp p)).le
abbrev DampedSineAbsolute := @p197_l59

theorem example_5_3_24 : ∃ L, Whole (fun x => sin x/(1+x^2)) L :=
  corollary_5_3_23_2_corrected p197_l59
abbrev DampedSineWhole := @example_5_3_24

abbrev exercise_5_3_15_sine := p197_l59
abbrev DampedSineExercise := @exercise_5_3_15_sine

theorem exercise_5_3_15_counterexample : ∃ α : ℝ, |α| = 1/2 ∧
    ¬ ∃ y : ℝ, y^2 = -1 := ⟨1/2,by norm_num,by rintro ⟨y,r⟩; nlinarith [sq_nonneg y]⟩
abbrev NegativeBaseObstruction := @exercise_5_3_15_counterexample

theorem exercise_5_3_15_corrected (α : ℝ) : AbsolutelyIntegrable (fun x => |x|^|α| * exp (-|x|)) := by
  have c : Continuous (fun x : ℝ => |x|^|α| * exp (-|x|)) :=
    (continuous_id.abs.rpow_const (fun _ => .inr (abs_nonneg α))).mul (by fun_prop)
  refine (atBothEnds c ?_).2
  filter_upwards [eventually_gt_atTop 0,p197_l50 (|α|+2)] with r p t
  rintro x rfl
  have h := t.trans_le (exp_le_exp.mpr (show |x|/2 ≤ |x| by linarith))
  rw [rpow_add p,rpow_two] at h
  rw [abs_of_nonneg (by positivity : 0 ≤ |x|^|α| * exp (-|x|)),exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  exact h.le
abbrev AbsolutePowerDecay := @exercise_5_3_15_corrected

theorem exercise_5_3_15_real (α : ℝ) : AbsolutelyIntegrable (fun x => x^|α| * exp (-|x|)) := by
  have c : Continuous (fun x : ℝ => x^|α| * exp (-|x|)) :=
    (continuous_id.rpow_const (fun _ => .inr (abs_nonneg α))).mul (by fun_prop)
  refine (atBothEnds c ?_).2
  filter_upwards [eventually_gt_atTop 0,p197_l50 (|α|+2)] with r p t
  rintro x rfl
  have h := t.trans_le (exp_le_exp.mpr (show |x|/2 ≤ |x| by linarith))
  rw [rpow_add p,rpow_two] at h
  rw [abs_mul,abs_of_pos (exp_pos _),exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (abs_rpow_le_abs_rpow x |α|) (sq_nonneg _)).trans h.le
abbrev RealPowerConvention := @exercise_5_3_15_real

end
end Bridger.RealAnalysisConstructive.Chapter05
