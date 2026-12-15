import Bartle.RealAnalysis.Chapter10.Parameters
import Bartle.RealAnalysis.Chapter10.Waves

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a t s k L : ℝ} {f : ℝ → ℝ}

abbrev index (n : ℕ) := (n:ℝ)+1
theorem indexOne (n : ℕ) : 1 ≤ index n := by simp [index]
theorem indexPos (n : ℕ) : 0 < index n := zero_lt_one.trans_le (indexOne n)
theorem indexTop : Tendsto index atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
theorem indexInv : Tendsto (fun n => 1/index n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

abbrev stopAt (k : ℝ) (f : ℝ → ℝ) := (Icc 0 k).indicator f

theorem stopped (p : 0 < k) (C : ContinuousOn f (Icc 0 k)) : HasRay (stopAt k f) 0 (GI f 0 k) := by
  have H := C.integrableOn_Icc (μ := volume)
  have Y : Integrable (stopAt k f) volume := H.integrable_indicator measurableSet_Icc
  have K := rayFromInt (Y.integrableOn (s := Ioi 0))
  rw [((p302_l35 p).mpr H).val p,localVol,integral_Icc_eq_integral_Ioc]
  unfold stopAt at K; rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    show Icc 0 k ∩ Ioi 0 = Ioc 0 k by ext x; simp; grind] at K; exact K

abbrev boundary (k t : ℝ) := exp (-t*k)*(t*sin k+cos k)/(t^2+1)
abbrev truncD (k t : ℝ) := GI (lap sinc t) 0 k
abbrev tailD (k : ℝ) := stopAt k (boundary k)

theorem kernelBound (p : 0 ≤ t) {x : ℝ} (i : 0 ≤ x) : |lap sinc t x| ≤ exp (-t*x) ∧ exp (-t*x) ≤ 1 := by
  rw [lap,abs_mul,abs_of_pos (exp_pos _)]; exact ⟨mul_le_of_le_one_right (exp_pos _).le (abs_sinc_le_one _),
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) i)⟩

theorem truncValue (p : 0 < k) (t : ℝ) : HasG (lap sinc t) 0 k (truncD k t) :=
  (p289_l36 p (.inr (.inl (ContinuousOn.mul (by fun_prop) continuous_sinc.continuousOn)))).val p.le

theorem p317_l41 (p : 0 < k) (i : 0 ≤ t) : HasG (lap sinc t) 0 k (truncD k t) ∧
    (∀ x ≥ 0, |lap sinc t x| ≤ 1) ∧ truncD k 0 = GI sinc 0 k := by
  refine ⟨truncValue p t,fun x j => (kernelBound i j).1.trans (kernelBound i j).2,?_⟩; apply congrArg (fun g => GI g 0 k); funext x; simp [lap]

theorem p317_l55 (t x : ℝ) : HasDerivAt (fun r => lap sinc r x) (-exp (-t*x)*sin x) t := by
  convert! lapSlope sinc t x using 1; unfold lapD; by_cases q : x = 0
  · simp [q]
  rw [sinc_of_ne_zero q]; field_simp

theorem p317_l64 (t x : ℝ) : HasDerivAt (fun y => boundary y t) (-exp (-t*x)*sin x) x := by
  convert! ((((hasDerivAt_id' x).const_mul (-t)).exp.mul
    (((hasDerivAt_sin x).const_mul t).add (hasDerivAt_cos x))).div_const (t^2+1)) using 1
  simp only [Pi.add_apply]; field_simp; ring

theorem prefixSin (p : 0 < k) (t : ℝ) : HasG (fun x => -exp (-t*x)*sin x) 0 k (boundary k t-1/(t^2+1)) := by
  simpa [boundary] using interiorFTC p (F := fun x => boundary x t) (f := fun x => -exp (-t*x)*sin x)
    (by unfold boundary; fun_prop) (fun x _ => p317_l64 t x)

theorem p317_l60 (p : 0 < k) (t : ℝ) : HasDerivAt (truncD k) (boundary k t-1/(t^2+1)) t := by
  let d (r x : ℝ) := -exp (-r*x)*sin x
  have C (r : ℝ) : Continuous (lap sinc r) := (show Continuous (fun x : ℝ => exp (-r*x)) by fun_prop).mul continuous_sinc
  have V (r : ℝ) := (C r).continuousOn.integrableOn_Icc (a := 0) (b := k) (μ := volume)
  have E : truncD k = fun r => ∫ x, lap sinc r x ∂localVol 0 k := funext fun r => ((p302_l35 p).mpr (V r)).val p
  have m : Integrable (fun _ : ℝ => exp ((|t|+1)*k)) (localVol 0 k) := integrable_const _
  obtain ⟨h,H⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lap sinc) (F' := d)
    (Ioo_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1)) (Eventually.of_forall fun r => (V r).1)
    (V t) (show Continuous (d t) by unfold d; fun_prop).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x i r j
      unfold d; rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (exp_pos _)]
      apply (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans
      apply exp_le_exp.mpr; exact mul_le_mul (by linarith [j.1,neg_le_abs t]) i.2 i.1 (by positivity)) m
    (Eventually.of_forall fun x r _ => p317_l55 r x)
  rw [E,← theorem_10_1_2 p.le (fromBochner p h) (prefixSin p t)]; exact H

theorem atanPrefix (p : 0 < k) : HasG (fun t => 1/(t^2+1)) 0 k (arctan k) := by
  simpa [add_comm] using interiorFTC p (F := arctan) (f := fun t => 1/(1+t^2))
    continuous_arctan.continuousOn (fun x _ => hasDerivAt_arctan x)

theorem p318_l07 (p : 0 < k) : HasRay (tailD k) 0 (truncD k k-truncD k 0+arctan k) := by
  have H := interiorFTC p (F := truncD k) (f := fun r => boundary k r-1/(r^2+1))
    (fun x _ => (p317_l60 p x).continuousAt.continuousWithinAt) (fun x _ => p317_l60 p x)
  have W := stopped p (f := boundary k) (by unfold boundary; fun_prop (disch := intro x _; positivity))
  rw [((H.add (atanPrefix p)).congr (g := boundary k) (fun _ _ => by ring)).val p.le] at W; exact W

theorem boundaryBound (p : 0 ≤ t) (k : ℝ) : |boundary k t| ≤ 2*exp (-t*k) := by
  have Q : |t*sin k+cos k| ≤ 2*(t^2+1) := by
    apply (abs_add_le ..).trans; rw [abs_mul,abs_of_nonneg p]; nlinarith [abs_sin_le_one k,abs_cos_le_one k,sq_nonneg (t-1/2)]
  rw [boundary,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (show 0<t^2+1 by positivity),div_le_iff₀ (by positivity)]
  convert! mul_le_mul_of_nonneg_left Q (exp_pos (-t*k)).le using 1; ring

theorem tailBound (n : ℕ) (i : 0 ≤ t) : |tailD (index n) t| ≤ 2*exp (-t*index n) := by
  unfold tailD stopAt; by_cases j : t ∈ Icc 0 (index n)
  · rw [indicator_of_mem j]; exact boundaryBound i _
  rw [indicator_of_notMem j,abs_zero]; positivity

theorem p318_l18 : (∀ t > 0, Tendsto (fun n => tailD (index n) t) atTop (𝓝 0)) ∧
    (∀ n t, 0 ≤ t → |tailD (index n) t| ≤ 2*exp (-t)) ∧
    Tendsto (fun n => truncD (index n) (index n)-truncD (index n) 0+arctan (index n)) atTop (𝓝 0) := by
  have T (x : ℝ) (i : 0 < x) : Tendsto (fun n => tailD (index n) x) atTop (𝓝 0) := squeeze_zero_norm (fun n => show ‖tailD (index n) x‖ ≤ 2*exp (-x*index n) from (Real.norm_eq_abs _).symm ▸ tailBound n i.le)
    (by simpa using ((expTail i).comp indexTop).const_mul 2)
  have B (n : ℕ) (x : ℝ) (i : 0 ≤ x) : |tailD (index n) x| ≤ 2*exp (-x) := by
    apply (tailBound n i).trans; gcongr; nlinarith [indexOne n]
  have A : HasRay (fun x => exp (-x)) 0 1 := by simpa using exercise_10_3_9_b zero_lt_one
  have Z : HasRay (fun _ => 0) 0 0 := by simpa using A.scale 0
  obtain ⟨_,H,K⟩ := theorem_10_4_5 (I := upperRay 0) (f := fun _ => 0) (u := fun n => tailD (index n))
    (fun n => positiveValue.mpr (p318_l07 (indexPos n))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici,Measure.ae_ne (μ := vol (upperRay 0)) 0] with t i j; exact T _ (lt_of_le_of_ne i (Ne.symm j)))
    (positiveValue.mpr (A.scale (-2))) (positiveValue.mpr (A.scale 2)) (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x i; simpa using abs_le.mp (B n x i))
  exact ⟨T,B,by rwa [H.unique (positiveValue.mpr Z)] at K⟩

theorem p318_l24 (p : 0 < k) : |truncD k k| ≤ (1-exp (-k*k))/k ∧ (1-exp (-k*k))/k ≤ 1/k := by
  have H := absBound p.le ⟨_,truncValue p k⟩ ⟨_,hint_10_3_9_a p p⟩ (fun _ i => (kernelBound p.le i.1).1)
  rw [(hint_10_3_9_a p p).val p.le] at H; exact ⟨H,div_le_div_of_nonneg_right (by linarith [exp_pos (-k*k)]) p.le⟩

theorem p318_l39 : Tendsto (fun n => truncD (index n) 0) atTop (𝓝 (π/2)) := by
  have H : Tendsto (fun n => truncD (index n) (index n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa using (p318_l24 (indexPos n)).1.trans (p318_l24 (indexPos n)).2) indexInv
  have T := (H.add ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp indexTop)).sub p318_l18.2.2
  rw [zero_add,sub_zero] at T
  apply T.congr; intro n; simp only [Function.comp_apply]; ring

theorem example_10_4_6_f : HasRay sinc 0 (π/2) := by
  obtain ⟨A,H⟩ := example_10_3_4_d.2; have T := (theorem_10_3_2.mp H).2.comp indexTop
  have Q : A = π/2 := tendsto_nhds_unique T (p318_l39.congr (fun n => (p317_l41 (indexPos n) le_rfl).2.2))
  rwa [← Q]

theorem exercise_10_4_9 (p : 0 < t) : HasRay (fun x => exp (-t*x)*sin x) 0 (1/(t^2+1)) := by
  have T : Tendsto (fun k => boundary k t) atTop (𝓝 0) := squeeze_zero_norm (fun k => show ‖boundary k t‖ ≤ 2*exp (-t*k) from (Real.norm_eq_abs _).symm ▸ boundaryBound p.le k)
    (by simpa using (expTail p).const_mul 2)
  have E (k : ℝ) (i : 0 < k) := ((prefixSin i t).scale (-1)).congr (g := fun x => exp (-t*x)*sin x) (fun _ _ => by ring)
  refine theorem_10_3_2.mpr ⟨fun _ i => ⟨_,E _ i⟩,?_⟩
  have H := ((T.sub_const (1/(t^2+1))).const_mul (-1)).congr' (f₂ := GI (fun x => exp (-t*x)*sin x) 0)
    ((eventually_gt_atTop 0).mono fun x i => ((E x i).val i.le).symm); simpa using H

abbrev DirichletHalfPi := @example_10_4_6_f
abbrev TruncatedSincAtZero := @p317_l41
abbrev DampedSincPartial := @p317_l55
abbrev TruncatedSincDerivative := @p317_l60
abbrev DampedSinePrimitive := @p317_l64
abbrev IntegratedTruncatedDerivative := @p318_l07
abbrev VanishingBoundaryAreas := @p318_l18
abbrev DiagonalDampedBound := @p318_l24
abbrev IntegerDirichletLimit := @p318_l39
abbrev DampedSineRay := @exercise_10_4_9

end
end Bartle.RealAnalysis.Chapter10
