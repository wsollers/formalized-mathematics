import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Martinelli
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric Function
open scoped ComplexConjugate ContDiff Real Topology
variable {n : ℕ} [NeZero n] {U : Set (E n)} {f : E n → ℂ} {r : ℝ}

lemma poleWeight (R : ℝ) :
    Integrable ((ball (0:E n) R).indicator fun y => ‖y‖ / ‖y‖^(2*n)) volume := by
  have h := NeZero.pos n
  rw [integrable_indicator_iff measurableSet_ball]
  apply integrableOn_ball_of_norm_le_rpow (by rw [dimension]; omega)
    (α := ((2*n-1:ℕ) : ℝ)) (C := 1) (by rw [dimension]; exact_mod_cast (by omega : 2*n-1 < 2*n))
    _ (Measurable.aestronglyMeasurable (by measurability))
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:E n))] with y hy
  have p := norm_pos_iff.mpr hy
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_natCast,one_mul]
  nth_rw 1 [show 2*n = (2*n-1)+1 by omega]
  rw [pow_succ]
  exact le_of_eq (by field_simp)

lemma raw_norm {a : ℝ} (ha : 0 ≤ a) (z x : E n) (i : Fin n) :
    ‖raw a z i x‖ = ‖x i-z i‖ / (‖x-z‖^(2*n) + a) := by
  rw [raw,norm_div,norm_conj,← ofReal_pow,← ofReal_add,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

lemma raw_integrable (o : IsOpen U) (b : Bornology.IsBounded U)
    (h : ContinuousOn f (closure U)) (z : E n) (i : Fin n) :
    IntegrableOn (fun x => f x * raw 0 z i x) U := by
  obtain ⟨R,_,hr⟩ := b.exists_pos_norm_lt
  obtain ⟨M,hm⟩ := b.isCompact_closure.exists_bound_of_continuousOn h
  have m : AEMeasurable f (volume.restrict U) := (h.mono subset_closure).aemeasurable o.measurableSet
  refine Integrable.mono' ((((poleWeight (n := n) (R + ‖z‖)).comp_sub_right z).const_mul M).integrableOn) (m.mul (show AEMeasurable (raw 0 z i) (volume.restrict U) by
      unfold raw; measurability)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem o.measurableSet] with x hx
  have t : x-z ∈ ball (0:E n) (R+‖z‖) :=
    mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (add_lt_add_left (hr x hx) _))
  simp only [norm_mul,raw_norm le_rfl,add_zero,Function.comp_apply,indicator_of_mem t]
  exact mul_le_mul (hm x (subset_closure hx))
    (div_le_div_of_nonneg_right (PiLp.norm_apply_le (x-z) i) (by positivity))
    (by positivity) ((norm_nonneg _).trans (hm _ (subset_closure hx)))

theorem exercise_5_1_1 (o : IsOpen U) (b : Bornology.IsBounded U)
    {g : Fin n → E n → ℂ} (h : ∀ i, ContinuousOn (g i) (closure U)) (z : E n) :
    IntegrableOn (wedge g z) U := by
  unfold wedge
  simp only [mul_assoc]
  exact integrable_finsetSum _ fun i _ => (raw_integrable o b (h i) z i).const_mul _
abbrev MartinelliLocallyIntegrable := @exercise_5_1_1

lemma compact_raw (h : Continuous f) (k : HasCompactSupport f) (z : E n) (i : Fin n) :
    Integrable (fun x => f x * raw 0 z i x) := by
  obtain ⟨R,_,b⟩ := (show IsCompact (tsupport f) from k).isBounded.exists_pos_norm_lt
  rw [← integrableOn_iff_integrable_of_support_subset (s := ball 0 R)]
  · exact raw_integrable isOpen_ball isBounded_ball h.continuousOn z i
  intro x hx
  exact mem_ball_zero_iff.mpr (b _ (subset_closure (show f x ≠ 0 from fun e =>
    hx (by simp [e]))))

lemma raw_limit (h : Continuous f) (k : HasCompactSupport f) (z : E n) (i : Fin n) :
    Tendsto (fun r : ℝ => ∫ x, f x * raw (r^(2*n)) z i x) (𝓝[>] 0)
      (𝓝 (∫ x, f x * raw 0 z i x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x * raw 0 z i x‖)
    (Eventually.of_forall fun r => by unfold raw; apply Measurable.aestronglyMeasurable; measurability) ?_
    (compact_raw h k z i).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    filter_upwards [volume.ae_ne z] with x hx
    rw [norm_mul,norm_mul,raw_norm (by positivity),raw_norm le_rfl,add_zero]
    have p := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  filter_upwards [volume.ae_ne z] with x hx
  have d : (‖x-z‖ : ℂ)^(2*n) ≠ 0 := by simp [sub_ne_zero.mpr hx]
  have c : ContinuousAt (fun r : ℝ => f x * raw (r^(2*n)) z i x) 0 := by
    unfold raw
    exact continuousAt_const.mul (continuousAt_const.div (by fun_prop)
      (by simp [d,NeZero.ne n]))
  simpa [NeZero.ne n] using (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

-- Pull back the regularized source by x = z + r y. Its mass then
-- depends only on the real dimension, not on the smoothing scale.
def profile (n : ℕ) (t : ℝ) : ℝ := (1 + t^(2*n))⁻¹ ^ 2

lemma profile_mass :
    Integrable (fun x : E n => profile n ‖x‖) ∧
    (∫ x : E n, profile n ‖x‖) = volume.real (ball (0:E n) 1) := by
  let d := 2*n
  have hd : 0 < d := Nat.mul_pos (by decide) (NeZero.pos n)
  let F (t : ℝ) := 1 - (1 + t^d)⁻¹
  let G (t : ℝ) := (d : ℝ) * (t^(d-1) * profile n t)
  have diff : ∀ t ∈ Ici (0:ℝ), HasDerivAt F (G t) t := by
    intro t ht
    have ht' : 0 ≤ t := ht
    convert! ((((hasDerivAt_id' t).pow d).const_add 1).inv (by dsimp; positivity)).const_sub 1
      using 1
    simp only [G,profile,d,div_eq_mul_inv,inv_pow,Pi.pow_apply]
    ring
  have nn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ G t := by
    intro t ht
    have ht' : 0 < t := ht
    unfold G profile
    positivity
  have lim : Tendsto F atTop (𝓝 1) := by
    have t : Tendsto (fun t : ℝ => 1 + t^d) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (tendsto_pow_atTop hd.ne')
    simpa [F] using (tendsto_const_nhds (x := (1:ℝ))).sub t.inv_tendsto_atTop
  have int := integrableOn_Ioi_deriv_of_nonneg' diff nn lim
  have val := integral_Ioi_of_hasDerivAt_of_nonneg' diff nn lim
  rw [integrable_fun_norm_addHaar,integral_fun_norm_addHaar,dimension]
  have nz : (d:ℝ) ≠ 0 := by positivity
  constructor
  · simpa [G,smul_eq_mul,← mul_assoc,nz,d] using! int.const_mul (d:ℝ)⁻¹
  change (d : ℕ) • volume.real (ball (0:E n) 1) •
    (∫ t in Ioi (0:ℝ), t^(d-1) • profile n t) = _
  simp only [G,F,zero_pow hd.ne',add_zero,inv_one,sub_self,sub_zero,integral_const_mul] at val
  simp only [smul_eq_mul,nsmul_eq_mul]
  linear_combination volume.real (ball (0:E n) 1) * val

lemma source_limit (h : Continuous f) (k : HasCompactSupport f) (z : E n) :
    Tendsto (fun r : ℝ => ∫ x, f x *
      ((n:ℂ) * ↑(r^(2*n)) / ((‖x-z‖ : ℂ)^(2*n) + ↑(r^(2*n)))^2))
      (𝓝[>] 0) (𝓝 ((n:ℂ) * volume.real (ball (0:E n) 1) * f z)) := by
  obtain ⟨M,b⟩ := (show IsCompact (tsupport f) from k).exists_bound_of_continuousOn
    h.norm.continuousOn
  let H (r : ℝ) (y : E n) := profile n ‖y‖ • f (r • y + z)
  have lim : Tendsto (fun r : ℝ => ∫ y, H r y) (𝓝[>] 0) (𝓝 (∫ y, H 0 y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖profile n ‖y‖‖ * |M|)
      (Eventually.of_forall fun r => by unfold H profile; measurability)
      (Eventually.of_forall fun r => Eventually.of_forall fun y => ?_)
      ((profile_mass (n := n)).1.norm.mul_const _) (Eventually.of_forall fun y => ?_)
    · unfold H; rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases e : r • y + z ∈ tsupport f
      · exact (by simpa using b _ e : ‖f (r • y + z)‖ ≤ M).trans (le_abs_self M)
      simp [image_eq_zero_of_notMem_tsupport e]
    exact (show Continuous (fun r => H r y) by unfold H; fun_prop).continuousWithinAt
  have v : (∫ y, H 0 y) = volume.real (ball (0:E n) 1) • f z := by
    simp only [H,zero_smul,zero_add,integral_smul_const,profile_mass.2]
  rw [v,Complex.real_smul] at lim
  rw [mul_assoc (n:ℂ)]
  apply (lim.const_mul (n:ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  let A (x : E n) := f x * ((n:ℂ) * ↑(r^(2*n)) /
      ((‖x-z‖ : ℂ)^(2*n) + ↑(r^(2*n)))^2)
  have j : (∫ x, A x) = r^(2*n) • ∫ y, A (r • y + z) := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => A (y+z)) r (hR := hr'.le),
      dimension,smul_inv_smul₀ (by positivity : r^(2*n) ≠ 0),integral_add_right_eq_self]
  change (n:ℂ) * (∫ y, H r y) = ∫ x, A x
  rw [j,← integral_smul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have p : (1:ℂ) + (‖y‖ : ℂ)^(2*n) ≠ 0 := by
    exact_mod_cast (by positivity : (1:ℝ) + ‖y‖^(2*n) ≠ 0)
  simp only [A,H,profile,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos hr',Complex.real_smul,ofReal_mul,ofReal_pow,ofReal_inv,ofReal_add,ofReal_one,
    mul_pow]
  rw [show (r:ℂ)^(2*n) * (‖y‖ : ℂ)^(2*n) + (r:ℂ)^(2*n) =
    (r:ℂ)^(2*n) * (1 + (‖y‖ : ℂ)^(2*n)) by ring]
  field_simp [p,show (r:ℂ) ≠ 0 by exact_mod_cast hr'.ne']

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
