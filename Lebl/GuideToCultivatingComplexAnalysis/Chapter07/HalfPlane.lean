import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Integrals
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Families
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Real
open scoped Topology NNReal

private def upper := {z : ℂ | 0 < z.im}

private lemma openUpper : IsOpen upper := isOpen_lt continuous_const continuous_im

private def weight (z : ℂ) (t : ℝ) :=
  π⁻¹ * z.im * ((t-z.re)^2+z.im^2)⁻¹

def p176_l07 (f : ℝ → ℝ) (z : ℂ) :=
  if 0 < z.im then ∫ t, f t * weight z t else f z.re
abbrev HalfPlaneIntegral := p176_l07

private lemma weightH (t : ℝ) : Harmonic (fun z => weight z t) upper := by
  have d : Chapter02.Holomorphic (fun z : ℂ => ((t:ℂ)-z)⁻¹) upper := by
    intro z hz
    have n : (t:ℂ) ≠ z := fun e => (show 0 < z.im from hz).ne (by rw [← e]; simp)
    exact (differentiableAt_const _ |>.sub differentiableAt_id).inv (sub_ne_zero.mpr n)
  apply harmCongr openUpper ((p166_l60 openUpper d).2.const_smul (c := π⁻¹))
  intro z _
  simp [weight,inv_im,normSq_apply,div_eq_mul_inv,sq]
  ring

private lemma scaled (f : ℝ → ℝ) (z : ℂ) (a : 0 ≤ z.im) :
    HalfPlaneIntegral f z = ∫ t, f (z.im*t + z.re) * cauchyPDFReal 0 1 t := by
  unfold HalfPlaneIntegral p176_l07
  rcases a.eq_or_lt with e|e
  · simp [← e,integral_const_mul,integral_cauchyPDFReal_eq_one 0 one_ne_zero]
  rw [if_pos e]
  let G := fun t => f t * weight z t
  have k := integral_comp_mul_left (fun t => G (t + z.re)) z.im
  rw [integral_add_right_eq_self,abs_of_pos (inv_pos.mpr e),smul_eq_mul,
    ← div_eq_inv_mul,eq_div_iff e.ne'] at k
  change (∫ t, G t) = _
  rw [← k,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  simp only [G,weight,cauchyPDFReal_def,NNReal.coe_one,sub_zero,add_sub_cancel_right]
  rw [show (z.im*t)^2 + z.im^2 = z.im^2*(t^2+1^2) by ring,mul_inv]
  field_simp

private lemma weightInt {z : ℂ} (a : z ∈ upper) : Integrable (weight z) := by
  exact integrable_cauchyPDFReal z.re (γ := ⟨z.im,le_of_lt a⟩)

private lemma weightPos {z : ℂ} (a : z ∈ upper) (t : ℝ) : 0 < weight z t :=
  cauchyPDF_pos z.re (γ := ⟨z.im,le_of_lt a⟩)
    (by intro e; exact (show 0 < z.im from a).ne' (congrArg Subtype.val e)) t

private lemma lineInt {f : ℝ → ℝ} {M : ℝ} (k : Continuous f) (b : ∀ x, |f x| ≤ M)
    {z : ℂ} (a : z ∈ upper) : Integrable (fun t => f t * weight z t) := by
  apply ((weightInt a).const_mul M).mono'
    (k.aestronglyMeasurable.mul (weightInt a).aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos (weightPos a t)]
  exact mul_le_mul_of_nonneg_right (b t) (weightPos a t).le

private lemma truncH {f : ℝ → ℝ} (k : Continuous f) (r : ℝ) :
    Harmonic (fun z => ∫ t in -r..r, f t * weight z t) upper := by
  let F := fun z t => f (2*r*t + -r) * weight z (2*r*t + -r)
  have K : ContinuousOn (Function.uncurry F) (upper ×ˢ Icc 0 1) := by
    have n (x : ℂ × ℝ) (j : x ∈ upper ×ˢ Icc 0 1) :
        (2*r*x.2 + -r-x.1.re)^2+x.1.im^2 ≠ 0 := by
      have a : 0 < x.1.im := j.1
      positivity
    unfold F Function.uncurry weight
    exact (k.comp (by fun_prop)).continuousOn.mul
      ((by fun_prop : ContinuousOn (fun x : ℂ × ℝ => π⁻¹*x.1.im) _).mul
        (ContinuousOn.inv₀ (by fun_prop) n))
  have h (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : Harmonic (fun z => F z t) upper :=
    (weightH (2*r*t + -r)).const_smul
  apply harmCongr openUpper ((exercise_7_2_16 openUpper K h).const_smul (c := 2*r))
  intro z _
  simpa [F,show 2*r-r = r by ring,← sub_eq_add_neg] using
    intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun t => f t * weight z t) (2*r) (-r)

private lemma positiveData {f : ℝ → ℝ} {M : ℝ} (k : Continuous f) (b : ∀ x, |f x| ≤ M)
    (p : ∀ x, 0 ≤ f x) : Harmonic (HalfPlaneIntegral f) upper := by
  let F := fun (n : ℕ) (z : ℂ) => ∫ t in -(n:ℝ)..n, f t * weight z t
  have l (z) (hz : z ∈ upper) :
      Tendsto (fun n => F n z) atTop (𝓝 (HalfPlaneIntegral f z)) := by
    rw [HalfPlaneIntegral,p176_l07,if_pos (show 0 < z.im from hz)]
    exact intervalIntegral_tendsto_integral (lineInt k b hz)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have m (z) (hz : z ∈ upper) : Monotone (fun n => F n z) := by
    intro n i ni
    have t : (n:ℝ) ≤ i := by exact_mod_cast ni
    exact intervalIntegral.integral_mono_interval (neg_le_neg t)
      (neg_le_self (Nat.cast_nonneg _)) t
      (ae_of_all _ fun s => mul_nonneg (p s) (weightPos hz s).le) (lineInt k b hz).intervalIntegrable
  have i : I ∈ upper := by simp [upper]
  have c : IsConnected upper := ⟨⟨I,i⟩,(convex_halfSpace_gt imCLM.toLinearMap.isLinear 0).isPreconnected⟩
  rcases theorem_7_2_9 openUpper c (fun n => truncH k n) m with q|⟨u,h,e⟩
  · obtain ⟨n,a,d⟩ := ((q {I} (singleton_subset_iff.mpr i) isCompact_singleton
      (HalfPlaneIntegral f I + 1)).and ((l I i).eventually
        (gt_mem_nhds (lt_add_one (HalfPlaneIntegral f I))))).exists
    exact False.elim (d.not_ge (a I rfl))
  apply harmCongr openUpper h
  intro z hz
  exact tendsto_nhds_unique ((e {z} (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at rfl)
    (l z hz)

theorem exercise_7_2_6 {f : ℝ → ℝ} {M : ℝ} (k : Continuous f) (b : ∀ x, |f x| ≤ M) :
    Harmonic (HalfPlaneIntegral f) {z | 0 < z.im} ∧
    ContinuousOn (HalfPlaneIntegral f) {z | 0 ≤ z.im} ∧
    ∀ x : ℝ, HalfPlaneIntegral f x = f x := by
  have a : 0 ≤ M := (abs_nonneg _).trans (b 0)
  have K := k.add (continuous_const (y := M))
  have B (x) : |f x + M| ≤ M+M :=
    (abs_add_le _ _).trans (add_le_add (b x) (abs_of_nonneg a).le)
  have N (x) : 0 ≤ f x + M := by linarith [(abs_le.mp (b x)).1]
  refine ⟨harmCongr openUpper ((positiveData K B N).sub (hc M)) ?_,?_,by simp [HalfPlaneIntegral,p176_l07]⟩
  · intro z hz
    have e : ∫ t, weight z t = 1 :=
      integral_cauchyPDFReal_eq_one z.re (γ := ⟨z.im,le_of_lt hz⟩)
        (by intro e; exact (show 0 < z.im from hz).ne' (congrArg Subtype.val e))
    simp only [Pi.sub_apply,HalfPlaneIntegral,p176_l07,if_pos (show 0 < z.im from hz),Pi.add_apply,add_mul]
    erw [integral_add (lineInt k b hz) ((weightInt hz).const_mul M),integral_const_mul,e]
    ring
  let G := fun (z : ℂ) t => f (z.im*t+z.re) * cauchyPDFReal 0 1 t
  have c : Continuous (fun z => ∫ t, G z t) := by
    apply continuous_of_dominated _ _ ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul M)
    · exact ae_of_all _ fun t => (k.comp (by fun_prop)).mul continuous_const
    · intro z
      exact ((k.comp (show Continuous (fun t => z.im*t+z.re) by fun_prop)).aestronglyMeasurable.mul
        (stronglyMeasurable_cauchyPDFReal 0 1).aestronglyMeasurable)
    intro z
    filter_upwards with t
    unfold G; rw [Real.norm_eq_abs,abs_mul,abs_of_pos (cauchyPDF_pos 0 one_ne_zero _)]
    exact mul_le_mul_of_nonneg_right (b _) (cauchyPDF_pos 0 one_ne_zero t).le
  exact c.continuousOn.congr (fun z hz => scaled f z hz)
abbrev UpperHalfPlanePoisson := @exercise_7_2_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
