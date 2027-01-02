import Kinsey.TopologyOfSurfaces.Chapter11.CauchyPompeiu
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Integrals along a closed piecewise smooth curve in the plane. The integral of
`A dz` is the integral over the plane of `2i` times the slant of `A`, weighted with the
number of times the curve winds around each point. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Green
open Complex Metric Set MeasureTheory Filter Topology
open scoped Real
noncomputable section

/-- A closed curve on `[0,1]`, smooth off countably many corners, with bounded speed.
The values outside `[0,1]` play no part. -/
structure ClosedCurve (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  smooth : ∃ S : Set ℝ, S.Countable ∧ ∀ t ∈ Ioo (0:ℝ) 1 \ S, DifferentiableAt ℝ γ t
  speed : ∃ B, ∀ t ∈ Ioo (0:ℝ) 1, ‖deriv γ t‖ ≤ B
  closed : γ 0 = γ 1

/-- The integral of `f dz` along a curve. -/
def contour (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ := ∫ t in (0:ℝ)..1, f (γ t) * deriv γ t

/-- The winding number, as an integral. -/
def wind (γ : ℝ → ℂ) (z : ℂ) : ℂ := (2*π*I)⁻¹ * ∫ t in (0:ℝ)..1, deriv γ t / (γ t - z)

abbrev trace (γ : ℝ → ℂ) : Set ℂ := γ '' Icc 0 1

variable {γ : ℝ → ℂ}

lemma ClosedCurve.trace_compact (h : ClosedCurve γ) : IsCompact (trace γ) :=
  isCompact_Icc.image h.cont

lemma ClosedCurve.bound (h : ClosedCurve γ) :
    ∃ B, 0 ≤ B ∧ ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) 1)), ‖deriv γ t‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.speed
  refine ⟨B,(norm_nonneg _).trans (hB (1/2) ⟨by norm_num,by norm_num⟩),?_⟩
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono hB

/-- A piecewise smooth curve has area zero. -/
lemma ClosedCurve.trace_null (h : ClosedCurve γ) : volume (trace γ) = 0 := by
  obtain ⟨S,hS,d⟩ := h.smooth
  let T : Set ℝ := Ioo 0 1 \ S
  let g : ℂ → ℂ := fun z => γ z.re
  let L : Set ℂ := {z | z.im = 0 ∧ z.re ∈ T}
  have zero : volume L = 0 := by
    have : L ⊆ ((LinearMap.ker imLm : Submodule ℝ ℂ) : Set ℂ) := fun z hz => hz.1
    refine measure_mono_null this (Measure.addHaar_submodule _ _ fun t => ?_)
    have : I ∈ LinearMap.ker imLm := t ▸ Submodule.mem_top
    simp at this
  have one : volume (g '' L) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun z hz => ?_) zero
    exact ((d z.re hz.2).comp z reCLM.differentiableAt).differentiableWithinAt
  have two : volume (γ '' (S ∪ {0,1})) = 0 :=
    ((hS.union (by simp)).image γ).measure_zero _
  refine measure_mono_null ?_ (measure_union_null one two)
  rintro _ ⟨t,ht,rfl⟩
  by_cases s : t ∈ S ∪ {0,1}
  · exact .inr ⟨t,s,rfl⟩
  · rw [mem_union,not_or,mem_insert_iff,mem_singleton_iff,not_or] at s
    exact .inl ⟨(t:ℂ),⟨ofReal_im t,⟨⟨ht.1.lt_of_ne (Ne.symm s.2.1),ht.2.lt_of_ne s.2.2⟩,s.1⟩⟩,rfl⟩

/-- The kernel `1/|v|` on a disc. -/
def kernel (M : ℝ) (v : ℂ) : ℝ := indicator (Iic M) (fun r => r⁻¹) ‖v‖

lemma kernel_nonneg (M : ℝ) (v : ℂ) : 0 ≤ kernel M v := by
  unfold kernel indicator
  split_ifs
  exacts [inv_nonneg.mpr (norm_nonneg _),le_rfl]

lemma kernel_integrable (M : ℝ) : Integrable (kernel M) := by
  refine (integrable_fun_norm_addHaar volume).mpr ?_
  have two : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [two]
  have k : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 M) := integrableOn_const (by simp)
  refine ((k.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi 0)).congr_fun
    (fun r hr => ?_) measurableSet_Ioi
  have r0 : 0 < r := hr
  by_cases h : r ≤ M
  · simp [indicator,h,r0,r0.ne']
  · simp [indicator,h]

variable {A : ℂ → ℂ}

lemma ClosedCurve.integrable (h : ClosedCurve γ) (hA : ContDiff ℝ 1 A)
    (hc : HasCompactSupport A) :
    Integrable (Function.uncurry fun (t : ℝ) (w : ℂ) => deriv γ t * (slant A w / (γ t - w)))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
  obtain ⟨B,hB,speed⟩ := h.bound
  obtain ⟨M,hM⟩ := h.trace_compact.isBounded.subset_closedBall 0
  have sc := slant_compact hc
  have cont := slant_cont hA
  obtain ⟨M',hM'⟩ := sc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N,hN⟩ := sc.exists_bound_of_continuous cont
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have shear : MeasurePreserving (fun p : ℝ × ℂ => (p.1,p.2 - γ p.1))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
    have hm : Measurable (Function.uncurry fun (t : ℝ) (w : ℂ) => w - γ t) := by
      have := h.cont.measurable
      unfold Function.uncurry; fun_prop
    exact (MeasurePreserving.id _).skew_product hm
      (.of_forall fun t => (measurePreserving_sub_right volume (γ t)).map_eq)
  have big : Integrable (fun p : ℝ × ℂ => (B*N) * kernel (M+M') (p.2 - γ p.1))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) :=
    shear.integrable_comp_of_integrable
      ((integrable_const (B*N) (μ := volume.restrict (Ioc (0:ℝ) 1))).mul_prod
        (kernel_integrable (M+M')))
  refine big.mono' ?_ ?_
  · have m1 := measurable_deriv γ
    have m2 := h.cont.measurable
    have m3 := cont.measurable
    exact Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)
  · have all : ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) 1)).prod (volume : Measure ℂ)),
        p.1 ∈ Ioc (0:ℝ) 1 ∧ ‖deriv γ p.1‖ ≤ B :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).and speed)
    filter_upwards [all] with p hp
    change ‖deriv γ p.1 * (slant A p.2 / (γ p.1 - p.2))‖ ≤ _
    by_cases out : slant A p.2 = 0
    · rw [out,zero_div,mul_zero,norm_zero]
      exact mul_nonneg (mul_nonneg hB N0) (kernel_nonneg _ _)
    have a := mem_closedBall_zero_iff.mp (hM ⟨p.1,Ioc_subset_Icc_self hp.1,rfl⟩)
    have b := mem_closedBall_zero_iff.mp (hM' (subset_tsupport _ out))
    have c : ‖p.2 - γ p.1‖ ≤ M+M' := (norm_sub_le _ _).trans (by linarith)
    rw [kernel,indicator_of_mem (mem_Iic.mpr c),norm_mul,norm_div,norm_sub_rev (γ p.1),
      div_eq_mul_inv,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hp.2 (hN _) (norm_nonneg _) hB)
      (inv_nonneg.mpr (norm_nonneg _))

/-- The integral of `A dz` along a closed curve, as an integral over the plane. -/
theorem ClosedCurve.contour_eq (h : ClosedCurve γ) (hA : ContDiff ℝ 1 A)
    (hc : HasCompactSupport A) :
    contour γ A = ∫ w, 2 * I * slant A w * wind γ w := by
  have p0 : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have i := h.integrable hA hc
  rw [← uIoc_of_le zero_le_one] at i
  have swap := intervalIntegral_integral_swap i
  have left (t : ℝ) : ∫ w, deriv γ t * (slant A w / (γ t - w)) = π * (A (γ t) * deriv γ t) := by
    rw [integral_const_mul,pompeiu hA hc]; ring
  simp_rw [left] at swap
  rw [intervalIntegral.integral_const_mul] at swap
  rw [contour,← mul_right_inj' p0,swap,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change ∫ t in (0:ℝ)..1, deriv γ t * (slant A w / (γ t - w)) = _
  have e (t : ℝ) : deriv γ t * (slant A w / (γ t - w)) = slant A w * (deriv γ t / (γ t - w)) := by
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,wind]
  field_simp

end
end Kinsey.TopologyOfSurfaces.Chapter11.Green
