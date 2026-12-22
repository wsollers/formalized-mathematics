import Laures.ABasicCourseInTopology.Chapter06.Degree
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open ContinuousMap NormedSpace Real
open scoped unitInterval

abbrev Avoid (a : ℂ) := {z : ℂ // z ≠ a}
abbrev PlaneLoop (a : ℂ) := C(Circle,Avoid a)
variable {a : ℂ}

def displacement (γ : PlaneLoop a) (t : ℝ) := (γ (Wrap t)).val - a

def RegularTrace (γ : PlaneLoop a) :=
  Differentiable ℝ (displacement γ) ∧ Continuous (deriv (displacement γ))

def p132_l17 (γ : PlaneLoop a) : ℂ :=
  (∫ t in (0 : ℝ)..1, deriv (displacement γ) t / displacement γ t) / (2 * π * Complex.I)
abbrev WindingIntegral := @p132_l17

def bearing (a : ℂ) : C(Avoid a,Circle) :=
  ⟨fun z => ⟨NormedSpace.normalize (z.val-a),mem_sphere_zero_iff_norm.mpr
    (norm_normalize (sub_ne_zero.mpr z.property))⟩,by
    have h : Continuous (fun z : Avoid a => z.val-a) := continuous_subtype_val.sub continuous_const
    exact ((h.norm.inv₀ fun z => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr z.property)).smul h).subtype_mk _⟩

private theorem angular (z : ℂ) :
    (Wrap (z.im / (2*π)) : ℂ) = NormedSpace.normalize (Complex.exp z) := by
  rw [wrap_exp,mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity),Circle.coe_exp,NormedSpace.normalize,
    Complex.norm_exp,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_exp]
  rw [← Complex.exp_neg,← Complex.exp_add]
  exact congrArg Complex.exp (by rw [neg_add_eq_sub,eq_sub_iff_add_eq',Complex.re_add_im])

private theorem logAlong (f : ℝ → ℂ) (hn : ∀ t, f t ≠ 0) (hf : Differentiable ℝ f)
    (hc : Continuous (deriv f)) :
    ∃ L : C(ℝ,ℂ), (∀ t, Complex.exp (L t) = f t) ∧
      L 1 - L 0 = ∫ t in (0 : ℝ)..1, deriv f t / f t := by
  let g := fun t => deriv f t / f t
  have hg : Continuous g := hc.div hf.continuous hn
  let L := fun t => Complex.log (f 0) + ∫ u in (0 : ℝ)..t, g u
  have hL (t) : HasDerivAt L (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  let F := fun t => f t * Complex.exp (-L t)
  have hF (t) : HasDerivAt F 0 t := by
    have he : HasDerivAt F (deriv f t * Complex.exp (-L t) +
        f t * (Complex.exp (-L t) * -g t)) t := (hf t).hasDerivAt.mul (hL t).neg.cexp
    have vanishes : deriv f t * Complex.exp (-L t) + f t * (Complex.exp (-L t) * -g t) = 0 := by
      unfold g
      field_simp [hn t]
      <;> ring
    rwa [vanishes] at he
  refine ⟨⟨L,continuous_iff_continuousAt.mpr fun t => (hL t).continuousAt⟩,fun t => ?_,?_⟩
  · have e := is_const_of_deriv_eq_zero (f := F) (fun s => (hF s).differentiableAt)
      (fun s => (hF s).deriv) t 0
    have h0 : F 0 = 1 := by
      simp [F,L,Complex.exp_neg,Complex.exp_log (hn 0),hn 0]
    rw [h0] at e
    change f t * Complex.exp (-L t) = 1 at e
    rw [Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _),one_mul] at e
    exact e.symm
  · simp [L,g]

theorem p132_l32 (γ : PlaneLoop a) (h : RegularTrace γ) :
    WindingIntegral γ = (Degree ((bearing a).comp γ) : ℂ) := by
  obtain ⟨L,hL,hI⟩ := logAlong (displacement γ)
    (fun t => sub_ne_zero.mpr (γ (Wrap t)).property) h.1 h.2
  have e : Complex.exp (L 1) = Complex.exp (L 0) := by
    rw [hL,hL,displacement,displacement,show Wrap 1 = Wrap 0 from Chapter02.turn_ends.symm]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  let q : Paths ℝ := ⟨fun t => (L t.val).im / (2*π),by fun_prop⟩
  have hq : Lifts (((bearing a).comp γ).comp around) q := by
    apply ContinuousMap.ext
    intro t
    apply Circle.ext
    exact (angular (L t.val)).trans (congrArg NormedSpace.normalize (hL _))
  have hd : Degree ((bearing a).comp γ) = n := by
    apply Int.cast_injective (α := ℝ)
    rw [p127_l24 _ _ hq]
    change (L 1).im/(2*π) - (L 0).im/(2*π) = (n : ℝ)
    rw [hn]
    simp only [Complex.add_im,Complex.mul_I_im,Complex.mul_re,Complex.mul_im,
      Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.re_ofNat,Complex.im_ofNat,Complex.I_re,Complex.I_im]
    field_simp
    <;> ring
  rw [hd,WindingIntegral,p132_l17,← hI,hn,add_sub_cancel_left,
    mul_div_cancel_right₀ _ (by exact mul_ne_zero (by exact_mod_cast
      (show (2:ℝ)*π ≠ 0 by positivity)) Complex.I_ne_zero)]
abbrev WindingIsDegree := @p132_l32

theorem p132_l29 {γ δ : PlaneLoop a} (hγ : RegularTrace γ) (hδ : RegularTrace δ)
    (h : γ.Homotopic δ) : WindingIntegral γ = WindingIntegral δ := by
  rw [p132_l32 _ hγ,p132_l32 _ hδ,theorem_6_4_4 ((Homotopic.refl (bearing a)).comp h)]
abbrev WindingHomotopyInvariant := @p132_l29

def planarPower (n : ℤ) : PlaneLoop 0 :=
  ⟨fun z => ⟨(PowerMap n z).val,normOneNonzero (PowerMap n z).norm_coe⟩,by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (PowerMap n).continuous⟩

theorem p132_l28 (n : ℤ) : WindingIntegral (planarPower n) = (n : ℂ) := by
  let c : ℂ := n * (2 * π * Complex.I)
  have e : displacement (planarPower n) = fun t : ℝ => Complex.exp (t*c) := by
    funext t
    change (↑(Wrap t ^ n) : ℂ) - 0 = _
    rw [sub_zero,wrap_exp,← Circle.exp_intCast_mul,Circle.coe_exp]
    congr 1
    unfold c
    push_cast
    ring
  have h : RegularTrace (planarPower n) := by
    rw [RegularTrace,e]
    have hd (t : ℝ) := (((hasDerivAt_id' t).ofReal_comp).mul_const c).cexp
    exact ⟨fun t => (hd t).differentiableAt,by
      simp_rw [show deriv (fun t : ℝ => Complex.exp (t*c)) =
        (fun t : ℝ => Complex.exp (t*c) * (((1 : ℝ) : ℂ)*c)) from funext fun t => (hd t).deriv]
      fun_prop⟩
  have k : (bearing 0).comp (planarPower n) = PowerMap n := by
    apply ContinuousMap.ext
    intro z
    apply Circle.ext
    change NormedSpace.normalize ((PowerMap n z).val - 0) = _
    rw [sub_zero,normalize_eq_self_of_norm_eq_one (PowerMap n z).norm_coe]
  rw [p132_l32 _ h,k,example_6_4_3_degree]
abbrev WindingOfPowers := p132_l28

theorem figure_6_8 : WindingIntegral (planarPower 0) = 0 ∧
    WindingIntegral (planarPower 1) = 1 ∧ WindingIntegral (planarPower 2) = 2 := by
  simp [p132_l28]
abbrev WindingExamples := figure_6_8

structure p132_l38 (γ : C(Circle,ℂ)) where
  velocity : PlaneLoop 0
  tangent : ∀ t : ℝ, HasDerivAt (fun s => γ (Wrap s)) (velocity (Wrap t)).val t
abbrev Immersion := p132_l38

def p132_l40 {γ : C(Circle,ℂ)} (h : Immersion γ) : ℤ := Degree ((bearing 0).comp h.velocity)
abbrev RotationNumber := @p132_l40

end Laures.ABasicCourseInTopology.Chapter06
