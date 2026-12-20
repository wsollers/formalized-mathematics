import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Wirtinger
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
open Complex Filter InnerProductSpace Metric Set
open scoped Real Topology
variable {U : Set ℂ} {f : ℂ → ℂ} {a z : ℂ} {r : ℝ}

theorem p009_l10 (z v : ℂ) :
    fderiv ℝ (id : ℂ → ℂ) z v =
      (fderiv ℝ Complex.re z v : ℂ) + I * fderiv ℝ Complex.im z v := by
  change fderiv ℝ (id : ℂ → ℂ) z v =
    (fderiv ℝ reCLM z v : ℂ) + I * fderiv ℝ imCLM z v
  rw [fderiv_id, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  exact p006_l17 v
abbrev CoordinateDifferential := p009_l10

abbrev p009_l14 := ball (0 : ℂ) 1
abbrev UnitDisc := p009_l14

theorem p009_l21 : UnitDisc = {z : ℂ | ‖z‖ < 1} ∧
    frontier UnitDisc = {z : ℂ | ‖z‖ = 1} := by
  unfold UnitDisc p009_l14
  rw [frontier_ball _ one_ne_zero]
  constructor <;> ext z <;> simp [Metric.mem_ball, Metric.mem_sphere]
abbrev UnitCircleBoundary := p009_l21

theorem p009_l26 :
    circleMap 0 1 '' Ioc 0 (2 * π) = frontier UnitDisc ∧
    ∀ t : ℝ, circleMap 0 1 t = Complex.exp (I * t) ∧
      HasDerivAt (circleMap 0 1) (I * Complex.exp (I * t)) t := by
  constructor
  · unfold UnitDisc p009_l14
    rw [frontier_ball _ one_ne_zero, image_circleMap_Ioc, abs_one]
  · intro t
    have e : circleMap 0 1 t = Complex.exp (I * t) := by
      simp [circleMap, mul_comm]
    exact ⟨e, by simpa only [e, mul_comm] using hasDerivAt_circleMap 0 1 t⟩
abbrev PositiveUnitParametrization := p009_l26

-- This circular case does not assert the Jordan-domain result.
theorem p011_l04 (hf : DiffContOnCl ℂ f (ball a r)) (hz : z ∈ ball a r) :
    f z = (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, r), f w / (w - z) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    (hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz).symm
abbrev CauchyOnDisc := @p011_l04

theorem p009_l28 (hf : DiffContOnCl ℂ f UnitDisc) (hz : z ∈ UnitDisc) :
    f z = (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, 1), f w / (w - z)) ∧
    f z = (2 * π : ℂ)⁻¹ * ∫ t : ℝ in 0..2 * π,
      f (Complex.exp (I * t)) * Complex.exp (I * t) / (Complex.exp (I * t) - z) := by
  refine ⟨p011_l04 hf hz, ?_⟩
  rw [p011_l04 hf hz, circleIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only; rw [deriv_circleMap, (p009_l26.2 t).1, smul_eq_mul]
  rw [mul_inv_rev]
  calc
    _ = (I⁻¹ * I) * ((2 * π : ℂ)⁻¹ *
        (f (Complex.exp (I * t)) * Complex.exp (I * t) / (Complex.exp (I * t) - z))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ I_ne_zero, one_mul]
abbrev AngularCauchyFormula := @p009_l28

theorem theorem_0_1_2 (hu : p006_l08 U) (hf : DifferentiableOn ℂ f U)
    (ha : a ∈ U) (hs : IsLUB ((norm ∘ f) '' U) ‖f a‖) :
    ∀ z ∈ U, f z = f a := by
  have hm : IsMaxOn (norm ∘ f) U a := fun z hz => hs.1 ⟨z, hz, rfl⟩
  exact fun _ hz => Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    hu.2.isPreconnected hu.1 hf ha hm hz
abbrev MaximumModulus := @theorem_0_1_2

theorem p009_l56 (hu : p006_l08 U) (hb : Bornology.IsBounded U) (hf : DiffContOnCl ℂ f U) :
    ∃ w ∈ frontier U, IsMaxOn (norm ∘ f) (closure U) w ∧ IsLUB ((norm ∘ f) '' U) ‖f w‖ := by
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hu.2.nonempty hf
  refine ⟨w, hw, hmax, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hmax (subset_closure hz)
  · intro b h
    have hc := (hf.continuousOn.norm w (frontier_subset_closure hw)).mono
      (subset_closure (s := U))
    exact ContinuousWithinAt.closure_le (f := fun z => ‖f z‖) (g := fun _ => b) (frontier_subset_closure hw)
      hc continuousWithinAt_const (fun z hz => h ⟨z, hz, rfl⟩)
abbrev BoundaryAttainsSupremum := @p009_l56

variable {u : ℂ → ℝ}

theorem p010_l04 (hu : IsOpen U) :
    HarmonicOnNhd u U ↔ ContDiffOn ℝ 2 u U ∧ ∀ z ∈ U,
      iteratedFDeriv ℝ 2 u z ![1, 1] + iteratedFDeriv ℝ 2 u z ![I, I] = 0 := by
  constructor
  · intro h
    refine ⟨h.contDiffOn, fun z hz => ?_⟩
    have e := (h z hz).2.eq_of_nhds
    rwa [laplacian_eq_iteratedFDeriv_complexPlane] at e
  · rintro ⟨h, hΔ⟩ z hz
    refine ⟨h.contDiffAt (hu.mem_nhds hz), ?_⟩
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    exact (eventually_mem_set.mpr (hu.mem_nhds hz)).mono hΔ
abbrev PlanarHarmonicity := @p010_l04

theorem p010_l16 (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    HarmonicOnNhd (fun z => (f z).re) U ∧ HarmonicOnNhd (fun z => (f z).im) U :=
  ⟨fun z hz => (hf.analyticAt (hu.mem_nhds hz)).harmonicAt_re,
   fun z hz => (hf.analyticAt (hu.mem_nhds hz)).harmonicAt_im⟩
abbrev HarmonicComponents := @p010_l16

theorem p010_l17 (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    HarmonicOnNhd (fun z => Real.log ‖f z‖) {z ∈ U | f z ≠ 0} :=
  fun z hz => (hf.analyticAt (hu.mem_nhds hz.1)).harmonicAt_log_norm hz.2
abbrev HarmonicLogModulus := @p010_l17

theorem p010_l18 (hu : IsOpen U) (h : HarmonicOnNhd u U) (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ F G : ℂ → ℂ,
      DifferentiableOn ℂ F (ball a r) ∧ DifferentiableOn ℂ G (ball a r) ∧
      ∀ z ∈ ball a r, (F z).re = u z ∧ (G z).im = u z := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hu a ha
  obtain ⟨F, hF, he⟩ := (h.mono hs).exists_analyticOnNhd_ball_re_eq
  refine ⟨r, hr, hs, F, fun z => I * F z, hF.differentiableOn,
    (differentiableOn_const I).mul hF.differentiableOn, fun z hz => ⟨he hz, ?_⟩⟩
  rw [I_mul_im]
  exact he hz
abbrev LocalHarmonicConjugates := @p010_l18

private theorem harmonicMax (hu : p006_l08 U) (h : HarmonicOnNhd u U) (ha : a ∈ U)
    (hm : ∀ z ∈ U, u z ≤ u a) : EqOn u (fun _ => u a) U := by
  obtain ⟨r, hr, hs, F, _, hd, _, e⟩ := p010_l18 hu.1 h ha
  have ha' := mem_ball_self (x := a) hr
  have hmax : IsMaxOn (norm ∘ (fun z => Complex.exp (F z))) (ball a r) a := by
    intro z hz
    change ‖Complex.exp (F z)‖ ≤ ‖Complex.exp (F a)‖
    rw [Complex.norm_exp, Complex.norm_exp, (e z hz).1, (e a ha').1, Real.exp_le_exp]
    exact hm z (hs hz)
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball a r).isPreconnected isOpen_ball hd.cexp ha' hmax
  have han : AnalyticOnNhd ℝ u U := fun z hz => HarmonicAt.analyticAt (h z hz)
  apply han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu.2.isPreconnected ha
  filter_upwards [ball_mem_nhds a hr] with z hz
  have he : ‖Complex.exp (F z)‖ = ‖Complex.exp (F a)‖ := hconst hz
  rw [Complex.norm_exp, Complex.norm_exp, (e z hz).1, (e a ha').1] at he
  exact Real.exp_injective he

theorem theorem_0_1_3 (hu : p006_l08 U) (h : HarmonicOnNhd u U) (ha : a ∈ U)
    (he : IsLUB (u '' U) (u a) ∨ IsGLB (u '' U) (u a)) :
    ∀ z ∈ U, u z = u a := by
  rcases he with he | he
  · exact fun _ hz => harmonicMax hu h ha (fun y hy => he.1 ⟨y, hy, rfl⟩) hz
  · have hc := harmonicMax hu h.neg ha (fun y hy => neg_le_neg (he.1 ⟨y, hy, rfl⟩))
    exact fun _ hz => neg_injective (hc hz)
abbrev HarmonicExtremum := @theorem_0_1_3

section Contrast
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem quadraticSecond (a b c d : ℝ) :
    deriv (deriv (fun t : ℝ => (a + t * b) ^ 2 - (c + t * d) ^ 2)) 0 =
      2 * b ^ 2 - 2 * d ^ 2 := by
  have h (t a b : ℝ) : HasDerivAt (fun u : ℝ => a + u * b) b t := by
    simpa using ((hasDerivAt_id' t).mul_const b).const_add a
  have e : deriv (fun t : ℝ => (a + t * b) ^ 2 - (c + t * d) ^ 2) =
      fun t => 2 * (a + t * b) * b - 2 * (c + t * d) * d := by
    funext t
    apply HasDerivAt.deriv
    apply (((h t a b).pow 2).sub ((h t c d).pow 2)).congr_deriv
    norm_num
  rw [e]
  apply HasDerivAt.deriv
  apply ((((h 0 a b).const_mul 2).mul_const b).sub
    (((h 0 c d).const_mul 2).mul_const d)).congr_deriv
  ring

-- Contract the second real partials in the two coordinate directions per complex axis.
def realTrace (u : (ι → ℂ) → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ k : ι, (deriv (deriv (fun t : ℝ => u (x + t • (Pi.single k (1 : ℂ) : ι → ℂ)))) 0 +
    deriv (deriv (fun t : ℝ => u (x + t • (Pi.single k I : ι → ℂ)))) 0)

theorem p010_l20 (i j : ι) (hij : i ≠ j) :
    ∃ u : (ι → ℂ) → ℝ, ContDiff ℝ 2 u ∧ (∀ x, realTrace u x = 0) ∧
      ¬ ∃ (V : Set (ι → ℂ)) (F : (ι → ℂ) → ℂ), IsOpen V ∧ 0 ∈ V ∧
        DifferentiableOn ℂ F V ∧ ∀ x ∈ V, (F x).re = u x := by
  let u := fun x : ι → ℂ => (x i).re ^ 2 - (x j).re ^ 2
  have c (k : ι) : ContDiff ℝ 2 (fun x : ι → ℂ => (x k).re) :=
    reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  refine ⟨u, ((c i).pow 2).sub ((c j).pow 2), ?_, ?_⟩
  · intro x
    have e (v : ι → ℂ) :
        deriv (deriv (fun t : ℝ => u (x + t • v))) 0 = 2 * (v i).re ^ 2 - 2 * (v j).re ^ 2 := by
      simpa only [u, Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul] using
        quadraticSecond (x i).re (v i).re (x j).re (v j).re
    have a (k l : ι) : 2 * (((Pi.single k (1 : ℂ) : ι → ℂ)) l).re ^ 2 = if k = l then 2 else 0 := by
      by_cases h : k = l
      · subst l; simp
      · simp [Pi.single_apply, h, Ne.symm h]
    have b (k l : ι) : (((Pi.single k I : ι → ℂ)) l).re = 0 := by
      by_cases h : k = l
      · subst l; simp
      · simp [Pi.single_apply, h, Ne.symm h]
    simp only [realTrace, e, a, b]
    simp [Finset.sum_sub_distrib]
  · rintro ⟨V, F, ho, hv, hd, he⟩
    let L := fun z : ℂ => z • (Pi.single i (1 : ℂ))
    have hL : Differentiable ℂ L := by unfold L; fun_prop
    have h0 : 0 ∈ L ⁻¹' V := by simpa [L] using hv
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (ho.preimage hL.continuous) 0 h0
    have hg : DifferentiableOn ℂ (F ∘ L) (ball 0 r) :=
      hd.comp hL.differentiableOn (fun _ hz => hs hz)
    let g := fun z => (F (L z)).re
    have e (z) (hz : z ∈ ball 0 r) : g z = z.re ^ 2 := by
      change (F (L z)).re = _
      rw [he _ (hs hz)]
      simp [u, L, Pi.single_apply, hij, hij.symm]
    have hz := mem_ball_self (x := (0 : ℂ)) hr
    have hmin : IsGLB (g '' ball 0 r) (g 0) := by
      refine ⟨?_, fun _ hb => hb ⟨0, hz, rfl⟩⟩
      rintro _ ⟨z, h, rfl⟩
      rw [e z h, e 0 hz, zero_re, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    have hdom : p006_l08 (ball (0 : ℂ) r) :=
      ⟨isOpen_ball, ⟨⟨0, hz⟩, (convex_ball _ _).isPreconnected⟩⟩
    obtain ⟨t, ht, htr⟩ := exists_between hr
    have ht' : (t : ℂ) ∈ ball 0 r := by simpa [mem_ball, abs_of_pos ht] using htr
    have contra : g t = g 0 := theorem_0_1_3 hdom (p010_l16 isOpen_ball hg).1 hz
      (Or.inr hmin) _ ht'
    rw [e t ht', e 0 hz, ofReal_re, zero_re] at contra
    nlinarith
abbrev HarmonicNeedNotBeLocalRealPart := @p010_l20
end Contrast

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
