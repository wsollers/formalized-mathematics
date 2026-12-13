import Bruckner.ElementaryRealAnalysis.Chapter12.Harmonic
import Bruckner.ElementaryRealAnalysis.Chapter12.LoomanBaire
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.TietzeExtension

/-! PDF 716, printed 694, lines 13–18. The sufficiency direction of the
Cauchy–Riemann assertion (Looman–Menchoff, with no exceptional points). -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 HarmonicCalculus Complex Filter Metric Set
open scoped Topology Interval

namespace Looman

variable {F : ℂ → ℂ} {N : Set ℂ}

private theorem ordered (hf : Continuous F) (ho : IsOpen N) (hd : Axial F N)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hi : Icc a b ×ℂ Icc c d ⊆ N) : circuit F a b c d = 0 := by
  have h (ε : ℝ) (he : 0 < ε) : ‖circuit F a b c d‖ ≤ 24 * ε * (b-a) * (d-c) := by
    apply sub_nonpos.mp
    change excess F ε a b c d ≤ 0
    by_contra! hp
    obtain ⟨s,t,u,v,hs,hst,ht,hu,_,hv,_,hcontact⟩ :=
      trim (excess_splits hf ε) hab hcd hp
    obtain ⟨y,hy,hn⟩ := hcontact.1
    exact hn (sound_of_axial hf ho hd he (x := s) (y := y)
      (hi ⟨⟨hs,hst.le.trans ht⟩, Icc_subset_Icc hu hv hy⟩))
  have hl := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 24).mul_const
    (b-a)).mul_const (d-c)
  have hb := ge_of_tendsto' hl (fun n => h (1 / (n + 1 : ℝ)) (by positivity))
  simp only [mul_zero, zero_mul] at hb
  exact norm_le_zero_iff.mp hb

private theorem reverseX (F : ℂ → ℂ) (a b c d : ℝ) :
    circuit F a b c d = -circuit F b a c d := by
  simp only [circuit, H, intervalIntegral.integral_symm a b]
  ring

private theorem reverseY (F : ℂ → ℂ) (a b c d : ℝ) :
    circuit F a b c d = -circuit F a b d c := by
  simp only [circuit, V, intervalIntegral.integral_symm c d]
  ring

theorem conservative (hf : Continuous F) (ho : IsOpen N) (hd : Axial F N) :
    IsConservativeOn F N := by
  have hor {a b c d : ℝ} (hcd : c ≤ d) (hi : uIcc a b ×ℂ Icc c d ⊆ N) :
      circuit F a b c d = 0 := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hi
      exact ordered hf ho hd h hcd hi
    · rw [uIcc_comm, uIcc_of_le h] at hi
      rw [reverseX, ordered hf ho hd h hcd hi, neg_zero]
  intro z w hi
  rw [eq_neg_iff_add_eq_zero, wedge_eq]
  unfold Rectangle at hi
  rcases le_total z.im w.im with h | h
  · rw [uIcc_of_le h] at hi
    exact hor h hi
  · rw [uIcc_comm z.im w.im, uIcc_of_le h] at hi
    rw [reverseY, hor h hi, neg_zero]

/-- Extend only to make the boundary integrals continuous functions of
unrestricted endpoints. The hypotheses on derivatives are used solely on
the smaller open ball, where the extension agrees locally with `F`. -/
theorem analytic (ho : IsOpen N) (hf : ContinuousOn F N) (hd : Axial F N) :
    AnalyticOnNhd ℂ F N := by
  intro z hz
  obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp ho z hz
  let r := ρ/2
  have hr : 0 < r := half_pos hρ
  have hc : closedBall z r ⊆ N := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
  letI : TietzeExtension.{0,0} ℂ :=
    TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  let f : C(closedBall z r, ℂ) :=
    ⟨(closedBall z r).restrict F, continuousOn_iff_continuous_restrict.mp (hf.mono hc)⟩
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall f
  have eq (w : ℂ) (hw : w ∈ ball z r) : (G : ℂ → ℂ) =ᶠ[𝓝 w] F := by
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    exact DFunLike.congr_fun hG (⟨x,ball_subset_closedBall hx⟩ : closedBall z r)
  have hg : Axial G (ball z r) := by
    intro w hw
    obtain ⟨a,h₁,h₂⟩ := hd w (hc (ball_subset_closedBall hw))
    exact ⟨a, h₁.congr_of_eventuallyEq (eq w hw), h₂.congr_of_eventuallyEq (eq w hw)⟩
  have hdiff : DifferentiableOn ℂ G (ball z r) :=
    (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).mp
      ⟨conservative G.continuous isOpen_ball hg, G.continuous.continuousOn⟩
  exact (hdiff.analyticOnNhd isOpen_ball z (mem_ball_self hr)).congr (eq z (mem_ball_self hr))

private theorem join {f : ℝ → ℂ} {a b : ℝ}
    (hu : HasDerivAt (fun t => (f t).re) a 0)
    (hv : HasDerivAt (fun t => (f t).im) b 0) : HasDerivAt f (xy a b) 0 :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hu.prodMk hv)

theorem axial_of_partials
    (hc : PlanarCauchyRiemannOn (realPart F) (imagPart F) (plane ⁻¹' N)) : Axial F N := by
  intro z hz
  let x : Rn 2 := !₂[z.re, z.im]
  obtain ⟨a,b,hu₁,hu₂,hv₁,hv₂⟩ := hc x hz
  have along (i : Fin 2) (s t : ℝ) (hu : HasPartialAt (realPart F) i x s)
      (hv : HasPartialAt (imagPart F) i x t) :
      HasDerivAt (fun h : ℝ => F (plane (x + h • Axis i))) (xy s t) 0 :=
    join (f := fun h => F (plane (x + h • Axis i))) hu hv
  have ex (t : ℝ) : plane (x + t • Axis 0) = z + t • (1 : ℂ) := by
    change plane (x + t • Axis 0) = plane x + t • (1 : ℂ)
    apply Complex.ext <;> simp [plane, p713_l08, Complex.real_smul]
  have ey (t : ℝ) : plane (x + t • Axis 1) = z + t • I := by
    change plane (x + t • Axis 1) = plane x + t • I
    apply Complex.ext <;> simp [plane, p713_l08, Complex.real_smul]
  refine ⟨xy a b, ?_, ?_⟩
  · simpa only [HasLineDerivAt, ex] using along 0 a b hu₁ hv₁
  · have e : I * xy a b = xy (-b) a := by
      apply Complex.ext <;> simp [xy, I_mul_re, I_mul_im]
    simpa only [HasLineDerivAt, ey, e] using along 1 (-b) a hu₂ hv₂

end Looman

/-- The printed converse requires continuity and the two real equations
throughout the region, not joint differentiability or continuous partials. -/
theorem p716_l14_sufficient {F : ℂ → ℂ} {N : Set ℂ} (ho : IsOpen N)
    (hf : ContinuousOn F N)
    (hc : PlanarCauchyRiemannOn (realPart F) (imagPart F) (plane ⁻¹' N)) :
    AnalyticOnNhd ℂ F N :=
  Looman.analytic ho hf (Looman.axial_of_partials hc)

abbrev ContinuousCauchyRiemannFunctionsAreAnalytic := @p716_l14_sufficient

end Bruckner.ElementaryRealAnalysis.Chapter12
