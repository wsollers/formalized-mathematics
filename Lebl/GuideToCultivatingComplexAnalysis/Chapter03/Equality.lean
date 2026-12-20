import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Parameters

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Filter Metric MeasureTheory Chapter02
open scoped Real
open scoped ComplexConjugate Topology
variable {U : Set ℂ} {f : ℂ → ℂ} {r : ℝ}

theorem p080_l07 {G : ℝ → ℂ} {a : ℂ} (c : Continuous G)
    (h : ∀ t, ‖G t‖ ≤ ‖a‖) (e : (∫ t in 0..2*π, G t) = 2*π*a) :
    ∀ t ∈ Icc 0 (2*π), G t = a := by
  let g := fun t => ‖a‖^2 - (conj a * G t).re
  have u : Continuous g := by unfold g; fun_prop
  have n (t) : 0 ≤ g t := by
    apply sub_nonneg.mpr
    apply (re_le_norm _).trans
    rw [norm_mul,norm_conj,sq]
    exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)
  have z : (∫ t in 0..2*π, g t) = 0 := by
    have k : Continuous (fun t => conj a * G t) := by fun_prop
    unfold g
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun t => (conj a * G t).re) from continuous_re.comp k).intervalIntegrable _ _)]
    have q : (∫ t in 0..2*π, (conj a * G t).re) =
        (∫ t in 0..2*π, conj a * G t).re :=
      intervalIntegral.intervalIntegral_re (k.intervalIntegrable _ _)
    rw [q,intervalIntegral.integral_const_mul,e,intervalIntegral.integral_const]
    rw [show conj a * (2*π*a) = 2*π*(conj a*a) by ring,Complex.conj_mul']
    simp [smul_eq_mul,mul_assoc,← ofReal_pow]
  intro t ht
  have v : g t = 0 := by
    by_contra j
    exact (intervalIntegral.integral_pos Real.two_pi_pos u.continuousOn
      (fun x _ => n x) ⟨t,ht,(n t).lt_of_ne (Ne.symm j)⟩).ne z.symm
  have m : ‖G t‖^2 ≤ ‖a‖^2 := pow_le_pow_left₀ (norm_nonneg _) (h t) _
  have l : ‖G t - a‖^2 = ‖G t‖^2 - ‖a‖^2 + 2*g t := by
    simp [g,← normSq_eq_norm_sq,normSq_apply,mul_re]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (G t - a)]))
abbrev MeanEqualityForcesConstant := @p080_l07

theorem exercise_3_3_27 (o : IsOpen U) (c : IsPreconnected U) (s : closedBall 0 r ⊆ U)
    (p : 0 < r) (d : DifferentiableOn ℂ f U) (n : ℕ)
    (h : ‖iteratedDeriv n f 0‖ = n.factorial * SupNorm f (sphere 0 r) / r^n) :
    ∃ a : ℂ, ∀ z ∈ U, f z = a*z^n := by
  let a := taylor f 0 n
  let γ := circleMap 0 r
  let G := fun t => f (γ t) / (γ t)^n
  have v : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have m (t) : γ t ∈ sphere 0 r := circleMap_mem_sphere _ p.le _
  have q (t) : γ t ≠ 0 := circleMap_ne_center p.ne'
  have k : Continuous G := by
    apply Continuous.div _ ((continuous_circleMap _ _).pow _) (fun t => pow_ne_zero n (q t))
    exact continuous_iff_continuousAt.mpr fun t => (d.continuousOn.continuousAt
      (o.mem_nhds (s (sphere_subset_closedBall (m t))))).comp (continuous_circleMap _ _).continuousAt
  have b (t) : ‖G t‖ ≤ ‖a‖ := by
    obtain ⟨w,hw,u,l⟩ := maxValue (isCompact_sphere (0:ℂ) r) ⟨γ 0,m 0⟩
      (d.continuousOn.mono (sphere_subset_closedBall.trans s))
    have e : ‖a‖ = SupNorm f (sphere 0 r) / r^n := by
      rw [(theorem_3_3_8 (d.mono s) p n).1,h]
      have a : (n.factorial:ℝ) ≠ 0 := by positivity
      field_simp
    rw [e,u,norm_div,norm_pow,show ‖γ t‖ = r by simpa [mem_sphere] using m t]
    exact div_le_div_of_nonneg_right (l _ (m t)) (by positivity)
  have e : (∫ t in 0..2*π, G t) = 2*π*a := by
    have j := theorem_3_3_4 (d.mono s) n (mem_ball_self p)
    have H : (∮ z in C(0,r), f z/(z-0)^(n+1)) = I * (∫ t in 0..2*π, G t) := by
      unfold circleIntegral
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only; rw [smul_eq_mul,deriv_circleMap,sub_zero,pow_succ]
      change γ t * I * (f (γ t) / (γ t ^ n * γ t)) = I * (f (γ t) / γ t ^ n)
      field_simp [q t]
    unfold a taylor
    rw [j,H]
    have l : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold τ
    field_simp [I_ne_zero]
  have J : EqOn f (fun z => a*z^n) (sphere 0 r) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := (show z ∈ γ '' Icc 0 (2*π) by
      rw [(p056_l47 0 p).2.1]; exact hz)
    exact (div_eq_iff (pow_ne_zero _ (q t))).mp (p080_l07 k b e _ ht)
  have D : Differentiable ℂ (fun z => a*z^n) := by fun_prop
  have H := p069_l17 (d.mono s) D.differentiableOn J
  exact ⟨a,fun z hz => (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq
    (D.differentiableOn.analyticOnNhd o) c (s (mem_closedBall_self p.le))
    ((eventually_mem_set.mpr (ball_mem_nhds (0:ℂ) p)).mono fun _ hw => H hw) hz⟩
abbrev CauchyExtremalMonomial := @exercise_3_3_27

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
