import Hunter.AnIntroductionToRealAnalysis.Chapter06.Differentiation
import Hunter.AnIntroductionToRealAnalysis.Chapter04.Oscillation
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Chapter04 FormalMultilinearSeries
open scoped ENNReal ContDiff Nat

variable {f g : ℝ → ℝ} {a b c x : ℝ} {s : Set ℝ}

def p089_l31 (f : ℝ → ℝ) (c : ℝ) (k : ℕ) := TaylorCoefficient f k c
abbrev TaylorData := p089_l31

theorem p088_l40 {n : ℕ} (h : HasOrders f (n + 1) (Ioo a b)) (hc : c ∈ Ioo a b) :
    Tendsto (fun t => f t - jet f n c t) (𝓝 c) (𝓝 0) ∧
    ∀ t ∈ Ioo a b, ∃ ξ ∈ uIcc c t, (c ≠ t → ξ ∈ uIoo c t) ∧
      f t = jet f n c t + iteratedDeriv (n + 1) f ξ / (n + 1)! * (t - c) ^ (n + 1) := by
  refine ⟨?_, fun _ ht => theorem_4_41 h hc ht⟩
  have hf : ContinuousAt f c := by
    simpa using (h 0 (Nat.succ_pos _) c hc).continuousAt
  have hp : ContinuousAt (jet f n c) c := by
    unfold jet definition_4_34
    fun_prop
  simpa [jet_self] using (hf.tendsto.sub hp.tendsto)

abbrev FixedDegreeLocalError := @p088_l40

theorem p088_l44 {u : ℕ → ℝ} {R : ℝ≥0∞} (h : Represents u c R f) (hx : ‖x - c‖ₑ < R) :
    u = TaylorData f c ∧ Tendsto (fun n => jet f n c x) atTop (𝓝 (f x)) := by
  have he : u = TaylorData f c := funext (theorem_6_16 h (bot_le.trans_lt hx)).2
  have ht := h x hx
  rw [he] at ht
  exact ⟨he, (tendsto_add_atTop_iff_nat 1).mpr
    (show Tendsto (Chapter05.scalarPrefixes (atPoint (TaylorData f c) c x)) atTop (𝓝 (f x))
      from ht)⟩

abbrev FixedArgumentTaylorConvergence := @p088_l44

theorem definition_6_21 (k : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    ContDiffOn ℝ k f (Ioo a b) ↔
      (∀ j ≤ k, ContinuousOn (iteratedDerivWithin j f (Ioo a b)) (Ioo a b)) ∧
      ∀ j < k, DifferentiableOn ℝ (iteratedDerivWithin j f (Ioo a b)) (Ioo a b) :=
  contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_Ioo.uniqueDiffOn

abbrev ContinuousDerivativeOrders := definition_6_21

theorem p089_l05 (f : ℝ → ℝ) (a b : ℝ) :
    ContDiffOn ℝ ∞ f (Ioo a b) ↔ InfinitelyDifferentiable f a b := by
  constructor
  · intro h n k _ t ht
    have hd := h.differentiableOn_iteratedDerivWithin (m := k) (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
      isOpen_Ioo.uniqueDiffOn
    have he : EqOn (iteratedDerivWithin k f (Ioo a b)) (iteratedDeriv k f) (Ioo a b) :=
      iteratedDerivWithin_of_isOpen isOpen_Ioo
    exact ((hd.congr he.symm) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  · intro h
    apply contDiffOn_of_differentiableOn_deriv
    intro m _
    have hd : DifferentiableOn ℝ (iteratedDeriv m f) (Ioo a b) :=
      fun t ht => (h (m + 1) m (Nat.lt_succ_self _) t ht).differentiableWithinAt
    exact hd.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo)

abbrev AllOrdersGiveSmoothness := p089_l05

theorem p089_l07 (h : InfinitelyDifferentiable f a b) (k : ℕ) :
    ContinuousOn (iteratedDeriv k f) (Ioo a b) :=
  fun t ht => (h (k + 1) k (Nat.lt_succ_self _) t ht).continuousAt.continuousWithinAt

abbrev SuccessorImpliesContinuity := @p089_l07

theorem p089_l09 :
    HasOrders ripple 1 (Ioo (-1) 1) ∧ ¬ ContinuousOn (iteratedDeriv 1 ripple) (Ioo (-1) 1) := by
  constructor
  · intro k hk x _
    have : k = 0 := by omega
    rw [this, iteratedDeriv_zero]
    exact example_4_9.2.2 x
  · rw [iteratedDeriv_one]
    exact fun h => p047_l23.2 (h.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num)))

abbrev OneDerivativeNeedNotBeContinuous := p089_l09

theorem definition_6_22 (f : ℝ → ℝ) (c : ℝ) :
    AnalyticAt ℝ f c ↔ ∃ u : ℕ → ℝ, ∃ R : ℝ≥0∞, 0 < R ∧ Represents u c R f := by
  constructor
  · rintro ⟨p, R, hp⟩
    refine ⟨p.coeff, R, hp.r_pos, fun t ht => ordered_of_hasSum ?_⟩
    have hm : t ∈ Metric.eball c R := by rwa [Metric.mem_eball, edist_eq_enorm_sub]
    unfold atPoint Terms definition_6_1
    simpa only [apply_eq_pow_smul_coeff, smul_eq_mul,
      mul_comm] using hp.hasSum_sub hm
  · rintro ⟨u, R, hr, h⟩
    have hp := hr.trans_le h.radius_bound
    have he : value u c =ᶠ[𝓝 c] f := by
      filter_upwards [Metric.eball_mem_nhds c hr] with t ht
      rw [Metric.mem_eball, edist_eq_enorm_sub] at ht
      exact tendsto_nhds_unique (represents_value u c t (ht.trans_le h.radius_bound)) (h t ht)
    exact (analyticAt_congr (𝕜 := ℝ) he).mp (scalar_ball u c hp).analyticAt

abbrev LocalOrderedAnalyticity := definition_6_22

theorem p089_l12 (f : ℝ → ℝ) (a b : ℝ) :
    AnalyticOnNhd ℝ f (Ioo a b) ↔
      ∀ c ∈ Ioo a b, ∃ u R, 0 < R ∧ Represents u c R f :=
  forall_congr' fun c => forall_congr' fun _ => definition_6_22 f c

abbrev AnalyticOnOpenInterval := p089_l12

theorem p089_l18 (hf : AnalyticOnNhd ℝ f s) :
    ContDiffOn ℝ ∞ f s ∧ ∀ c ∈ s, ∃ R : ℝ≥0∞, 0 < R ∧ Represents (TaylorData f c) c R f := by
  refine ⟨hf.contDiffOn_of_completeSpace, fun c hc => ?_⟩
  obtain ⟨u, R, hp, h⟩ := (definition_6_22 _ _).mp (hf c hc)
  have e : u = TaylorData f c := funext (theorem_6_16 h hp).2
  exact ⟨R, hp, e ▸ h⟩

abbrev AnalyticImpliesSmoothAndTaylor := @p089_l18

theorem p092_l49 (hs : IsPreconnected s) (hf : AnalyticOnNhd ℝ f s)
    (hg : AnalyticOnNhd ℝ g s) (hc : c ∈ s)
    (he : ∀ n, iteratedDeriv n f c = iteratedDeriv n g c) : EqOn f g s := by
  obtain ⟨r, hr, h⟩ := (p089_l18 hf).2 c hc
  obtain ⟨t, ht, k⟩ := (p089_l18 hg).2 c hc
  have e : TaylorData f c = TaylorData g c := by
    funext n; exact congrArg (fun z : ℝ => z / n !) (he n)
  rw [e] at h
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hs hc
  filter_upwards [Metric.eball_mem_nhds c hr, Metric.eball_mem_nhds c ht] with x hx hy
  rw [Metric.mem_eball, edist_eq_enorm_sub] at hx hy
  exact tendsto_nhds_unique (h x hx) (k x hy)

abbrev AnalyticDeterminationFromOneJet := @p092_l49

theorem p093_l06 (hf : AnalyticOnNhd ℝ f univ) (hab : a < b)
    (hz : ∀ t ∈ Ioo a b, f t = 0) : f = 0 := by
  obtain ⟨c, h, g⟩ := exists_between hab
  apply hf.eq_of_eventuallyEq (analyticOnNhd_const (v := 0)) (z₀ := c)
  filter_upwards [Ioo_mem_nhds h g] with t ht
  exact hz t ht

abbrev VanishingOnAnInterval := @p093_l06

end Hunter.AnIntroductionToRealAnalysis.Chapter06
