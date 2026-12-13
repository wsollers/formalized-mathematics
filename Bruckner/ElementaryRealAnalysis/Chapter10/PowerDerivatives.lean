import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTests
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-! §10.4.3. `Metric.eball c R` is the open interval of convergence, including
the case `R = ⊤`. A differentiated series starts with the old linear term.
The pointwise hypotheses and conclusions concern ordered partial sums. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set FormalMultilinearSeries
open Chapter03 (OrderedSum PowerSeriesTerms)
open scoped Topology NNReal ENNReal

variable {a b : ℕ → ℝ} {c x ρ : ℝ} {f g : ℝ → ℝ} {R : ℝ≥0∞}

abbrev p630_l19 (a : ℕ → ℝ) (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * a (n + 1)

abbrev DerivativeCoefficients := p630_l19

theorem p630_l14 (a : ℕ → ℝ) (c x : ℝ) (n : ℕ) :
    HasDerivAt (Chapter09.FunctionPartialSum (CenteredTerms a c) (n + 1))
      (Chapter09.FunctionPartialSum (CenteredTerms (DerivativeCoefficients a) c) n x) x := by
  have hd (k : ℕ) : HasDerivAt (CenteredTerms a c (k + 1))
      (CenteredTerms (DerivativeCoefficients a) c k x) x := by
    change HasDerivAt (fun y => a (k + 1) * (y - c)^(k + 1))
      (((k + 1 : ℕ) : ℝ) * a (k + 1) * (x - c)^k) x
    apply ((((hasDerivAt_id' x).sub_const c).fun_pow (k + 1)).const_mul (a (k + 1))).congr_deriv
    rw [Nat.add_sub_cancel, mul_one]
    ring
  have hs := (HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k => CenteredTerms a c (k + 1))
    (A' := fun k => CenteredTerms (DerivativeCoefficients a) c k x)
    (fun k _ => hd k)).add_const (a 0)
  change HasDerivAt (fun y => ∑ k ∈ Finset.range (n + 1), CenteredTerms a c k y)
    (∑ k ∈ Finset.range n, CenteredTerms (DerivativeCoefficients a) c k x) x
  simpa only [Finset.sum_range_succ', CenteredTerms, definition_10_1, PowerSeriesTerms,
    Chapter03.p193_l22, pow_zero, mul_one] using hs

abbrev DifferentiatePowerSeriesPrefixes := p630_l14

private theorem shiftedRadius (a : ℕ → ℝ) :
    SeriesRadius (fun n => a (n + 1)) = SeriesRadius a := by
  calc
    _ = (ofScalars ℝ a).shift.radius := by
      change (ofScalars ℝ (fun n => a (n + 1))).radius = _
      apply le_antisymm <;> apply radius_le_of_le <;> intro n <;>
        simp only [FormalMultilinearSeries.shift, ContinuousMultilinearMap.curryRight_norm,
          ofScalars_norm, Nat.succ_eq_add_one, le_refl]
    _ = _ := (ofScalars ℝ a).radius_shift

private theorem tailRadius (a : ℕ → ℝ) (m : ℕ) :
    SeriesRadius (fun n => a (n + m)) = SeriesRadius a := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [Nat.add_assoc, Nat.add_comm 1 m, Nat.succ_eq_add_one] using
      (shiftedRadius (fun n => a (n + m))).trans ih

private theorem weightedRadius (a : ℕ → ℝ) :
    SeriesRadius (fun n => ((n + 1 : ℕ) : ℝ) * a n) = SeriesRadius a := by
  change (ofScalars ℝ (fun n => ((n + 1 : ℕ) : ℝ) * a n)).radius = (ofScalars ℝ a).radius
  apply le_antisymm
  · apply radius_le_of_le
    intro n
    rw [ofScalars_norm, ofScalars_norm, norm_mul, Real.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.le_add_left 1 n)
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    obtain ⟨q, hq, C, _, hC⟩ := (ofScalars ℝ a).norm_mul_pow_le_mul_pow_of_lt_radius hr
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) := by
      simpa only [Nat.choose_one_right] using
        summable_choose_mul_geometric_of_norm_lt_one 1
          (show ‖q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hq.1]; exact hq.2)
    apply le_radius_of_summable
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _)
      (pow_nonneg r.coe_nonneg n)) ?_ (hs.mul_left C)
    intro n
    specialize hC n
    rw [ofScalars_norm] at hC
    rw [ofScalars_norm, norm_mul, Real.norm_natCast, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (n + 1))).trans_eq (by ring)

theorem lemma_10_15 (a : ℕ → ℝ) :
    SeriesRadius (DerivativeCoefficients a) = SeriesRadius a :=
  (weightedRadius (fun n => a (n + 1))).trans (shiftedRadius a)

abbrev DifferentiatingPreservesTheRadius := lemma_10_15

theorem p630_l23 (a : ℕ → ℝ) :
    SeriesRadius a = (RootGrowth a)⁻¹ ∧
    SeriesRadius (DerivativeCoefficients a) =
      (RootGrowth (fun k => (k : ℝ) * a k))⁻¹ ∧
    Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  exact ⟨(definition_10_7_iff a).1, (shiftedRadius (fun k => (k : ℝ) * a k)).trans
    (definition_10_7_iff _).1, tendsto_rpow_div.comp tendsto_natCast_atTop_atTop⟩

abbrev RootFormulasForPowerSeriesAndDerivative := p630_l23

theorem p631_l24 {K : Set ℝ} (hK : IsCompact K)
    (hi : K ⊆ Metric.eball c (SeriesRadius a)) :
    Chapter09.UniformSeriesOn (CenteredTerms (DerivativeCoefficients a) c)
      (fun x => ∑' k, CenteredTerms (DerivativeCoefficients a) c k x) K := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · refine Metric.tendstoUniformlyOn_iff.mpr fun _ _ =>
      Eventually.of_forall fun _ y hy => (notMem_empty y hy).elim
  obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn hn
    (show ContinuousOn (fun x : ℝ => |x - c|) K from
      (continuous_id.sub continuous_const).abs.continuousOn)
  have h : ENNReal.ofReal |t - c| < SeriesRadius (DerivativeCoefficients a) := by
    rw [lemma_10_15]
    simpa only [Metric.mem_eball, edist_dist, Real.dist_eq] using hi ht
  refine tendstoUniformlyOn_tsum_nat (f := CenteredTerms (DerivativeCoefficients a) c)
    (Chapter03.powerAbsoluteInside (a := DerivativeCoefficients a) (x := t - c) h) ?_
  intro n y hy
  simp only [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
    Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (isMaxOn_iff.mp hmax y hy) n) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

abbrev DerivativeSeriesUniformOnInteriorCompactSets := @p631_l24

theorem p631_l25 (hx : x ∈ Metric.eball c R) :
    ∃ r : ℝ, x ∈ Metric.ball c r ∧ Metric.closedBall c r ⊆ Metric.eball c R := by
  obtain ⟨r, hxr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (Metric.mem_eball.mp hx)
  refine ⟨r, ?_, ?_⟩
  · rw [← Metric.eball_coe]
    exact hxr
  · intro y hy
    rw [Metric.mem_eball, edist_dist]
    exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy)).trans_eq
      ENNReal.ofReal_coe_nnreal) hrR

abbrev InteriorPointInsideACompactSubinterval := @p631_l25

private theorem differentiateInside (hr : R ≤ SeriesRadius a)
    (hf : RepresentsOn a c f (Metric.eball c R)) :
    (∀ x ∈ Metric.eball c R, DifferentiableAt ℝ f x) ∧
    RepresentsOn (DerivativeCoefficients a) c (deriv f) (Metric.eball c R) := by
  have step (x : ℝ) (hx : x ∈ Metric.eball c R) :
      DifferentiableAt ℝ f x ∧
      OrderedSum (fun k => CenteredTerms (DerivativeCoefficients a) c k x) (deriv f x) := by
    obtain ⟨r, hx', hs⟩ := p631_l25 hx
    have hu : TendstoUniformlyOn
        (Chapter09.FunctionPartialSum (CenteredTerms (DerivativeCoefficients a) c))
        (fun y => ∑' k, CenteredTerms (DerivativeCoefficients a) c k y) atTop
        (Metric.closedBall c r) :=
      p631_l24 (isCompact_closedBall _ _) (hs.trans (Metric.eball_subset_eball hr))
    have hu' := hu.mono Metric.ball_subset_closedBall
    have hd := hasDerivAt_of_tendstoUniformlyOn
      (f := fun n => Chapter09.FunctionPartialSum (CenteredTerms a c) (n + 1)) (g := f)
      Metric.isOpen_ball hu' (Eventually.of_forall fun n y _ => p630_l14 a c y n)
      (fun y hy => (Chapter03.p143_l06 (fun k => CenteredTerms a c k y) _).mp
        (hf y (hs (Metric.ball_subset_closedBall hy)))) hx'
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hu'.tendsto_at hx'
  exact ⟨fun y hy => (step y hy).1, fun y hy => (step y hy).2⟩

theorem theorem_10_16 (_hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a c f (Metric.eball c (SeriesRadius a))) :
    (∀ x ∈ Metric.eball c (SeriesRadius a), DifferentiableAt ℝ f x) ∧
    RepresentsOn (DerivativeCoefficients a) c (deriv f) (Metric.eball c (SeriesRadius a)) :=
  differentiateInside le_rfl hf

abbrev DifferentiatePowerSeriesInTheOpenInterval := @theorem_10_16

theorem p631_l29 (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a c f (Metric.eball c (SeriesRadius a))) :
    RepresentsOn (fun n => ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * a (n + 2))
      c (deriv (deriv f)) (Metric.eball c (SeriesRadius a)) := by
  have he : DerivativeCoefficients (DerivativeCoefficients a) =
      fun n => ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * a (n + 2) := by
    funext n
    change ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * a (n + 2)) = _
    ring
  rw [← he]
  exact (differentiateInside (lemma_10_15 a).symm.le (theorem_10_16 hR hf).2).2

abbrev SecondDerivativePowerSeries := @p631_l29

theorem p632_l04 (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a c f (Metric.eball c (SeriesRadius a)))
    (hx : x ∈ Metric.eball c (SeriesRadius a)) :
    OrderedSum (fun k => CenteredTerms a c (4 + k) x)
      (f x - (a 0 + a 1 * (x - c) + a 2 * (x - c)^2 + a 3 * (x - c)^3)) ∧
    OrderedSum (fun k => CenteredTerms (DerivativeCoefficients a) c (3 + k) x)
      (deriv f x - (a 1 + 2 * a 2 * (x - c) + 3 * a 3 * (x - c)^2)) ∧
    OrderedSum (fun k => ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) *
      a (k + 4) * (x - c)^(2 + k))
      (deriv (deriv f) x - (2 * a 2 + 3 * 2 * a 3 * (x - c))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (Chapter03.p145_l26 (fun k => CenteredTerms a c k x) 4 _).mp (hf x hx)
    norm_num [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
      Finset.sum_range_succ] at h ⊢
    exact h
  · have h := (Chapter03.p145_l26 (fun k => CenteredTerms (DerivativeCoefficients a) c k x)
      3 _).mp ((theorem_10_16 hR hf).2 x hx)
    norm_num [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
      DerivativeCoefficients, p630_l19, Finset.sum_range_succ] at h ⊢
    exact h
  · let d := fun n : ℕ => ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * a (n + 2)
    have h := (Chapter03.p145_l26 (fun k => CenteredTerms d c k x) 2 _).mp
      (p631_l29 hR hf x hx)
    have e (k : ℕ) : CenteredTerms d c (2 + k) x =
        ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * a (k + 4) * (x - c)^(2 + k) := by
      change (((2 + k + 2 : ℕ) : ℝ) * ((2 + k + 1 : ℕ) : ℝ) * a (2 + k + 2)) * _ = _
      rw [show 2 + k + 2 = k + 4 by omega, show 2 + k + 1 = k + 3 by omega]
    simp only [e] at h
    norm_num [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22, d,
      Finset.sum_range_succ] at h ⊢
    exact h

abbrev InitialTermsOfTheFirstThreePowerSeries := @p632_l04

theorem p632_l08 (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a c f (Metric.eball c (SeriesRadius a))) :
    f c = a 0 ∧ deriv f c = a 1 ∧ deriv (deriv f) c = 2 * a 2 := by
  have value {u : ℕ → ℝ} {v : ℝ → ℝ}
      (h : RepresentsOn u c v (Metric.eball c (SeriesRadius a))) : v c = u 0 :=
    Chapter03.theorem_3_7 (h c (Metric.mem_eball_self hR)) (p616_l28 u c).1
  refine ⟨value hf, ?_, ?_⟩
  · simpa [DerivativeCoefficients, p630_l19] using value (theorem_10_16 hR hf).2
  · simpa using value (p631_l29 hR hf)

abbrev FunctionAndFirstTwoDerivativesAtTheCenter := @p632_l08

/-- After `m` derivatives, the term indexed by `n` came from degree `n + m`. -/
abbrev p632_l12 (a : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ((n + m).descFactorial m : ℝ) * a (n + m)

abbrev IteratedDerivativeCoefficients := p632_l12

private theorem nextCoefficients (a : ℕ → ℝ) (m : ℕ) :
    IteratedDerivativeCoefficients a (m + 1) =
      DerivativeCoefficients (IteratedDerivativeCoefficients a m) := by
  funext n
  change ((n + (m + 1)).descFactorial (m + 1) : ℝ) * a (n + (m + 1)) =
    ((n + 1 : ℕ) : ℝ) * (((n + 1 + m).descFactorial m : ℝ) * a (n + 1 + m))
  rw [Nat.descFactorial_succ, show n + (m + 1) = n + 1 + m by omega,
    Nat.add_sub_cancel, Nat.cast_mul, mul_assoc]

theorem exercise_10_4_1 (hR : 0 < R) (hr : R ≤ SeriesRadius a)
    (hf : RepresentsOn a c f (Metric.eball c R)) (m : ℕ) :
    SeriesRadius (IteratedDerivativeCoefficients a m) = SeriesRadius a ∧
    RepresentsOn (IteratedDerivativeCoefficients a m) c (iteratedDeriv m f) (Metric.eball c R) ∧
    (∀ y ∈ Metric.eball c R,
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f y) y) ∧
    a m = iteratedDeriv m f c / (m.factorial : ℝ) := by
  have expand (k : ℕ) :
      SeriesRadius (IteratedDerivativeCoefficients a k) = SeriesRadius a ∧
      RepresentsOn (IteratedDerivativeCoefficients a k) c (iteratedDeriv k f)
        (Metric.eball c R) := by
    induction k with
    | zero =>
      have h0 : IteratedDerivativeCoefficients a 0 = a := by
        funext n
        simp [IteratedDerivativeCoefficients, p632_l12]
      rw [h0, iteratedDeriv_zero]
      exact ⟨rfl, hf⟩
    | succ k ih =>
      rw [nextCoefficients, iteratedDeriv_succ]
      exact ⟨(lemma_10_15 _).trans ih.1, (differentiateInside (hr.trans_eq ih.1.symm) ih.2).2⟩
  obtain ⟨he, hs⟩ := expand m
  refine ⟨he, hs, ?_, ?_⟩
  · intro y hy
    rw [iteratedDeriv_succ]
    exact ((differentiateInside (hr.trans_eq he.symm) hs).1 y hy).hasDerivAt
  · have hv : iteratedDeriv m f c = IteratedDerivativeCoefficients a m 0 :=
      Chapter03.theorem_3_7 (hs c (Metric.mem_eball_self hR))
        (p616_l28 (IteratedDerivativeCoefficients a m) c).1
    apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero m :
      (m.factorial : ℝ) ≠ 0)).mpr
    rw [hv]
    simp only [IteratedDerivativeCoefficients, p632_l12, zero_add, Nat.descFactorial_self,
      mul_comm]

abbrev InductionForRepeatedPowerSeriesDifferentiation := @exercise_10_4_1

theorem theorem_10_17 (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a c f (Metric.eball c (SeriesRadius a))) (m : ℕ) :
    RepresentsOn (IteratedDerivativeCoefficients a m) c (iteratedDeriv m f)
      (Metric.eball c (SeriesRadius a)) ∧
    (∀ y ∈ Metric.eball c (SeriesRadius a),
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f y) y) ∧
    a m = iteratedDeriv m f c / (m.factorial : ℝ) :=
  (exercise_10_4_1 hR le_rfl hf m).2

abbrev AllPowerSeriesDerivativesAndCenterFormula := @theorem_10_17

/-- Ordered convergence on a positive-radius ball already suffices to
recover the coefficients, without a separate bound on the series radius. -/
theorem coefficientFromBall (hρ : 0 < ρ)
    (hf : RepresentsOn a c f (Metric.ball c ρ)) (m : ℕ) :
    a m = iteratedDeriv m f c / (m.factorial : ℝ) := by
  rw [← Metric.eball_ofReal] at hf
  have hr : ENNReal.ofReal ρ ≤ SeriesRadius a := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hx : c + (r : ℝ) ∈ Metric.eball c (ENNReal.ofReal ρ) := by
      simpa only [Metric.mem_eball, edist_dist, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hr
    have h := Chapter03.PowerConverges.le_radius (a := a) (x := c + (r : ℝ) - c)
      ⟨_, hf _ hx⟩
    simpa only [add_sub_cancel_left, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      using h
  exact (exercise_10_4_1 (ENNReal.ofReal_pos.mpr hρ) hr hf m).2.2.2

abbrev CoefficientFromBall := @coefficientFromBall

/-- Agreement and both ordered expansions are required only on the given
positive-radius ball. No extension of either function beyond it is assumed. -/
theorem corollary_10_18 (hρ : 0 < ρ) (hf : RepresentsOn a c f (Metric.ball c ρ))
    (hg : RepresentsOn b c g (Metric.ball c ρ)) (he : EqOn f g (Metric.ball c ρ)) :
    ∀ k, a k = b k := by
  have h : f =ᶠ[𝓝 c] g := by
    filter_upwards [Metric.ball_mem_nhds c hρ] with y hy using he hy
  intro k
  rw [coefficientFromBall hρ hf k, coefficientFromBall hρ hg k, h.iteratedDeriv_eq k]

abbrev EqualPowerSeriesGermsHaveEqualCoefficients := @corollary_10_18

theorem p632_l27 (hρ : 0 < ρ) (hf : RepresentsOn a c f (Metric.ball c ρ))
    (hg : RepresentsOn b c f (Metric.ball c ρ)) : a = b :=
  funext (corollary_10_18 hρ hf hg (fun _ _ => rfl))

abbrev UniquePowerSeriesAboutAFixedCenter := @p632_l27

theorem p632_l28 :
    ∃ a b : ℕ → ℝ, RepresentsOn a 0 id univ ∧ RepresentsOn b 1 id univ ∧ a 0 ≠ b 0 := by
  let u (c : ℝ) (k : ℕ) : ℝ := if k = 0 then c else if k = 1 then 1 else 0
  have hu (c : ℝ) : RepresentsOn (u c) c id univ := by
    intro y _
    have hs : HasSum (fun k => CenteredTerms (u c) c k y)
        (∑ k ∈ Finset.range 2, CenteredTerms (u c) c k y) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      rw [Finset.mem_range] at hk
      simp [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22, u,
        show k ≠ 0 by omega, show k ≠ 1 by omega]
    have hv : (∑ k ∈ Finset.range 2, CenteredTerms (u c) c k y) = id y := by
      simp [Finset.sum_range_succ, CenteredTerms, definition_10_1, PowerSeriesTerms,
        Chapter03.p193_l22, u] <;> ring
    rw [hv] at hs
    exact hs.tendsto_sum_nat
  exact ⟨u 0, u 1, hu 0, hu 1, by simp [u]⟩

abbrev DifferentCentersCanGiveDifferentCoefficients := p632_l28

private theorem reflectedExpansion (hf : RepresentsOn a 0 f (Metric.ball 0 ρ)) :
    RepresentsOn (fun k => a k * (-1 : ℝ)^k) 0 (fun y => f (-y)) (Metric.ball 0 ρ) := by
  intro y hy
  have h : -y ∈ Metric.ball (0 : ℝ) ρ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg] using hy
  change OrderedSum (fun k => a k * (-1 : ℝ)^k * (y - 0)^k) (f (-y))
  have hs : OrderedSum (fun k => a k * (-y - 0)^k) (f (-y)) := hf (-y) h
  simpa only [sub_zero, mul_assoc, ← mul_pow, neg_one_mul] using hs

theorem exercise_10_4_6 (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a 0 f (Metric.eball 0 (SeriesRadius a))) :
    (Function.Even f → ∀ k, Odd k → a k = 0) ∧
    (Function.Odd f → ∀ k, Even k → a k = 0) := by
  obtain ⟨r, hr, hrr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr)
  have hs : RepresentsOn a 0 f (Metric.ball 0 (r : ℝ)) := by
    rw [← Metric.eball_coe]
    exact fun y hy => hf y (Metric.eball_subset_eball hrr.le hy)
  have href := reflectedExpansion hs
  constructor
  · intro he k hk
    have h := corollary_10_18 hr' href hs (fun y _ => he y) k
    rw [hk.neg_one_pow, mul_neg_one] at h
    linarith
  · intro ho k hk
    have hneg : RepresentsOn (fun i => -a i) 0 (fun y => -f y) (Metric.ball 0 (r : ℝ)) := by
      intro y hy
      have ht : OrderedSum (fun i => a i * (y - 0)^i) (f y) := hs y hy
      change OrderedSum (fun i => -a i * (y - 0)^i) (-f y)
      simpa only [neg_one_mul, neg_mul, one_mul] using Chapter03.theorem_3_9 ht (-1)
    have h := corollary_10_18 hr' href hneg (fun y _ => ho y) k
    rw [hk.neg_one_pow, mul_one] at h
    linarith

abbrev EvenAndOddPowerSeriesCoefficients := @exercise_10_4_6

private theorem firstNonconstantFactor (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a 0 f (Metric.eball 0 (SeriesRadius a)))
    {N : ℕ} (hN : 0 < N) (hz : ∀ k, 0 < k → k < N → a k = 0) :
    ∃ u : ℝ → ℝ, ContinuousAt u 0 ∧ u 0 = a N ∧
      ∀ᶠ y in 𝓝 (0 : ℝ), f y - f 0 = y ^ N * u y := by
  let b := fun k => a (k + N)
  let u := fun y => ∑' k, CenteredTerms b 0 k y
  have hb : SeriesRadius b = SeriesRadius a := tailRadius a N
  have hB : 0 < SeriesRadius b := hR.trans_eq hb.symm
  have hu : RepresentsOn b 0 u (Metric.eball 0 (SeriesRadius b)) := by
    intro y hy
    have h : ENNReal.ofReal |y - 0| < SeriesRadius b := by
      simpa only [Metric.mem_eball, edist_dist, Real.dist_eq] using hy
    exact (Summable.of_abs (Chapter03.powerAbsoluteInside (a := b) (x := y - 0) h)).hasSum.tendsto_sum_nat
  refine ⟨u, ((theorem_10_16 hB hu).1 0 (Metric.mem_eball_self hB)).continuousAt, ?_, ?_⟩
  · simpa only [b, zero_add] using (p632_l08 hB hu).1
  · filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hR] with y hy
    have hp : (∑ k ∈ Finset.range N, CenteredTerms a 0 k y) = f 0 := by
      rw [(p632_l08 hR hf).1, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
      · simp [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22]
      · intro k hk hk0
        simp only [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
          hz k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk), zero_mul]
    have ht := (Chapter03.p145_l26 (fun k => CenteredTerms a 0 k y) N (f y)).mp (hf y hy)
    rw [hp] at ht
    have he : (fun k => CenteredTerms a 0 (N + k) y) =
        fun k => y ^ N * CenteredTerms b 0 k y := by
      funext k
      simp only [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
        b, sub_zero, pow_add]
      rw [Nat.add_comm N k]
      ring
    rw [he] at ht
    have hs : OrderedSum (fun k => CenteredTerms b 0 k y) (u y) := hu y (by rwa [hb])
    exact Chapter03.theorem_3_7 ht (Chapter03.theorem_3_9 hs (y ^ N))

/-- The first nonconstant power controls the sign of the increment. An even
degree yields a strict extremum; an odd degree forces a crossing. -/
theorem exercise_10_4_7_general (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a 0 f (Metric.eball 0 (SeriesRadius a)))
    {N : ℕ} (hN : 0 < N) (hz : ∀ k, 0 < k → k < N → a k = 0) (ha : a N ≠ 0) :
    (Even N → 0 < a N → ∀ᶠ y in 𝓝[≠] (0 : ℝ), f 0 < f y) ∧
    (Even N → a N < 0 → ∀ᶠ y in 𝓝[≠] (0 : ℝ), f y < f 0) ∧
    (Odd N → ¬ IsLocalExtr f 0) := by
  obtain ⟨u, hu, hu0, he⟩ := firstNonconstantFactor hR hf hN hz
  have hs : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < u y * a N :=
    (hu.tendsto.mul_const (a N)).eventually_const_lt (by rw [hu0]; exact mul_self_pos.mpr ha)
  have heven (hn : Even N) : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < (f y - f 0) * a N := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hpos hne
    rw [hy, mul_assoc]
    exact mul_pos (hn.pow_pos (show y ≠ 0 from hne)) hpos
  refine ⟨?_, ?_, ?_⟩
  · intro hn hp
    filter_upwards [heven hn] with y hy
    exact sub_pos.mp (pos_of_mul_pos_left hy hp.le)
  · intro hn hn'
    filter_upwards [heven hn] with y hy
    rcases mul_pos_iff.mp hy with h | h
    · exact (hn'.not_ge h.2.le).elim
    · exact sub_neg.mp h.1
  · intro hn hlocal
    have hright : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < (f y - f 0) * a N := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hpos hy0
      rw [hy, mul_assoc]
      exact mul_pos (pow_pos (show 0 < y from hy0) N) hpos
    have hleft : ∀ᶠ y in 𝓝[<] (0 : ℝ), (f y - f 0) * a N < 0 := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hpos hy0
      rw [hy, mul_assoc]
      exact mul_neg_of_neg_of_pos (hn.pow_neg_iff.mpr hy0) hpos
    have hm : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : ℝ), 0 ≤ (f y - f 0) * (f z - f 0) := by
      rcases hlocal with hm | hm
      · change ∀ᶠ y in 𝓝 (0 : ℝ), f 0 ≤ f y at hm
        exact hm.mono fun _ hy => hm.mono fun _ hz =>
          mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)
      · change ∀ᶠ y in 𝓝 (0 : ℝ), f y ≤ f 0 at hm
        exact hm.mono fun _ hy => hm.mono fun _ hz =>
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr hz)
    obtain ⟨y, hy, hmy⟩ := (hright.and (hm.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨z, hz, hyz⟩ := (hleft.and (hmy.filter_mono nhdsWithin_le_nhds)).exists
    have hneg := mul_neg_of_pos_of_neg hy hz
    rw [mul_mul_mul_comm] at hneg
    exact hneg.not_ge (mul_nonneg hyz (mul_self_nonneg _))

abbrev FirstNonconstantPowerClassifiesTheExtremum := @exercise_10_4_7_general

theorem exercise_10_4_7 (hR : 0 < SeriesRadius a)
    (hf : RepresentsOn a 0 f (Metric.eball 0 (SeriesRadius a))) (h₁ : a 1 = 0) (h₂ : 0 < a 2) :
    deriv f 0 = 0 ∧ ∀ᶠ y in 𝓝[≠] (0 : ℝ), f 0 < f y := by
  refine ⟨(p632_l08 hR hf).2.1.trans h₁, ?_⟩
  have hz (k : ℕ) (hk : 0 < k) (hk' : k < 2) : a k = 0 := by
    rw [show k = 1 by omega, h₁]
  exact (exercise_10_4_7_general hR hf (by decide : 0 < 2) hz h₂.ne').1 even_two h₂

abbrev PositiveQuadraticTermGivesStrictLocalMinimum := @exercise_10_4_7

end Bruckner.ElementaryRealAnalysis.Chapter10
