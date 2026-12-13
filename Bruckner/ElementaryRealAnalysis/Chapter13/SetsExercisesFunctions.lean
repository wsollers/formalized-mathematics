import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetricsIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceUniform
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformDerivativesLimit
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! §13.5, Exercises 12–13. Use the normed realization of the bounded maps,
not an almost-everywhere quotient. Extensions by the endpoint values only
serve to apply closed-interval statements of Chapters 8 and 9. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter08 Chapter09 Filter Set Topology
open scoped ENNReal

variable {a b : ℝ}

abbrev IntervalSupMaps := IntervalBounded13

def intervalBoundedEquiv (a b : ℝ) : IntervalSupMaps a b ≃ ↥(BoundedRealMaps (Icc a b)) where
  toFun f := ⟨f, ‖f‖, fun t => by
    rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm (by simp) f t⟩
  invFun f := ⟨f.val, memℓp_infty (by
    obtain ⟨M, hM⟩ := f.property
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (Real.norm_eq_abs _).trans_le (hM t))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem p845_l15 (hab : a ≤ b) (f g : IntervalSupMaps a b) :
    dist f g = BoundedSupDistance (intervalBoundedEquiv a b f) (intervalBoundedEquiv a b g) := by
  letI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  rw [dist_eq_norm]
  refine IsLUB.unique ?_ (p828_l29_lub (intervalBoundedEquiv a b f) (intervalBoundedEquiv a b g))
  change IsLUB (range fun t => |f t - g t|) ‖f - g‖
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using lp.isLUB_norm (f - g)

abbrev BoundedIntervalMapsAsSupNormVectors := @p845_l15

theorem note_308 (hab : a ≤ b) (u : ℕ → IntervalSupMaps a b) (f : IntervalSupMaps a b) :
    Tendsto u atTop (𝓝 f) ↔
      UniformLimitOn (fun n => IccExtend hab (u n)) (IccExtend hab f) (Icc a b) := by
  rw [UniformLimitOn, definition_9_9, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Function.comp_def, IccExtend_val] using example_13_17 u f

abbrev BoundedMapConvergenceIsUniformOnTheInterval := @note_308

theorem exercise_13_5_12_a (hab : a ≤ b) :
    IsClosed {f : IntervalSupMaps a b | Continuous (fun t => f t)} := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u f hu ht
  have hc := theorem_9_22_on ((note_308 hab u f).mp ht)
    (fun n => (continuous_IccExtend_iff.mpr (hu n)).continuousOn)
  have h := continuousOn_iff_continuous_restrict.mp hc
  change Continuous (fun t => f t)
  simpa only [Set.restrict_def, IccExtend_val] using h

abbrev ContinuousFunctionsClosedInBoundedFunctions := @exercise_13_5_12_a

def intervalPolynomial (a b : ℝ) : Polynomial ℝ →ₗ[ℝ] IntervalSupMaps a b where
  toFun p := asBounded13 ⟨fun t => p.eval t.val, p.continuous.comp continuous_subtype_val⟩
  map_add' p q := lp.ext (funext fun t => Polynomial.eval_add (p := p) (q := q) (x := t.val))
  map_smul' c p := lp.ext (funext fun t => Polynomial.eval_smul c p t.val)

private theorem polynomial_smooth (hab : a ≤ b) (p : Polynomial ℝ) :
    DifferentiableOn ℝ (IccExtend hab (intervalPolynomial a b p)) (Icc a b) := by
  apply p.differentiableOn.congr
  intro t ht
  rw [IccExtend_of_mem hab _ ht] <;> rfl

private theorem corner_limit (hab : a < b) :
    ∃ f ∈ closure (range (intervalPolynomial a b)),
      ¬ DifferentiableOn ℝ (IccExtend hab.le f) (Icc a b) := by
  obtain ⟨c, ha, hb⟩ := exists_between hab
  let g : ContinuousIntervalMaps a b :=
    ⟨fun t => |t.val - c|, (continuous_subtype_val.sub continuous_const).abs⟩
  let f := asBounded13 g
  refine ⟨f, Metric.mem_closure_iff.mpr ?_, ?_⟩
  · intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b (fun t => |t - c|)
      (continuous_id.sub continuous_const).abs.continuousOn _ (half_pos hε)
    refine ⟨intervalPolynomial a b p, mem_range_self p, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
    intro t
    change ‖p.eval t.val - |t.val - c|‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (hp _ t.property).le
  · intro hd
    have hc : DifferentiableAt ℝ (fun t => |t - c|) c := by
      apply (hd.congr (f₁ := fun t => |t - c|) (fun t ht => by
        rw [IccExtend_of_mem hab.le _ ht] <;> rfl) c ⟨ha.le, hb.le⟩).differentiableAt
      exact Icc_mem_nhds ha hb
    have h0 : DifferentiableAt ℝ (fun t : ℝ => |t - c|) ((0 : ℝ) + c) := by
      rwa [zero_add]
    apply not_differentiableAt_abs_zero
    have hi : DifferentiableAt ℝ (fun t : ℝ => t + c) 0 := differentiableAt_id.add_const c
    simpa only [Function.comp_def, add_sub_cancel_right] using h0.comp (0 : ℝ) hi

theorem exercise_13_5_12_b (hab : a < b) : ¬ IsClosed (polynomialSpace13 a b) := by
  have he : polynomialSpace13 a b = range (intervalPolynomial a b) := by
    ext f
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, lp.ext (funext fun t => (hp t).symm)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, fun _ => rfl⟩
  rw [he]
  obtain ⟨f, hf, hn⟩ := corner_limit hab
  intro hc
  rw [hc.closure_eq] at hf
  obtain ⟨p, rfl⟩ := hf
  exact hn (polynomial_smooth hab.le p)

abbrev PolynomialFunctionsNotSupClosed := @exercise_13_5_12_b

theorem exercise_13_5_12_c (hab : a < b) :
    IsClosed {f : IntervalSupMaps a b | RiemannIntegrable (IccExtend hab.le f) a b} := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u f hu ht
  exact (theorem_9_29 (F := fun n => IccExtend hab.le (u n)) hab hu
    ((note_308 hab.le u f).mp ht)).1

abbrev RiemannIntegrableFunctionsSupClosed := @exercise_13_5_12_c

theorem exercise_13_5_12_d (a b : ℝ) (n : ℕ) :
    IsClosed {f : IntervalSupMaps a b | ∃ p : Polynomial ℝ, p.degree ≤ n ∧
      intervalPolynomial a b p = f} := by
  classical
  letI : FiniteDimensional ℝ (Polynomial.degreeLE ℝ (n : WithBot ℕ)) := by
    rw [Polynomial.degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  have he : {f : IntervalSupMaps a b | ∃ p : Polynomial ℝ, p.degree ≤ n ∧
      intervalPolynomial a b p = f} =
      ↑((Polynomial.degreeLE ℝ (n : WithBot ℕ)).map (intervalPolynomial a b)) := by
    ext f
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_map, Polynomial.mem_degreeLE]
  rw [he]
  exact Submodule.closed_of_finiteDimensional _

abbrev FixedDegreePolynomialFunctionsSupClosed := exercise_13_5_12_d

theorem exercise_13_5_12_e (hab : a < b) :
    ¬ IsClosed {f : IntervalSupMaps a b | DifferentiableOn ℝ (IccExtend hab.le f) (Icc a b)} := by
  obtain ⟨f, hf, hn⟩ := corner_limit hab
  intro hc
  apply hn
  refine closure_minimal ?_ hc hf
  rintro _ ⟨p, rfl⟩
  exact polynomial_smooth hab.le p

abbrev DifferentiableFunctionsNotSupClosed := @exercise_13_5_12_e

theorem exercise_13_5_12_f (hab : a ≤ b) :
    IsClosed {g : IntervalSupMaps a b | ∃ f : ℝ → ℝ, ∀ t ∈ Icc a b,
      HasDerivWithinAt f (IccExtend hab g t) (Icc a b) t} := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u g hu ht
  change ∀ n, ∃ f : ℝ → ℝ, ∀ t ∈ Icc a b,
    HasDerivWithinAt f (IccExtend hab (u n) t) (Icc a b) t at hu
  choose F hF using hu
  exact Chapter09.p605_l06 (F := F) (D := fun n => IccExtend hab (u n))
    hF ((note_308 hab u g).mp ht)

abbrev BoundedDerivativesSupClosed := @exercise_13_5_12_f

/- PDF 845:29 has `y(y)` with a function in the argument position. Both
questions below use the well-typed `y(t)` from Example 13.14. -/
abbrev UnitGraph := ContinuousIntervalMaps 0 1

private def areaMetric : MetricSpace UnitGraph :=
  metricOfLaws (example_13_14 zero_lt_one)

def AreaOpen (S : Set UnitGraph) : Prop :=
  @IsOpen UnitGraph areaMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S

private theorem areaOpen_iff (S : Set UnitGraph) :
    AreaOpen S ↔ ∀ f ∈ S, ∃ δ : ℝ, 0 < δ ∧
      ∀ g, ContinuousAreaDistance zero_lt_one g f < δ → g ∈ S := by
  refine (@Metric.isOpen_iff UnitGraph areaMetric.toPseudoMetricSpace S).trans ?_
  constructor
  · intro h f hf
    obtain ⟨δ, hd, hsub⟩ := h f hf
    exact ⟨δ, hd, fun g hg => @hsub g hg⟩
  · intro h f hf
    obtain ⟨δ, hd, hsub⟩ := h f hf
    exact ⟨δ, hd, fun g hg => hsub g hg⟩

private theorem area_le_sup (f g : UnitGraph) :
    ContinuousAreaDistance zero_lt_one f g ≤ dist f g := by
  have hi (u : UnitGraph) : RiemannIntegrable (IccExtend zero_le_one u) 0 1 :=
    p533_l42 zero_lt_one (continuous_IccExtend_iff.mpr u.continuous).continuousOn
  have h := (Chapter09.p592_l38 (hi f) (hi g) (M := dist f g) (fun t ht => by
    rw [IccExtend_of_mem zero_le_one _ ht, IccExtend_of_mem zero_le_one _ ht, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _)).2
  rw [sub_zero, one_mul] at h
  exact h

theorem exercise_13_5_13_a_corrected (f : UnitGraph) {r : ℝ} (hr : 0 < r) :
    ¬ AreaOpen (Metric.ball f r) := by
  intro ho
  obtain ⟨δ, hδ, hsub⟩ := (areaOpen_iff _).mp ho f (Metric.mem_ball_self hr)
  have ht : Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  let g : UnitGraph := ⟨fun t => f t + r * t.val ^ n,
    f.continuous.add (continuous_const.mul (continuous_subtype_val.pow n))⟩
  have hv (t : Icc (0 : ℝ) 1) : |g t - f t| = r * t.val ^ n := by
    change |f t + r * t.val ^ n - f t| = _
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hr.le (pow_nonneg t.property.1 n))]
  have he : ContinuousAreaDistance zero_lt_one g f = ∫ t in (0 : ℝ)..1, r * t ^ n := by
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [uIcc_of_le zero_le_one] at ht'
    dsimp only
    rw [IccExtend_of_mem zero_le_one _ ht', IccExtend_of_mem zero_le_one _ ht']
    exact hv ⟨t, ht'⟩
  have hsmall : ContinuousAreaDistance zero_lt_one g f < δ := by
    rw [he, intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero]
    exact hn
  have hlt := (ContinuousMap.dist_apply_le_dist (f := g) (g := f)
    ⟨1, zero_le_one, le_rfl⟩).trans_lt (Metric.mem_ball.mp (hsub g hsmall))
  rw [Real.dist_eq, hv] at hlt
  simpa using hlt

abbrev SupremumBallsAreNotAreaOpen := @exercise_13_5_13_a_corrected

theorem exercise_13_5_13_b_corrected (f : UnitGraph) (r : ℝ) :
    IsOpen {g : UnitGraph | ContinuousAreaDistance zero_lt_one g f < r} := by
  refine Metric.isOpen_iff.mpr fun g hg => ?_
  change ContinuousAreaDistance zero_lt_one g f < r at hg
  refine ⟨r - ContinuousAreaDistance zero_lt_one g f, sub_pos.mpr hg, fun u hu => ?_⟩
  have h := (area_le_sup u g).trans_lt (Metric.mem_ball.mp hu)
  exact ((example_13_14 zero_lt_one).2.2.2 u f g).trans_lt (by linarith)

abbrev AreaBallsAreSupremumOpen := exercise_13_5_13_b_corrected

end Bruckner.ElementaryRealAnalysis.Chapter13
