import Zorich.MathematicalAnalysis2.Chapter09.Metrics
import Zorich.MathematicalAnalysis1.Chapter06.Bonnet
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology MeasureTheory
open Zorich.MathematicalAnalysis1.Chapter06

variable {a b p : ℝ}

abbrev SegmentFunction (a b : ℝ) := C(↥(Icc a b), ℝ)

-- PDF 20:21–32, printed p. 3. Compactness turns the uniform bound
-- into the actual maximum in (9.6).
theorem p020_l24 (ab : a ≤ b) (f g : SegmentFunction a b) :
    IsGreatest (range fun x => |f x - g x|) (dist f g) := by
  have bound (x) : |f x - g x| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist x
  have inhabited : (univ : Set (↥(Icc a b))).Nonempty := ⟨⟨a, left_mem_Icc.mpr ab⟩, mem_univ _⟩
  obtain ⟨x, _, maximum⟩ := isCompact_univ.exists_isMaxOn inhabited
    (f.continuous.sub g.continuous).abs.continuousOn
  have greatest : dist f g ≤ |f x - g x| := by
    apply (ContinuousMap.dist_le (abs_nonneg _)).mpr
    intro y
    rw [Real.dist_eq]
    exact maximum (mem_univ y)
  exact ⟨⟨x, le_antisymm (bound x) greatest⟩, by rintro _ ⟨y, rfl⟩; exact bound y⟩

theorem example_9_1_7 (ab : a ≤ b) :
    definition_9_1_1 (dist : SegmentFunction a b → SegmentFunction a b → ℝ) := by
  refine ⟨fun _ _ => dist_eq_zero, dist_comm, ?_⟩
  intro f g h
  obtain ⟨x, attained⟩ := (p020_l24 ab f h).1
  rw [← attained]
  exact (abs_sub_le (f x) (g x) (h x)).trans
    (add_le_add ((p020_l24 ab f g).2 ⟨x, rfl⟩) ((p020_l24 ab g h).2 ⟨x, rfl⟩))

-- PDF 20:33–39. A single bound controls the error at every argument.
theorem p020_l33 (ab : a ≤ b) (f g : SegmentFunction a b) (ε : ℝ) :
    dist f g ≤ ε ↔ ∀ x, |f x - g x| ≤ ε := by
  obtain ⟨⟨x, attained⟩, bound⟩ := p020_l24 ab f g
  exact ⟨fun h y => (bound ⟨y, rfl⟩).trans h, fun h => attained ▸ h x⟩

-- Only values on the closed interval enter the integral or derivatives.
def onSegment (f : SegmentFunction a b) : ℝ → ℝ := Function.extend Subtype.val f 0

theorem onSegment_value (f : SegmentFunction a b) (t : Icc a b) : onSegment f t = f t :=
  Subtype.val_injective.extend_apply f 0 t

theorem onSegment_continuous (f : SegmentFunction a b) :
    ContinuousOn (onSegment f) (Icc a b) := by
  rw [continuousOn_iff_continuous_restrict]
  have restriction : (Icc a b).restrict (onSegment f) = f := funext (onSegment_value f)
  rw [restriction]
  exact f.continuous

-- PDF 20:40–21:5. Work with representatives first so (9.7) also
-- applies to the Riemann-integrable functions of the next example.
def p020_l40 (a b p : ℝ) (f g : ℝ → ℝ) := powerMean (f - g) p a b

private theorem properDifference {f g : ℝ → ℝ} (hf : Proper f a b) (hg : Proper g a b) :
    Proper (f - g) a b := by
  simpa [sub_eq_add_neg] using proposition_6_1_4_a hf (proposition_6_1_4_b hg (-1))

theorem p021_l03 {f g h : ℝ → ℝ} (hf : Proper f a b) (hg : Proper g a b)
    (hh : Proper h a b) (hp : 1 ≤ p) :
    p020_l40 a b p f h ≤ p020_l40 a b p f g + p020_l40 a b p g h := by
  simpa only [p020_l40, sub_add_sub_cancel] using
    exercise_6_2_4_c (properDifference hf hg) (properDifference hg hh) hp

private theorem integralSymmetry (a b p : ℝ) (f g : ℝ → ℝ) :
    p020_l40 a b p f g = p020_l40 a b p g f := by
  unfold p020_l40 powerMean
  simp only [Pi.sub_apply]
  simp_rw [abs_sub_comm (f _) (g _)]

-- A zero integral detects equality almost everywhere.
theorem p021_l16 {f g : ℝ → ℝ} (hf : Proper f a b) (hg : Proper g a b) (hp : 1 ≤ p) :
    p020_l40 a b p f g = 0 ↔ f =ᵐ[volume.restrict (Icc a b)] g := by
  have positive := lt_of_lt_of_le zero_lt_one hp
  have proper := exercise_6_2_4_a (properDifference hf hg) positive.le
  have nonneg (x : ℝ) (_ : x ∈ Icc a b) : 0 ≤ |(f - g) x| ^ p :=
    Real.rpow_nonneg (abs_nonneg _) _
  unfold p020_l40 powerMean
  rw [Real.rpow_eq_zero (intervalIntegral.integral_nonneg hf.1.le nonneg) (by positivity)]
  constructor
  · intro zero
    filter_upwards [exercise_6_2_1_b proper nonneg zero] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) positive.ne').mp hx))
  · intro equal
    have result : (∫ x in a..b, |(f - g) x| ^ p) = ∫ _ in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hf.1.le]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self equal] with x hx
      simp [hx, Real.zero_rpow positive.ne']
    simpa using result

theorem example_9_1_8 (ab : a < b) (hp : 1 ≤ p) :
    definition_9_1_1 (fun f g : SegmentFunction a b =>
      p020_l40 a b p (onSegment f) (onSegment g)) := by
  have proper (f : SegmentFunction a b) := corollary_6_1_1 ab (onSegment_continuous f)
  refine ⟨?_, fun _ _ => integralSymmetry _ _ _ _ _,
    fun f g h => p021_l03 (proper f) (proper g) (proper h) hp⟩
  intro f g
  rw [p021_l16 (proper f) (proper g) hp]
  constructor
  · intro equal
    have everywhere := Measure.eqOn_Icc_of_ae_eq volume ab.ne equal
      (onSegment_continuous f) (onSegment_continuous g)
    ext t
    rw [← onSegment_value f t, ← onSegment_value g t]
    exact everywhere t.property
  · rintro rfl
    exact EventuallyEq.rfl

-- PDF 21:6–11. For p=1,2 the integral distance specializes to the
-- absolute integral and the square root of the squared error integral.
theorem p021_l06 (a b : ℝ) (f g : ℝ → ℝ) :
    p020_l40 a b 1 f g = (∫ t in a..b, |f t - g t|) ∧
    p020_l40 a b 2 f g = √(∫ t in a..b, (f t - g t)^2) := by
  simp [p020_l40, powerMean, Real.sqrt_eq_rpow, sq_abs]

private theorem rootLimit (c d : ℝ) (positive : 0 < d) :
    Tendsto (fun p : ℝ => c * d ^ (1 / p)) atTop (𝓝 c) := by
  simpa [one_div] using ((tendsto_const_nhds (x := d)).rpow
    (tendsto_inv_atTop_zero (𝕜 := ℝ)) (Or.inl positive.ne')).const_mul c

-- A continuous weight captures a fixed positive amount of the interval
-- where the error exceeds c, for each c strictly below its maximum.
theorem p021_l10 (ab : a < b) (f g : SegmentFunction a b) :
    Tendsto (fun p => p020_l40 a b p (onSegment f) (onSegment g)) atTop (𝓝 (dist f g)) := by
  let M := dist f g
  let error := fun t => |(onSegment f - onSegment g) t|
  have continuous : ContinuousOn error (Icc a b) :=
    ((onSegment_continuous f).sub (onSegment_continuous g)).abs
  have nonneg (t) : 0 ≤ error t := abs_nonneg _
  obtain ⟨⟨x, attained⟩, maximal⟩ := p020_l24 ab.le f g
  have value (t : Icc a b) : error t = |f t - g t| := by
    simp only [error, Pi.sub_apply, onSegment_value]
  have maximum : error x = M := (value x).trans attained
  have bounded (t) (ht : t ∈ Icc a b) : error t ≤ M := by
    rw [show error t = _ from value ⟨t, ht⟩]
    exact maximal ⟨_, rfl⟩
  have integrable (p : ℝ) (positive : 0 < p) :
      IntervalIntegrable (fun t => error t ^ p) volume a b :=
    (continuous.rpow_const fun _ _ => Or.inr positive.le).intervalIntegrable_of_Icc ab.le
  have integralNonneg (p : ℝ) : 0 ≤ ∫ t in a..b, error t ^ p :=
    intervalIntegral.integral_nonneg ab.le (fun t _ => Real.rpow_nonneg (nonneg t) _)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_cases negative : r < 0
    · exact Eventually.of_forall fun p => negative.trans_le
        (Real.rpow_nonneg (integralNonneg p) _)
    obtain ⟨c, lower, upper⟩ := exists_between hr
    have hc := (le_of_not_gt negative).trans lower.le
    let weight := fun t => max (error t - c) 0 / (M - c)
    have denominator : 0 < M - c := sub_pos.mpr upper
    have hw : ContinuousOn weight (Icc a b) := by
      apply ContinuousOn.div_const
      exact continuous_max.comp_continuousOn
        ((continuous.sub continuousOn_const).prodMk continuousOn_const)
    have positiveWeight (t) (_ : t ∈ Icc a b) : 0 ≤ weight t :=
      div_nonneg (le_max_right _ _) denominator.le
    have mass : 0 < ∫ t in a..b, weight t :=
      exercise_6_2_1_a (corollary_6_1_1 ab hw) positiveWeight x.property (hw _ x.property)
        (by simp [weight, maximum, max_eq_left denominator.le, denominator.ne'])
    filter_upwards [eventually_gt_atTop (0 : ℝ), (rootLimit c _ mass).eventually
      (lt_mem_nhds lower)] with p positive large
    have estimate : c ^ p * (∫ t in a..b, weight t) ≤ ∫ t in a..b, error t ^ p := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on ab.le
        ((hw.intervalIntegrable_of_Icc ab.le).const_mul _) (integrable p positive)
      intro t ht
      by_cases high : c ≤ error t
      · have atMostOne : weight t ≤ 1 := (div_le_one denominator).mpr
          (max_le (sub_le_sub (bounded t ht) (le_refl c)) denominator.le)
        exact (mul_le_of_le_one_right (Real.rpow_nonneg hc p) atMostOne).trans
          (Real.rpow_le_rpow hc high positive.le)
      · have zero : weight t = 0 := by
          simp [weight, max_eq_right (sub_nonpos.mpr (le_of_not_ge high))]
        rw [zero, mul_zero]
        exact Real.rpow_nonneg (nonneg _) _
    have root := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hc p) mass.le)
      estimate (show 0 ≤ 1 / p by positivity)
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) mass.le, one_div,
      Real.rpow_rpow_inv hc positive.ne'] at root
    exact lt_of_lt_of_le (show r < c * (∫ t in a..b, weight t) ^ (1 / p) from large)
      (show c * (∫ t in a..b, weight t) ^ (1 / p) ≤ (∫ t in a..b, error t ^ p) ^ (1 / p) by
        simpa only [one_div] using root)
  · intro r hr
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (rootLimit M _ (sub_pos.mpr ab)).eventually (gt_mem_nhds hr)] with p positive small
    have estimate : (∫ t in a..b, error t ^ p) ≤ M ^ p * (b - a) := by
      have bound := intervalIntegral.integral_mono_on ab.le (integrable p positive)
        (intervalIntegrable_const (c := M ^ p))
        (fun t ht => Real.rpow_le_rpow (nonneg t) (bounded t ht) positive.le)
      simpa [mul_comm] using bound
    have root := Real.rpow_le_rpow (integralNonneg p) estimate
      (show 0 ≤ 1 / p by positivity)
    rw [Real.mul_rpow (Real.rpow_nonneg dist_nonneg _) (sub_nonneg.mpr ab.le),
      one_div, Real.rpow_rpow_inv dist_nonneg positive.ne'] at root
    exact (show (∫ t in a..b, error t ^ p) ^ (1 / p) ≤ M * (b-a) ^ (1 / p) by
      simpa only [one_div] using root).trans_lt small

-- PDF 21:12–18, printed p. 4. Changing a value at one endpoint
-- changes the function but contributes nothing to any of the integrals.
theorem p021_l12 (ab : a < b) (hp : 1 ≤ p) :
    ∃ f g : ℝ → ℝ, Proper f a b ∧ Proper g a b ∧
      ¬ EqOn f g (Icc a b) ∧ p020_l40 a b p f g = 0 := by
  let spike := fun x : ℝ => if x = a then (1 : ℝ) else 0
  have decreasing : AntitoneOn spike (Icc a b) := by
    intro x hx y _ xy
    by_cases same : y = a
    · have equal := le_antisymm (xy.trans_eq same) hx.1
      simp [spike, equal, same]
    · rw [show spike y = 0 by simp [spike, same]]
      unfold spike
      split <;> norm_num
  have proper := corollary_6_1_3 ab (.inr decreasing)
  have constant := corollary_6_1_1 (f := fun _ => (0 : ℝ)) ab continuousOn_const
  refine ⟨spike, _, proper, constant, ?_, (p021_l16 proper constant hp).mpr ?_⟩
  · intro same
    have value := same (left_mem_Icc.mpr ab.le)
    norm_num [spike] at value
  · filter_upwards [ae_restrict_of_ae (μ := volume) (Measure.ae_ne volume a)] with x hx
    simp [spike, hx]

abbrev RiemannRepresentative (a b : ℝ) := {f : ℝ → ℝ // Proper f a b}

-- PDF 21:19–23. Identify representatives agreeing almost everywhere.
def p021_l19 (a b : ℝ) : Setoid (RiemannRepresentative a b) where
  r f g := f.val =ᵐ[volume.restrict (Icc a b)] g.val
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev RiemannClasses (a b : ℝ) := Quotient (p021_l19 a b)

def p021_l21 (a b p : ℝ) : RiemannClasses a b → RiemannClasses a b → ℝ :=
  Quotient.lift₂ (fun f g : RiemannRepresentative a b => p020_l40 a b p f.val g.val) (by
    intro f g F G left right
    change f.val =ᵐ[volume.restrict (Icc a b)] F.val at left
    change g.val =ᵐ[volume.restrict (Icc a b)] G.val at right
    unfold p020_l40 powerMean
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le f.property.1.le]
    apply ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    filter_upwards [left, right] with t h₁ h₂
    simp [h₁, h₂])

theorem example_9_1_9 (a b : ℝ) (hp : 1 ≤ p) : definition_9_1_1 (p021_l21 a b p) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun f g => ?_
    rw [Quotient.eq]
    exact p021_l16 f.property g.property hp
  · intro x y
    exact Quotient.inductionOn₂ x y fun f g => integralSymmetry a b p f.val g.val
  · intro x y z
    exact Quotient.inductionOn₃ x y z fun f g h => p021_l03 f.property g.property h.property hp

-- PDF 21:24–35. The zeroth coordinate records f itself, making the
-- list of continuous derivatives an injective representation.
abbrev SmoothSegment (a b : ℝ) (k : ℕ) :=
  {f : SegmentFunction a b // ContDiffOn ℝ k (onSegment f) (Icc a b)}

def p021_l31 (ab : a < b) (k : ℕ) (f : SmoothSegment a b k) (i : Fin (k + 1)) :
    SegmentFunction a b :=
  ⟨(Icc a b).restrict (iteratedDerivWithin i.val (onSegment f.val) (Icc a b)),
    continuousOn_iff_continuous_restrict.mp
      (f.property.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
        (uniqueDiffOn_Icc ab))⟩

theorem p021_l28 (ab : a < b) (k : ℕ) (f g : SmoothSegment a b k) :
    IsGreatest (range fun i => dist (p021_l31 ab k f i) (p021_l31 ab k g i))
      (dist (p021_l31 ab k f) (p021_l31 ab k g)) := by
  let F := p021_l31 ab k f
  let G := p021_l31 ab k g
  obtain ⟨i, _, greatest⟩ := Finset.exists_max_image Finset.univ (fun j => dist (F j) (G j))
    Finset.univ_nonempty
  have maximum : dist F G ≤ dist (F i) (G i) :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => greatest j (Finset.mem_univ _)
  exact ⟨⟨i, le_antisymm (dist_le_pi_dist F G i) maximum⟩,
    by rintro _ ⟨j, rfl⟩; exact dist_le_pi_dist F G j⟩

theorem example_9_1_10 (ab : a < b) (k : ℕ) :
    definition_9_1_1 (fun f g => dist (p021_l31 ab k f) (p021_l31 ab k g)) := by
  have initial (f : SmoothSegment a b k) : p021_l31 ab k f 0 = f.val := by
    ext x
    change iteratedDerivWithin 0 (onSegment f.val) (Icc a b) x = f.val x
    rw [iteratedDerivWithin_zero]
    exact onSegment_value f.val x
  refine ⟨?_, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  intro f g
  rw [dist_eq_zero]
  constructor
  · intro same
    exact Subtype.ext ((initial f).symm.trans ((congrFun same 0).trans (initial g)))
  · exact congrArg _

-- The k = 2 distance bounds the error in position, velocity and
-- acceleration simultaneously, at every instant of the motion.
theorem p021_l36 (ab : a < b) (f g : SmoothSegment a b 2) (ε : ℝ) :
    dist (p021_l31 ab 2 f) (p021_l31 ab 2 g) ≤ ε ↔
      ∀ i : Fin 3, ∀ t, |p021_l31 ab 2 f i t - p021_l31 ab 2 g i t| ≤ ε := by
  rw [dist_pi_le_iff']
  exact forall_congr' fun i => p020_l33 ab.le _ _ _

abbrev UniformMaximum := @p020_l24
abbrev UniformMetric := @example_9_1_7
abbrev UniformErrorBound := @p020_l33
abbrev IntegralDistance := @p020_l40
abbrev IntegralTriangle := @p021_l03
abbrev IntegralZeroIffAgreeAlmostEverywhere := @p021_l16
abbrev ContinuousIntegralMetric := @example_9_1_8
abbrev IntegralDistanceCases := @p021_l06
abbrev IntegralDistanceLimit := @p021_l10
abbrev EndpointSpike := @p021_l12
abbrev RiemannEquivalence := @p021_l19
abbrev RiemannClassDistance := @p021_l21
abbrev RiemannClassMetric := @example_9_1_9
abbrev DerivativeCoordinates := @p021_l31
abbrev MaximumDerivativeDistance := @p021_l28
abbrev DerivativeMetric := @example_9_1_10
abbrev SimultaneousMotionBounds := @p021_l36

end
end Zorich.MathematicalAnalysis2.Chapter09
