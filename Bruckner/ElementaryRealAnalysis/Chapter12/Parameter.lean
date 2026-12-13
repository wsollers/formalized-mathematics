import Bruckner.ElementaryRealAnalysis.Chapter08.FTCExercises
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! §12.3, equations (12)–(18). Integrals have ordinary tagged-sum
values. `uIcc` permits either orientation in the integration variable;
the parameter is restricted to the closed interval, even in the MVT. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter08 Filter MeasureTheory Set
open scoped Topology

variable {a b c d y z : ℝ} {f g : ℝ → ℝ → ℝ}

theorem Parameter.oriented {k : ℝ → ℝ} (hk : ContinuousOn k (uIcc a b)) :
    IntervalIntegrable k volume a b ∧ OrientedRiemannIntegral k a b (∫ x in a..b, k x) :=
  FTCExercises.orientedValue
    (fun h => p533_l42 h (by rwa [uIcc_of_le h.le] at hk))
    (fun h => p533_l42 h (by rwa [uIcc_of_ge h.le] at hk))

abbrev p724_l06 := Chapter08.IndefiniteIntegral

abbrev PrimitiveWithVariableUpperEndpoint := p724_l06

theorem p724_l12 {k : ℝ → ℝ} (hk : ContinuousOn k (Icc a b)) (hy : y ∈ Icc a b) :
    OrientedRiemannIntegral k a y (p724_l06 k a y) ∧
    HasDerivWithinAt (p724_l06 k a) (k y) (Icc a b) y := by
  have hab := hy.1.trans hy.2
  refine ⟨(Parameter.oriented (a := a) (b := y)
    (hk.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab) hy))).2, ?_⟩
  rcases hab.eq_or_lt with h | h
  · subst b
    have he := le_antisymm hy.2 hy.1
    subst y
    simp [hasDerivWithinAt_iff_tendsto_slope]
  · exact (theorem_8_26 (p533_l42 h hk)).2 y hy (hk y hy)

abbrev RelativeDerivativeOfContinuousPrimitive := @p724_l12

abbrev p724_l16 (f : ℝ → ℝ → ℝ) (a b y : ℝ) : ℝ := ∫ x in a..b, f x y

abbrev PartialIntegral := p724_l16

theorem p724_l22 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hy : y ∈ Icc c d) :
    ContinuousOn (fun x => f x y) (uIcc a b) ∧
    IntervalIntegrable (fun x => f x y) volume a b ∧
    OrientedRiemannIntegral (fun x => f x y) a b (PartialIntegral f a b y) := by
  have hc : ContinuousOn (fun x => f x y) (uIcc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_const (c := y))) (fun _ hx => ⟨hx, hy⟩)
  exact ⟨hc, Parameter.oriented hc⟩

abbrev ContinuousSlicesHaveOrdinaryPartialIntegrals := @p724_l22

theorem p725_l11 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ uIcc a b, ∀ x' ∈ uIcc a b, ∀ y ∈ Icc c d, ∀ z ∈ Icc c d,
      |x - x'| < δ → |z - y| < δ → |f x z - f x' y| < η := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_uIcc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf) η hη
  refine ⟨δ, hδ, fun x hx x' hx' y hy z hz hxx hzy => ?_⟩
  rw [← Real.dist_eq]
  apply hu (x, z) ⟨hx, hz⟩ (x', y) ⟨hx', hy⟩
  simpa only [Prod.dist_eq, Real.dist_eq] using max_lt hxx hzy

abbrev UniformControlOnTheWholeRectangle := @p725_l11

theorem p726_l33 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hy : y ∈ Icc c d) (hz : z ∈ Icc c d) :
    PartialIntegral f a b z - PartialIntegral f a b y = ∫ x in a..b, f x z - f x y :=
  (intervalIntegral.integral_sub (p724_l22 hf hz).2.1 (p724_l22 hf hy).2.1).symm

abbrev PartialIntegralIncrement := @p726_l33

theorem p725_l17 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hy : y ∈ Icc c d) (hz : z ∈ Icc c d)
    {η : ℝ} (h : ∀ x ∈ uIcc a b, |f x z - f x y| ≤ η) :
    |PartialIntegral f a b z - PartialIntegral f a b y| ≤ η * |b - a| := by
  rw [p726_l33 hf hy hz, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  exact h x (uIoc_subset_uIcc hx)

abbrev PartialIntegralIncrementBound := @p725_l17

private theorem smallTolerance (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η * |b - a| < ε := by
  have hp : 0 < |b - a| + 1 := by positivity
  refine ⟨ε / (|b - a| + 1), div_pos hε hp, ?_⟩
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left (lt_add_one |b - a|) (div_pos hε hp))
    (div_mul_cancel₀ ε hp.ne')

theorem theorem_12_8 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d)) :
    ContinuousOn (PartialIntegral f a b) (Icc c d) := by
  intro y hy
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hsmall⟩ := smallTolerance a b hε
  obtain ⟨δ, hδ, hu⟩ := p725_l11 hf hη
  refine ⟨δ, hδ, ?_⟩
  intro z hz hzy
  rw [Real.dist_eq] at hzy ⊢
  exact lt_of_le_of_lt (p725_l17 hf hy hz (fun x hx =>
    (hu x hx x hx y hy z hz (by simpa using hδ) hzy).le)) hsmall

abbrev ContinuityOfPartialIntegrals := @theorem_12_8

theorem p725_l40 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hy : y ∈ Icc c d) :
    Tendsto (fun z => PartialIntegral f a b z - PartialIntegral f a b y)
      (𝓝[Icc c d] y) (𝓝 0) := by
  simpa only [sub_self] using (theorem_12_8 hf y hy).tendsto.sub_const (PartialIntegral f a b y)

abbrev PartialIntegralIncrementsTendToZero := @p725_l40

private theorem segmentInParameter (hy : y ∈ Icc c d) (hz : z ∈ Icc c d) :
    MapsTo (fun t : ℝ => y + t * (z - y)) (Icc 0 1) (Icc c d) := by
  intro t ht
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hz.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hz.2)]

theorem p726_l39 {k k' : ℝ → ℝ} (hk : ∀ t ∈ Icc c d, HasDerivWithinAt k (k' t) (Icc c d) t)
    (hy : y ∈ Icc c d) (hz : z ∈ Icc c d) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, k z - k y = (z - y) * k' (y + ξ * (z - y)) := by
  let p := fun t : ℝ => y + t * (z - y)
  have hp : MapsTo p (Icc 0 1) (Icc c d) := segmentInParameter hy hz
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt (k ∘ p) (k' (p t) * (z - y)) (Icc 0 1) t := by
    have dp : HasDerivAt p (z - y) t := (hasDerivAt_mul_const (x := t) (z - y)).const_add y
    exact (hk _ (hp ht)).comp t dp.hasDerivWithinAt hp
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (k ∘ p) (fun t => k' (p t) * (z - y))
    zero_lt_one (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  refine ⟨ξ, hξ, ?_⟩
  rw [mul_comm]
  simpa only [Function.comp_apply, p, one_mul, zero_mul, add_zero,
    show y + (z - y) = z by ring, sub_zero, div_one] using he.symm

abbrev SliceMeanValueForEitherSignOfIncrement := @p726_l39

theorem p726_l44 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (uIcc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ uIcc a b, ∀ t ∈ Icc c d, HasDerivWithinAt (f x) (g x t) (Icc c d) t)
    (hy : y ∈ Icc c d) (hz : z ∈ Icc c d) (hne : z ≠ y) :
    ∃ ξ : ℝ → ℝ, (∀ x ∈ uIcc a b, ξ x ∈ Ioo (0 : ℝ) 1) ∧
      OrientedRiemannIntegral (fun x => g x (y + ξ x * (z - y)) - g x y) a b
        (slope (PartialIntegral f a b) y z - PartialIntegral g a b y) ∧
      slope (PartialIntegral f a b) y z - PartialIntegral g a b y =
        ∫ x in a..b, g x (y + ξ x * (z - y)) - g x y := by
  choose! ξ hξ he using fun x (hx : x ∈ uIcc a b) => p726_l39 (hd x hx) hy hz
  let q := fun x => (f x z - f x y) / (z - y)
  let r := fun x => g x (y + ξ x * (z - y)) - g x y
  have hq : ContinuousOn q (uIcc a b) :=
    ((p724_l22 hf hz).1.sub (p724_l22 hf hy).1).div_const _
  have hr : EqOn r (fun x => q x - g x y) (uIcc a b) := by
    intro x hx
    dsimp only [r, q]
    rw [he x hx, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  have hc : ContinuousOn r (uIcc a b) := (hq.sub (p724_l22 hg hy).1).congr hr
  have hval : slope (PartialIntegral f a b) y z - PartialIntegral g a b y =
      ∫ x in a..b, r x := by
    rw [intervalIntegral.integral_congr hr,
      intervalIntegral.integral_sub (Parameter.oriented hq).1 (p724_l22 hg hy).2.1,
      slope_def_field, p726_l33 hf hy hz]
    simp only [q, intervalIntegral.integral_div, PartialIntegral, p724_l16]
  refine ⟨ξ, hξ, ?_, hval⟩
  rw [hval]
  exact (Parameter.oriented hc).2

abbrev IntegratedMeanValueRemainder := @p726_l44

theorem p727_l22 (hg : ContinuousOn (Function.uncurry g) (uIcc a b ×ˢ Icc c d))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y ∈ Icc c d, ∀ z ∈ Icc c d, |z - y| < δ →
      ∀ x ∈ uIcc a b, ∀ ξ ∈ Ioo (0 : ℝ) 1, |g x (y + ξ * (z - y)) - g x y| < η := by
  obtain ⟨δ, hδ, hu⟩ := p725_l11 hg hη
  refine ⟨δ, hδ, fun y hy z hz hzy x hx ξ hξ => ?_⟩
  apply hu x hx x hx y hy _ (segmentInParameter hy hz (Ioo_subset_Icc_self hξ))
    (by simpa using hδ)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hξ.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hξ.2.le) hzy

abbrev UniformControlOfIntermediatePartials := @p727_l22

theorem p727_l39 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (uIcc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ uIcc a b, ∀ t ∈ Icc c d, HasDerivWithinAt (f x) (g x t) (Icc c d) t)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y ∈ Icc c d, ∀ z ∈ Icc c d, z ≠ y → |z - y| < δ →
      |slope (PartialIntegral f a b) y z - PartialIntegral g a b y| ≤ η * |b - a| := by
  obtain ⟨δ, hδ, hu⟩ := p727_l22 hg hη
  refine ⟨δ, hδ, fun y hy z hz hne hzy => ?_⟩
  obtain ⟨ξ, hξ, _, he⟩ := p726_l44 hf hg hd hy hz hne
  rw [he, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  exact (hu y hy z hz hzy x (uIoc_subset_uIcc hx) _ (hξ x (uIoc_subset_uIcc hx))).le

abbrev IntegratedUniformRemainderBound := @p727_l39

theorem theorem_12_9 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (uIcc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ uIcc a b, ∀ t ∈ Icc c d, HasDerivWithinAt (f x) (g x t) (Icc c d) t)
    (hy : y ∈ Icc c d) :
    HasDerivWithinAt (PartialIntegral f a b) (PartialIntegral g a b y) (Icc c d) y := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hsmall⟩ := smallTolerance a b hε
  obtain ⟨δ, hδ, hu⟩ := p727_l39 hf hg hd hη
  refine ⟨δ, hδ, ?_⟩
  intro z hz hzy
  rw [Real.dist_eq] at hzy ⊢
  exact lt_of_le_of_lt (hu y hy z hz.1 hz.2 hzy) hsmall

abbrev LeibnizRuleOnAClosedRectangle := @theorem_12_9

theorem p726_l12 (hcd : c < d)
    (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (uIcc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ uIcc a b, ∀ t ∈ Icc c d, HasDerivWithinAt (f x) (g x t) (Icc c d) t) :
    DifferentiableOn ℝ (PartialIntegral f a b) (Icc c d) ∧
    ∀ y ∈ Icc c d, OrientedRiemannIntegral (fun x => g x y) a b
      (derivWithin (PartialIntegral f a b) (Icc c d) y) := by
  refine ⟨fun y hy => (theorem_12_9 hf hg hd hy).differentiableWithinAt, ?_⟩
  intro y hy
  rw [(theorem_12_9 hf hg hd hy).derivWithin (uniqueDiffOn_Icc hcd y hy)]
  exact (p724_l22 hg hy).2.2

abbrev RelativeDerivativeIsTheOrdinaryIntegralOfThePartial := @p726_l12

theorem p726_l20 (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (uIcc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ uIcc a b, ∀ t ∈ Icc c d, HasDerivWithinAt (f x) (g x t) (Icc c d) t)
    (hy : y ∈ Icc c d) :
    Tendsto (fun z => (PartialIntegral f a b z - PartialIntegral f a b y) / (z - y) -
      PartialIntegral g a b y) (𝓝[Icc c d \ {y}] y) (𝓝 0) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (theorem_12_9 hf hg hd hy)
  simpa only [slope_fun_def_field, sub_self] using h.sub_const (PartialIntegral g a b y)

abbrev RelativeLeibnizDifferenceQuotientLimit := @p726_l20

end Bruckner.ElementaryRealAnalysis.Chapter12
