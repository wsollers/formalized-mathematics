import Bruckner.ElementaryRealAnalysis.Chapter05.ExtremalExercises
import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivedNumbers
import Bruckner.ElementaryRealAnalysis.Chapter10.Weierstrass
import Bruckner.ElementaryRealAnalysis.Chapter13.TypicalCurvesDensity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exercise 13.14.2 and §§13.14.2–13.14.3. The slopes witnessing the two
infinite derived numbers must come from the interval, including at its ends.
Monotone pieces, like the ambient interval, are nondegenerate. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set
open scoped Topology

variable {S : Set ℝ} {f : ℝ → ℝ} {a b c d x m k : ℝ} {g : C(Icc a b, ℝ)}

theorem crossing_of_eventual_slopes13 (hx : x ∈ S)
    (h : (∀ᶠ t in 𝓝[S \ {x}] x, m ≤ slope f x t) ∨
         (∀ᶠ t in 𝓝[S \ {x}] x, slope f x t ≤ m)) :
    CrossesAt13 S f x m (f x - m * x) := by
  suffices ∃ c, CrossesAt13 S f x m c by
    obtain ⟨c, hc⟩ := this
    rw [show f x - m * x = c by linarith [hc.2.1]]
    exact hc
  apply (crossing_windows13 hx).mpr
  rcases h with h | h
  · obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    refine ⟨r, hr, .inl ⟨?_, ?_⟩⟩
    · rintro t ht ⟨hl, hu⟩
      have hs := hp (show dist t x < r by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        ⟨ht, hu.ne⟩
      rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hu)] at hs
      linarith
    · rintro t ht ⟨hl, hu⟩
      have hs := hp (show dist t x < r by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        ⟨ht, hl.ne'⟩
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hl)] at hs
      linarith
  · obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    refine ⟨r, hr, .inr ⟨?_, ?_⟩⟩
    · rintro t ht ⟨hl, hu⟩
      have hs := hp (show dist t x < r by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        ⟨ht, hu.ne⟩
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hu)] at hs
      linarith
    · rintro t ht ⟨hl, hu⟩
      have hs := hp (show dist t x < r by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        ⟨ht, hl.ne'⟩
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hl)] at hs
      linarith

theorem p943_l12 (hx : x ∈ S) (hd : HasDerivWithinAt f d S x) (hm : m ≠ d) :
    CrossesAt13 S f x m (f x - m * x) := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
  apply crossing_of_eventual_slopes13 hx
  rcases hm.lt_or_gt with h | h
  · exact .inl (ht.eventually_const_le h)
  · exact .inr (ht.eventually_le_const h)

abbrev EveryNontangentThroughADifferentiabilityPointCrosses := @p943_l12

theorem p937_l26 (hd : HasDerivAt f d x) {m c : ℝ} (hm : m ≠ d) (hc : f x = m * x + c) :
    CrossesAt13 univ f x m c := by
  rw [show c = f x - m * x by linarith]
  exact p943_l12 (mem_univ _) hd.hasDerivWithinAt hm

abbrev AllLinesThroughASmoothGraphPointExceptPossiblyItsTangent := @p937_l26

theorem p941_l15 (hg : g ∈ NoLineCrossings a b) (hx : x ∈ Icc a b)
    (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∃ y ∈ Icc a b \ {x}, dist y x < δ ∧ m < slope (curveValue13 g) x y) ∧
    (∃ z ∈ Icc a b \ {x}, dist z x < δ ∧ slope (curveValue13 g) x z < m) := by
  have near : ∀ᶠ y in 𝓝[Icc a b \ {x}] x, dist y x < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)
  constructor
  · by_contra hn
    refine hg m _ ⟨x, crossing_of_eventual_slopes13 hx (.inr ?_)⟩
    filter_upwards [self_mem_nhdsWithin, near] with y hy hd
    exact le_of_not_gt (fun h => hn ⟨y, hy, hd, h⟩)
  · by_contra hn
    refine hg m _ ⟨x, crossing_of_eventual_slopes13 hx (.inl ?_)⟩
    filter_upwards [self_mem_nhdsWithin, near] with z hz hd
    exact le_of_not_gt (fun h => hn ⟨z, hz, hd, h⟩)

abbrev SecantsExceedAndUndercutEverySlopeArbitrarilyClose := @p941_l15

theorem exercise_13_14_2 (hg : g ∈ NoLineCrossings a b) (hx : x ∈ Icc a b) :
    MapClusterPt ⊤ (𝓝[Icc a b \ {x}] x) (fun y => (slope (curveValue13 g) x y : EReal)) ∧
    MapClusterPt ⊥ (𝓝[Icc a b \ {x}] x) (fun y => (slope (curveValue13 g) x y : EReal)) := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have ht (u : ℕ → ℝ) (hu : ∀ n, dist (u n) x < r n) : Tendsto u atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := r) (fun _ => dist_nonneg)
      (fun n => (hu n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · choose u hu hnear hs using fun n : ℕ => (p941_l15 hg hx n (hr n)).1
    apply (Chapter05.exercise_5_10_11_definition (Icc a b) (slope (curveValue13 g) x) x ⊤).mpr
    exact ⟨u, hu, ht u hnear, EReal.tendsto_coe_atTop.comp
      (tendsto_atTop_mono (fun n => (hs n).le) hn)⟩
  · choose v hv hnear hs using fun n : ℕ => (p941_l15 hg hx (-(n : ℝ)) (hr n)).2
    apply (Chapter05.exercise_5_10_11_definition (Icc a b) (slope (curveValue13 g) x) x ⊥).mpr
    have hm : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hn
    exact ⟨v, hv, ht v hnear, EReal.tendsto_coe_atBot.comp
      (tendsto_atBot_mono (fun n => (hs n).le) hm)⟩

abbrev BothInfiniteDerivedNumbersWithinTheClosedInterval := @exercise_13_14_2

theorem p943_l18 (hg : g ∈ NoLineCrossings a b) (hx : x ∈ Icc a b) :
    Chapter07.IsDerivedNumber (curveValue13 g) x ⊤ ∧
    Chapter07.IsDerivedNumber (curveValue13 g) x ⊥ := by
  have lift (d : EReal)
      (h : MapClusterPt d (𝓝[Icc a b \ {x}] x) (fun y => (slope (curveValue13 g) x y : EReal))) :
      Chapter07.IsDerivedNumber (curveValue13 g) x d := by
    obtain ⟨u, hu, ht, hd⟩ := (Chapter05.exercise_5_10_11_definition
      (Icc a b) (slope (curveValue13 g) x) x d).mp h
    exact ⟨u, fun n => (hu n).2, ht, hd⟩
  exact ⟨lift _ (exercise_13_14_2 hg hx).1, lift _ (exercise_13_14_2 hg hx).2⟩

abbrev BothInfiniteDerivedNumbersInChapterSevenNotation := @p943_l18

def definition_13_117 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a b → ¬ Chapter05.MonotonicOn f (Icc c d)

abbrev NowhereMonotonicOnInterval := definition_13_117

theorem p942_l10 (hI : Icc c d ⊆ Icc a b) (hx : x ∈ Ioo c d)
    (hm : Chapter05.MonotonicOn f (Icc c d)) : CrossesAt13 (Icc a b) f x 0 (f x) := by
  let r := min (x - c) (d - x)
  have hr : 0 < r := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hx' := Ioo_subset_Icc_self hx
  have hl {t : ℝ} (ht : t ∈ Icc (x - r) x) : t ∈ Icc c d :=
    ⟨by linarith [ht.1, show r ≤ x - c from min_le_left _ _], ht.2.trans hx.2.le⟩
  have hu {t : ℝ} (ht : t ∈ Icc x (x + r)) : t ∈ Icc c d :=
    ⟨hx.1.le.trans ht.1, by linarith [ht.2, show r ≤ d - x from min_le_right _ _]⟩
  refine ⟨hI hx', by simp, r, hr, ?_⟩
  simp only [zero_mul, zero_add]
  rcases hm with hi | hd
  · exact .inl ⟨fun _ _ ht => hi (hl ht) hx' ht.2, fun _ _ ht => hi hx' (hu ht) ht.1⟩
  · exact .inr ⟨fun _ _ ht => hd (hl ht) hx' ht.2, fun _ _ ht => hd hx' (hu ht) ht.1⟩

abbrev HorizontalCrossingAtEachInteriorPointOfAMonotonePiece := @p942_l10

theorem p942_l10_slopes (hI : Icc c d ⊆ Icc a b) (hx : x ∈ Ioo c d)
    (hm : Chapter05.MonotonicOn f (Icc c d)) :
    (∀ m : ℝ, m ≤ 0 → CrossesAt13 (Icc a b) f x m (f x - m * x)) ∨
    (∀ m : ℝ, 0 ≤ m → CrossesAt13 (Icc a b) f x m (f x - m * x)) := by
  rcases hm with hi | hd
  · left
    intro m hm
    apply p938_l28.mpr
    apply p942_l10 hI hx
    left
    intro s hs t ht hst
    exact sub_le_sub (hi hs ht hst) (mul_le_mul_of_nonpos_left hst hm)
  · right
    intro m hm
    apply p938_l28.mpr
    apply p942_l10 hI hx
    right
    intro s hs t ht hst
    exact sub_le_sub (hd hs ht hst) (mul_le_mul_of_nonneg_left hst hm)

abbrev AWholeHalfLineOfSlopesCrossesEveryMonotonePiece := @p942_l10_slopes

theorem p942_l11 (hcd : c < d) (hI : Icc c d ⊆ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hm : Chapter05.MonotonicOn f (Icc c d))
    (hk : k ∈ Ioo (f c) (f d) ∨ k ∈ Ioo (f d) (f c)) :
    ∃ x ∈ Ioo c d, CrossesAt13 (Icc a b) f x 0 k := by
  have hv : k ∈ f '' Ioo c d :=
    hk.elim (fun h => intermediate_value_Ioo hcd.le (hf.mono hI) h)
      (fun h => intermediate_value_Ioo' hcd.le (hf.mono hI) h)
  obtain ⟨x, hx, rfl⟩ := hv
  exact ⟨x, hx, p942_l10 hI hx hm⟩

abbrev EveryStrictIntermediateLevelCrossesAMonotonePiece := @p942_l11

theorem p942_l12 (hg : g ∈ NoLineCrossings a b) :
    NowhereMonotonicOnInterval a b (curveValue13 g) := by
  intro c d hcd hI hm
  obtain ⟨x, hx, hx'⟩ := exists_between hcd
  exact hg 0 _ ⟨x, p942_l10 hI ⟨hx, hx'⟩ hm⟩

abbrev CrossingFreeCurvesAreNowhereMonotonic := @p942_l12

theorem theorem_13_118 (hab : a < b) :
    {g : C(Icc a b, ℝ) | NowhereMonotonicOnInterval a b (curveValue13 g)} ∈
      residual C(Icc a b, ℝ) :=
  mem_of_superset (theorem_13_116 hab) (fun _ hg => p942_l12 hg)

abbrev ContinuousNowhereMonotonicCurvesAreResidual := @theorem_13_118

theorem p941_l19 (hab : a < b) (hf : NowhereMonotonicOnInterval a b f)
    {T : Set (ℝ × ℝ)} (hT : T.Finite)
    (hmono : ∀ p ∈ T, Icc p.1 p.2 ⊆ Icc a b ∧ Chapter05.MonotonicOn f (Icc p.1 p.2)) :
    ¬ Icc a b ⊆ ⋃ p ∈ T, Icc p.1 p.2 := by
  obtain ⟨x, hx, hn⟩ := (Ioo_infinite hab).exists_notMem_finite (hT.image Prod.fst)
  intro h
  obtain ⟨p, hp, hu⟩ := mem_iUnion₂.mp (h (Ioo_subset_Icc_self hx))
  have hpx : p.1 < x := hu.1.lt_of_ne (fun he => hn ⟨p, hp, he⟩)
  exact hf p.1 p.2 (hpx.trans_le hu.2) (hmono p hp).1 (hmono p hp).2

abbrev NoFiniteCoverByMonotonePiecesForANowhereMonotonicCurve := @p941_l19

theorem p942_l21 :
    (∀ F : ℝ → ℝ, (∀ t, ¬ ContinuousAt F t) → ∀ t, ¬ DifferentiableAt ℝ F t) ∧
    ∃ F : ℝ → ℝ, (∀ t, ¬ ContinuousAt F t) ∧ ∀ t, ¬ DifferentiableAt ℝ F t := by
  have h (F : ℝ → ℝ) (hF : ∀ t, ¬ ContinuousAt F t) (t : ℝ) :
      ¬ DifferentiableAt ℝ F t := fun hd => hF t hd.continuousAt
  obtain ⟨F, hF, _⟩ := Chapter05.exercise_5_7_1
  exact ⟨h, F, hF, h F hF⟩

abbrev EverywhereDiscontinuousFunctionsAreNowhereDifferentiable := p942_l21

theorem p942_l23 :
    Continuous (abs : ℝ → ℝ) ∧ ∀ x : ℝ, DifferentiableAt ℝ (abs : ℝ → ℝ) x ↔ x ≠ 0 := by
  refine ⟨continuous_abs, fun x => ⟨?_, differentiableAt_abs⟩⟩
  rintro hd rfl
  exact not_differentiableAt_abs_zero hd

abbrev AbsoluteValueHasExactlyOneCorner := p942_l23

theorem p942_l24 (T : Finset ℝ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x, DifferentiableAt ℝ F x ↔ x ∉ T := by
  classical
  let F (U : Finset ℝ) (y : ℝ) := ∑ t ∈ U, |y - t|
  have diff (U : Finset ℝ) (x : ℝ) (hx : x ∉ U) : DifferentiableAt ℝ (F U) x := by
    refine DifferentiableAt.fun_sum (u := U) (A := fun t y : ℝ => |y - t|) ?_
    intro t ht
    have he : x ≠ t := fun he => hx (he.symm ▸ ht)
    exact (differentiableAt_id.sub_const t).abs (sub_ne_zero.mpr he)
  refine ⟨F T, by unfold F; fun_prop, fun x => ⟨?_, diff T x⟩⟩
  intro hd hx
  have hd' := hd.sub (diff (T.erase x) x (Finset.notMem_erase x T))
  have eq : F T - F (T.erase x) = fun y => |y - x| := by
    funext y
    rw [Pi.sub_apply]
    unfold F
    exact sub_eq_of_eq_add (Finset.add_sum_erase _ (fun t => |y - t|) hx).symm
  rw [eq] at hd'
  have ht : DifferentiableAt ℝ (fun y : ℝ => y + x) 0 := differentiableAt_id.add_const x
  have hcomp := (show DifferentiableAt ℝ (fun y => |y - x|) (0 + x) by simpa using hd').comp 0 ht
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, add_sub_cancel_right] using hcomp

abbrev ContinuousFunctionWithExactlyThePrescribedFiniteCorners := p942_l24

def p943_l08 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, ¬ DifferentiableWithinAt ℝ f (Icc a b) x

abbrev NowhereDifferentiableOnInterval := p943_l08

theorem p943_l13 (hg : g ∈ NoLineCrossings a b) :
    NowhereDifferentiableOnInterval a b (curveValue13 g) := by
  intro x hx hd
  have hc := p943_l12 hx hd.hasDerivWithinAt (lt_add_one _).ne'
  exact hg _ _ ⟨x, hc⟩

abbrev CrossingFreeCurvesAreNowhereDifferentiable := @p943_l13

theorem theorem_13_119 (hab : a < b) :
    {g : C(Icc a b, ℝ) | NowhereDifferentiableOnInterval a b (curveValue13 g)} ∈
      residual C(Icc a b, ℝ) :=
  mem_of_superset (theorem_13_116 hab) (fun _ hg => p943_l13 hg)

abbrev ContinuousNowhereDifferentiableCurvesAreResidual := @theorem_13_119

theorem p938_l23 (hab : a < b) :
    ∀ᶠ g : C(Icc a b, ℝ) in residual C(Icc a b, ℝ),
      NowhereMonotonicOnInterval a b (curveValue13 g) ∧
      NowhereDifferentiableOnInterval a b (curveValue13 g) :=
  mem_of_superset (theorem_13_116 hab) (fun _ hg => ⟨p942_l12 hg, p943_l13 hg⟩)

abbrev TypicalCurvesHaveNeitherMonotonePiecesNorFiniteDerivatives := @p938_l23

theorem p942_l05 (hab : a < b) :
    ∃ g : C(Icc a b, ℝ), g ∈ NoLineCrossings a b ∧
      NowhereMonotonicOnInterval a b (curveValue13 g) ∧
      NowhereDifferentiableOnInterval a b (curveValue13 g) := by
  obtain ⟨g, hg⟩ := (p938_l21 hab).2
  exact ⟨g, hg, p942_l12 hg, p943_l13 hg⟩

abbrev ExistsContinuousCurveWithAllThreeIrregularities := @p942_l05

theorem p942_l27 (hab : a < b) :
    ∃ (P : ℕ → Polynomial ℝ) (F : ℝ → ℝ),
      Chapter09.UniformSeriesOn (fun k t => (P k).eval t) F (Icc a b) ∧
      ContinuousOn F (Icc a b) ∧ NowhereDifferentiableOnInterval a b F := by
  obtain ⟨g, _, _, hd⟩ := p942_l05 hab
  obtain ⟨Q, hQ⟩ := Chapter10.exercise_10_8_10 (curveValue13_continuousOn g)
  let P : ℕ → Polynomial ℝ
    | 0 => Q 0
    | k + 1 => Q (k + 1) - Q k
  have hs (n : ℕ) (t : ℝ) :
      (∑ k ∈ Finset.range (n + 1), (P k).eval t) = (Q n).eval t := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show P (n + 1) = Q (n + 1) - Q n by rfl,
        Polynomial.eval_sub]
      ring
  refine ⟨P, curveValue13 g, (Chapter09.definition_9_9_iff ..).mpr ?_,
    curveValue13_continuousOn g, hd⟩
  intro ε hε
  obtain ⟨N, hN⟩ := (Chapter09.definition_9_9_iff ..).mp hQ ε hε
  refine ⟨N + 1, ?_⟩
  rintro (_ | n) hn t ht
  · exact False.elim (Nat.not_succ_le_zero N hn)
  · unfold Chapter09.FunctionPartialSum Chapter09.p562_l05
    rw [hs]
    exact hN n (Nat.le_of_succ_le_succ hn) t ht

abbrev UniformPolynomialSeriesCanHaveANowhereDifferentiableSum := @p942_l27

end Bruckner.ElementaryRealAnalysis.Chapter13
