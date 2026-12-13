import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy

/-! §8.5. All limits are limits of *finite* integrals. On every nondegenerate
truncation the identification with Cauchy's first method is `definition_8_2_iff`.
No summability of the absolute value is implicit in a signed limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def definition_8_11 (f : ℝ → ℝ) (a I : ℝ) : Prop :=
  ContinuousOn f (Ici a) ∧ Tendsto (fun t => ∫ x in a..t, f x) atTop (𝓝 I)

abbrev HasCauchyTailIntegral := definition_8_11

abbrev definition_8_11_convergent (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ I, HasCauchyTailIntegral f a I

abbrev CauchyTailConverges := definition_8_11_convergent

def definition_8_11_absolute (f : ℝ → ℝ) (a : ℝ) : Prop :=
  CauchyTailConverges f a ∧ CauchyTailConverges (fun x => |f x|) a

abbrev CauchyTailAbsolutelyConverges := definition_8_11_absolute

def exercise_8_5_1_definition (f : ℝ → ℝ) (b I : ℝ) : Prop :=
  ContinuousOn f (Iic b) ∧ Tendsto (fun t => ∫ x in t..b, f x) atBot (𝓝 I)

abbrev HasCauchyLowerTailIntegral := exercise_8_5_1_definition

def exercise_8_5_2_definition (f : ℝ → ℝ) (I : ℝ) : Prop :=
  Continuous f ∧ ∃ a L R, HasCauchyLowerTailIntegral f a L ∧
    HasCauchyTailIntegral f a R ∧ L + R = I

abbrev HasCauchyWholeIntegral := exercise_8_5_2_definition

variable {f g : ℝ → ℝ} {a b c d I J : ℝ}

namespace Tail

lemma compact (hf : ContinuousOn f (Ici a)) (hac : a ≤ c) (hcd : c ≤ d) :
    IntervalIntegrable f volume c d :=
  ContinuousOn.intervalIntegrable_of_Icc hcd (hf.mono fun _ hx => hac.trans hx.1)

lemma prefixDifference (hf : ContinuousOn f (Ici a)) (hac : a ≤ c) (hcd : c ≤ d) :
    (∫ x in a..d, f x) - (∫ x in a..c, f x) = ∫ x in c..d, f x :=
  sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (compact hf le_rfl hac) (compact hf hac hcd)).symm

lemma congr (h : HasCauchyTailIntegral f a I) (he : EqOn g f (Ici a)) :
    HasCauchyTailIntegral g a I := by
  refine ⟨h.1.congr he, h.2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  exact intervalIntegral.integral_congr (he.symm.mono (by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self))

lemma unique (hi : HasCauchyTailIntegral f a I) (hj : HasCauchyTailIntegral f a J) :
    I = J := tendsto_nhds_unique hi.2 hj.2

end Tail

theorem definition_8_11_truncations (hf : ContinuousOn f (Ici a)) (hab : a < b) :
    HasCauchyIntegral f a b I ↔ I = ∫ x in a..b, f x :=
  definition_8_2_iff hab (hf.mono Icc_subset_Ici_self)

abbrev TailTruncationsAreCauchyIntegrals := @definition_8_11_truncations

theorem p530_l32 (h : CauchyTailConverges f a) (hp : ∀ x ∈ Ici a, 0 ≤ f x) :
    CauchyTailAbsolutelyConverges f a := by
  refine ⟨h, ?_⟩
  obtain ⟨I, hi⟩ := h
  exact ⟨I, Tail.congr hi fun x hx => abs_of_nonneg (hp x hx)⟩

abbrev NonnegativeConvergentTailsConvergeAbsolutely := @p530_l32

theorem p529_l48 :
    HasCauchyLowerTailIntegral f b I ↔ HasCauchyTailIntegral (fun x => f (-x)) (-b) I := by
  constructor
  · intro h
    refine ⟨h.1.comp (continuous_neg.continuousOn : ContinuousOn (fun x : ℝ => -x) (Ici (-b)))
      (fun x hx => mem_Iic.mpr (neg_le.mp (mem_Ici.mp hx))), ?_⟩
    simpa only [Function.comp_def, intervalIntegral.integral_comp_neg f, neg_neg] using
      h.2.comp (show Tendsto (fun x : ℝ => -x) atTop atBot from tendsto_neg_atTop_atBot)
  · intro h
    have hc := h.1.comp (continuous_neg.continuousOn : ContinuousOn (fun x : ℝ => -x) (Iic b))
      (show MapsTo (fun x => -x) (Iic b) (Ici (-b)) from fun _ hx => mem_Ici.mpr (neg_le_neg (mem_Iic.mp hx)))
    refine ⟨by simpa only [Function.comp_def, neg_neg] using hc, ?_⟩
    simpa only [Function.comp_def, intervalIntegral.integral_comp_neg f, neg_neg] using
      h.2.comp (show Tendsto (fun x : ℝ => -x) atBot atTop from tendsto_neg_atBot_atTop)

abbrev ReflectAnInfiniteEndpoint := @p529_l48

theorem exercise_8_5_1 :
    HasCauchyLowerTailIntegral Real.exp 0 1 ∧
      ¬ ∃ I, HasCauchyLowerTailIntegral (fun _ => 1) 0 I := by
  constructor
  · refine ⟨Real.continuous_exp.continuousOn, ?_⟩
    simpa only [integral_exp, Real.exp_zero, sub_zero] using
      (Real.tendsto_exp_atBot.const_sub 1)
  · rintro ⟨I, _, hi⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, zero_sub] at hi
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_neg_atBot_atTop I hi

abbrev LowerTailConvergenceAndDivergence := exercise_8_5_1

theorem note_230 (hf : Continuous f) (b : ℝ) :
    HasCauchyWholeIntegral f I ↔ ∃ L R, HasCauchyLowerTailIntegral f b L ∧
      HasCauchyTailIntegral f b R ∧ L + R = I := by
  constructor
  · rintro ⟨_, a, L, R, hl, hr, rfl⟩
    let K := ∫ x in a..b, f x
    refine ⟨L + K, R - K, ⟨hf.continuousOn, (hl.2.add_const K).congr ?_⟩,
      ⟨hf.continuousOn, (hr.2.sub_const K).congr ?_⟩, by ring⟩
    · intro t
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable t a) (hf.intervalIntegrable a b)
    · intro t
      exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable a b) (hf.intervalIntegrable b t)).symm
  · rintro ⟨L, R, hl, hr, he⟩
    exact ⟨hf, b, L, R, hl, hr, he⟩

abbrev WholeLineSplitPointIndependence := @note_230

theorem note_230_unique (hi : HasCauchyWholeIntegral f I) (hj : HasCauchyWholeIntegral f J) :
    I = J := by
  obtain ⟨L, R, hl, hr, rfl⟩ := (note_230 hi.1 0).mp hi
  obtain ⟨U, V, hu, hv, rfl⟩ := (note_230 hj.1 0).mp hj
  rw [tendsto_nhds_unique hl.2 hu.2, Tail.unique hr hv]

abbrev WholeLineIntegralUnique := @note_230_unique

theorem exercise_8_5_2 :
    HasCauchyWholeIntegral (fun x => Real.exp (-|x|)) 2 ∧
      ¬ ∃ I, HasCauchyWholeIntegral (fun _ => 1) I := by
  constructor
  · have hc : Continuous (fun x : ℝ => Real.exp (-|x|)) := by fun_prop
    refine ⟨hc, 0, 1, 1, ⟨hc.continuousOn, exercise_8_5_1.1.2.congr' ?_⟩,
      ⟨hc.continuousOn, ?_⟩, by norm_num⟩
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro x hx
      dsimp only
      rw [abs_of_nonpos hx.2, neg_neg]
    · have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
      rw [sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      calc
        1 - Real.exp (-t) = ∫ x in (0 : ℝ)..t, Real.exp (-x) := by
          rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, Real.exp_zero]
        _ = _ := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ht]
          intro x hx
          dsimp only
          rw [abs_of_nonneg hx.1]
  · rintro ⟨I, hi⟩
    obtain ⟨L, _, hl, _, _⟩ := (note_230 hi.1 0).mp hi
    exact exercise_8_5_1.2 ⟨L, hl⟩

abbrev WholeLineConvergenceAndDivergence := exercise_8_5_2

theorem exercise_8_5_11 (hf : ContinuousOn f (Ici a)) :
    CauchyTailConverges f a ↔ ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, ∀ c d : ℝ, M < c → c < d → |∫ x in c..d, f x| < ε := by
  let F := fun t => ∫ x in a..t, f x
  constructor
  · rintro ⟨I, _, hi⟩ ε hε
    obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hi.cauchySeq ε hε
    refine ⟨max a N, ?_⟩
    intro c d hc hd
    obtain ⟨hac, hnc⟩ := max_lt_iff.mp hc
    rw [← Tail.prefixDifference hf hac.le hd.le, ← Real.dist_eq]
    exact hn d (hnc.trans hd).le c hnc.le
  · intro h
    have hc : CauchySeq F := by
      apply Metric.cauchySeq_iff'.mpr
      intro ε hε
      obtain ⟨M, hm⟩ := h ε hε
      obtain ⟨N, hn⟩ := exists_gt (max a M)
      obtain ⟨ha, hM⟩ := max_lt_iff.mp hn
      refine ⟨N, ?_⟩
      intro t ht
      rcases ht.eq_or_lt with rfl | hnt
      · rwa [dist_self]
      · rw [Real.dist_eq]
        unfold F
        rw [Tail.prefixDifference hf ha.le hnt.le]
        exact hm N t hM hnt
    obtain ⟨I, hi⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨I, hf, hi⟩

abbrev CauchyCriterionForInfiniteIntegrals := @exercise_8_5_11

theorem exercise_8_5_12 (hf : ContinuousOn f (Ici a)) :
    CauchyTailAbsolutelyConverges f a ↔ ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, ∀ c d : ℝ, M < c → c < d → (∫ x in c..d, |f x|) < ε := by
  constructor
  · intro h ε hε
    obtain ⟨M, hm⟩ := (exercise_8_5_11 hf.abs).mp h.2 ε hε
    exact ⟨M, fun c d hc hd => (le_abs_self _).trans_lt (hm c d hc hd)⟩
  · intro h
    constructor
    · apply (exercise_8_5_11 hf).mpr
      intro ε hε
      obtain ⟨M, hm⟩ := h ε hε
      exact ⟨M, fun c d hc hd =>
        (intervalIntegral.abs_integral_le_integral_abs hd.le).trans_lt (hm c d hc hd)⟩
    · apply (exercise_8_5_11 hf.abs).mpr
      intro ε hε
      obtain ⟨M, hm⟩ := h ε hε
      refine ⟨M, fun c d hc hd => ?_⟩
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hd.le
        (fun x => abs_nonneg (f x)))]
      exact hm c d hc hd

abbrev AbsoluteCauchyCriterionForInfiniteIntegrals := @exercise_8_5_12

theorem p530_l32_comparison (hf : ContinuousOn f (Ici a)) (hg : CauchyTailConverges g a)
    (hle : ∀ x ∈ Ici a, |f x| ≤ g x) : CauchyTailAbsolutelyConverges f a := by
  obtain ⟨J, hj⟩ := hg
  apply (exercise_8_5_12 hf).mpr
  intro ε hε
  obtain ⟨M, hm⟩ := (exercise_8_5_11 hj.1).mp ⟨J, hj⟩ ε hε
  refine ⟨max a M, ?_⟩
  intro c d hc hd
  obtain ⟨ha, hM⟩ := max_lt_iff.mp hc
  exact (intervalIntegral.integral_mono_on hd.le (Tail.compact hf.abs ha.le hd.le)
    (Tail.compact hj.1 ha.le hd.le) (fun x hx => hle x (ha.le.trans hx.1))).trans_lt
      ((le_abs_self _).trans_lt (hm c d hM hd))

abbrev DominatedTailsConvergeAbsolutely := @p530_l32_comparison

end
end Bruckner.ElementaryRealAnalysis.Chapter08
