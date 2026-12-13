import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeContinuityOscillation
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter09.Introduction
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformContinuity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §9.6.1. The anchor is used only to obtain convergence of the functions.
The slope argument then works at any point, including either endpoint.
Continuity of the derivatives is not assumed. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

variable {F D : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b x y c ε : ℝ}

theorem p603_l05 (hu : UniformLimitOn D g (Icc a b))
    (h₀ : Tendsto (fun n => F n x) atTop (𝓝 c)) (hε : 0 < ε) :
    ∃ N₁ N : ℕ, N₁ < N ∧
      (∀ n ≥ N₁, ∀ m ≥ N₁, ∀ t ∈ Icc a b, |D n t - D m t| < ε) ∧
      ∀ n ≥ N, ∀ m ≥ N, |F n x - F m x| < ε := by
  obtain ⟨N₁, hD⟩ := (definition_9_11_iff D _).mp hu.uniformCauchySeqOn ε hε
  obtain ⟨N₂, hF⟩ := Metric.cauchySeq_iff.mp h₀.cauchySeq ε hε
  refine ⟨N₁, max (N₁ + 1) N₂, lt_of_lt_of_le (Nat.lt_succ_self N₁) (le_max_left _ _),
    hD, fun n hn m hm => ?_⟩
  rw [← Real.dist_eq]
  exact hF n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)

abbrev CommonTailForDerivativesAndAnchorValues := @p603_l05

private theorem orderedIncrement {H d : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt H (d t) (Icc a b) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    ∃ z ∈ Ioo x y, H y - H x = (y - x) * d z := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have h (t : ℝ) (ht : t ∈ Icc x y) := (hd t (hs ht)).mono hs
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope H d hxy
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  exact ⟨z, hz, by rw [he, mul_div_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]⟩

theorem p603_l13 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (n m : ℕ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hne : y ≠ x) :
    ∃ z ∈ uIoo x y, F n y - F m y - (F n x - F m x) = (y - x) * (D n z - D m z) := by
  have h (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun u => F n u - F m u) (D n t - D m t) (Icc a b) t :=
    (hd n t ht).sub (hd m t ht)
  rcases lt_or_gt_of_ne hne with hyx | hxy
  · obtain ⟨z, hz, he⟩ := orderedIncrement h hy hx hyx
    refine ⟨z, Ioo_subset_uIoo' hz, ?_⟩
    calc
      _ = -(F n x - F m x - (F n y - F m y)) := by ring
      _ = _ := by rw [he]; ring
  · obtain ⟨z, hz, he⟩ := orderedIncrement h hx hy hxy
    exact ⟨z, Ioo_subset_uIoo hz, he⟩

abbrev MeanValueIdentityForTheDifferenceOfTwoApproximants := @p603_l13

theorem p603_l28 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    {n m : ℕ} (hD : ∀ t ∈ Icc a b, |D n t - D m t| < ε)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |F n y - F n x - (F m y - F m x)| ≤ |y - x| * ε := by
  by_cases h : y = x
  · simp [h]
  obtain ⟨z, hz, he⟩ := p603_l13 hd n m hx hy h
  rw [show F n y - F n x - (F m y - F m x) = F n y - F m y - (F n x - F m x) by ring,
    he, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (hD z (Ioo_subset_Icc_self (uIoo_subset_Ioo hx hy hz))).le (abs_nonneg _)

abbrev DerivativeTailControlsEveryIncrementDifference := @p603_l28

theorem p603_l20 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hx : x ∈ Icc a b)
    (h₀ : Tendsto (fun n => F n x) atTop (𝓝 c)) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ Icc a b,
      |F n y - F m y| < ε * (1 + (b - a)) := by
  obtain ⟨N₁, N, hN, hD, hF⟩ := p603_l05 hu h₀ hε
  refine ⟨N, fun n hn m hm y hy => ?_⟩
  have h := p603_l28 hd (hD n (hN.le.trans hn) m (hN.le.trans hm)) hx hy
  have hlen : |y - x| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hy.1, hx.2], by linarith [hx.1, hy.2]⟩
  calc
    |F n y - F m y| =
        |F n x - F m x + (F n y - F n x - (F m y - F m x))| := by
          congr 1
          ring
    _ ≤ |F n x - F m x| + |F n y - F n x - (F m y - F m x)| := abs_add_le _ _
    _ < ε + (b - a) * ε := add_lt_add_of_lt_of_le (hF n hn m hm)
      (h.trans (mul_le_mul_of_nonneg_right hlen hε.le))
    _ = ε * (1 + (b - a)) := by ring

abbrev UniformTailBoundFromOneAnchorAndIntervalLength := @p603_l20

theorem p603_l25 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hx : x ∈ Icc a b)
    (h₀ : Tendsto (fun n => F n x) atTop (𝓝 c)) :
    UniformlyCauchyOn F (Icc a b) ∧
      ∃ f, UniformLimitOn F f (Icc a b) ∧ ContinuousOn f (Icc a b) := by
  have hC : UniformlyCauchyOn F (Icc a b) := by
    apply (definition_9_11_iff _ _).mpr
    intro δ hδ
    have hpos : 0 < 1 + (b - a) := by linarith [hx.1, hx.2]
    have h := p603_l20 hd hu hx h₀ (div_pos hδ hpos)
    rwa [div_mul_cancel₀ _ hpos.ne'] at h
  obtain ⟨f, hf⟩ := (theorem_9_12 _ _).mpr hC
  exact ⟨hC, f, hf, theorem_9_22_on hf fun n t ht => (hd n t ht).continuousWithinAt⟩

abbrev OneAnchorGivesAContinuousUniformLimit := @p603_l25

theorem p603_l33 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hp : PointwiseLimitOn F f (Icc a b))
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |F n y - F n x - (f y - f x)| ≤ |y - x| * ε := by
  obtain ⟨N, hN⟩ := (definition_9_11_iff D _).mp hu.uniformCauchySeqOn ε hε
  refine ⟨N, fun n hn x hx y hy => ?_⟩
  have ht : Tendsto (fun _ : ℕ => F n y - F n x) atTop (𝓝 (F n y - F n x)) :=
    tendsto_const_nhds
  apply le_of_tendsto (ht.sub ((hp y hy).sub (hp x hx))).abs
  exact (eventually_ge_atTop N).mono fun m hm => p603_l28 hd (hN n hn m hm) hx hy

abbrev PassTheIncrementEstimateToTheFunctionLimit := @p603_l33

theorem p603_l37 (hu : UniformLimitOn D g (Icc a b)) (hx : x ∈ Icc a b)
    (N : ℕ) (hε : 0 < ε) : ∃ M > N, |D M x - g x| < ε := by
  obtain ⟨M, hM⟩ := (definition_9_9_iff _ _ _).mp hu ε hε
  exact ⟨max M (N + 1), (Nat.lt_succ_self N).trans_le (le_max_right _ _),
    hM _ (le_max_left _ _) x hx⟩

abbrev ChooseALateDerivativeNearItsLimit := @p603_l37

theorem p604_l04 (hd : HasDerivWithinAt f c (Icc a b) x) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Icc a b, y ≠ x → |y - x| < δ →
      |(f y - f x) / (y - x) - c| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp hd) ε hε
  refine ⟨δ, hδ, fun y hy hne hclose => ?_⟩
  simpa only [Real.dist_eq, slope_def_field] using
    h (show y ∈ Icc a b \ {x} from ⟨hy, hne⟩) (by rwa [Real.dist_eq])

abbrev InwardDifferenceQuotientEstimate := @p604_l04

theorem p604_l20 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hp : PointwiseLimitOn F f (Icc a b))
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, y ≠ x →
      |(F n y - F n x) / (y - x) - (f y - f x) / (y - x)| < ε := by
  obtain ⟨N, hN⟩ := p603_l33 hd hu hp (half_pos hε)
  refine ⟨N, fun n hn x hx y hy hne => ?_⟩
  rw [← sub_div, abs_div]
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hN n hn x hx y hy)

abbrev LateDifferenceQuotientsApproximateTheLimitUniformly := @p604_l20

theorem p604_l35 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hp : PointwiseLimitOn F f (Icc a b))
    (hx : x ∈ Icc a b) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Icc a b, y ≠ x → |y - x| < δ →
      |(f y - f x) / (y - x) - g x| < 3 * ε := by
  obtain ⟨N, hN⟩ := p604_l20 hd hu hp hε
  obtain ⟨M, hM, hclose⟩ := p603_l37 hu hx N hε
  obtain ⟨δ, hδ, hq⟩ := p604_l04 (hd M x hx) hε
  refine ⟨δ, hδ, fun y hy hne hdist => ?_⟩
  have h := hN M hM.le x hx y hy hne
  rw [abs_sub_comm] at h
  linarith only [h, hclose, hq y hy hne hdist,
    abs_sub_le ((f y - f x) / (y - x)) ((F M y - F M x) / (y - x)) (g x),
    abs_sub_le ((F M y - F M x) / (y - x)) (D M x) (g x)]

abbrev ThreeErrorsInTheLimitDifferenceQuotient := @p604_l35

theorem p604_l49 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hp : PointwiseLimitOn F f (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := by
  intro x hx
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := p604_l35 hd hu hp hx (show 0 < ε / 3 by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  rw [Real.dist_eq] at hdist
  rw [Real.dist_eq, slope_def_field]
  linarith only [h y hy.1 hy.2 hdist]

abbrev DifferentiateWithoutContinuityOfTheDerivatives := @p604_l49

theorem theorem_9_37 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hx : x ∈ Icc a b)
    (h₀ : Tendsto (fun n => F n x) atTop (𝓝 c)) :
    ∃ f, UniformLimitOn F f (Icc a b) ∧ ContinuousOn f (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
  obtain ⟨f, hf, hc⟩ := (p603_l25 hd hu hx h₀).2
  exact ⟨f, hf, hc, p604_l49 hd hu (fun _ ht => hf.tendsto_at ht)⟩

abbrev UniformDerivativesAndOneConvergentValue := @theorem_9_37

theorem p602_l30 :
    ∃ u : ℝ → ℝ, (∀ t ∈ Icc (-1) 1, HasDerivWithinAt u (deriv u t) (Icc (-1) 1) t) ∧
      ¬ ContinuousOn (deriv u) (Icc (-1) 1) ∧
      UniformLimitOn (fun _ => deriv u) (deriv u) (Icc (-1) 1) ∧
      ∃ f, UniformLimitOn (fun _ => u) f (Icc (-1) 1) ∧ ContinuousOn f (Icc (-1) 1) ∧
        ∀ t ∈ Icc (-1) 1, HasDerivWithinAt f (deriv u t) (Icc (-1) 1) t := by
  obtain ⟨u, hd, hn⟩ := Chapter07.exercise_7_2_21
  have hu : UniformLimitOn (fun _ => deriv u) (deriv u) (Icc (-1) 1) :=
    (definition_9_9_iff _ _ _).mpr fun ε hε => ⟨0, fun _ _ _ _ => by simpa using hε⟩
  have h (t : ℝ) (_ : t ∈ Icc (-1) 1) := (hd t).hasDerivAt.hasDerivWithinAt (s := Icc (-1) 1)
  refine ⟨u, h, fun hc => hn (hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))), hu, ?_⟩
  exact theorem_9_37 (F := fun _ => u) (D := fun _ => deriv u) (fun _ => h) hu
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num) tendsto_const_nhds

abbrev ConstantSequenceWithADiscontinuousDerivative := p602_l30

theorem corollary_9_38 (hd : ∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (F k) (D k t) (Icc a b) t)
    (hu : UniformSeriesOn D g (Icc a b)) (hx : x ∈ Icc a b)
    (h₀ : Chapter03.OrderedSum (fun k => F k x) c) :
    ∃ f, UniformSeriesOn F f (Icc a b) ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt f (g t) (Icc a b) t ∧ Chapter03.OrderedSum (fun k => D k t) (g t) := by
  have hs (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (FunctionPartialSum F n) (FunctionPartialSum D n t) (Icc a b) t :=
    p559_l14 (F := F) (G := D) (n := n) (fun k _ => hd k) t ht
  obtain ⟨f, hf, _, hf'⟩ := theorem_9_37 hs hu hx h₀
  exact ⟨f, hf, fun t ht => ⟨hf' t ht, hu.tendsto_at ht⟩⟩

abbrev DifferentiateAnOrderedSeriesFromOneConvergentValue := @corollary_9_38

theorem p604_l73 (a b : ℝ) :
    let F := fun (n : ℕ) (_ : ℝ) => (n : ℝ) + 1
    (∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) 0 (Icc a b) t) ∧
    UniformLimitOn (fun _ _ => 0) (fun _ => 0) (Icc a b) ∧
    ∀ t ∈ Icc a b, ¬ ∃ c : ℝ, Tendsto (fun n => F n t) atTop (𝓝 c) := by
  intro F
  refine ⟨fun n t _ => (hasDerivAt_const t ((n : ℝ) + 1)).hasDerivWithinAt, ?_, ?_⟩
  · exact (definition_9_9_iff _ _ _).mpr fun ε hε => ⟨0, fun _ _ _ _ => by simpa using hε⟩
  · rintro t _ ⟨c, hc⟩
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    exact not_tendsto_nhds_of_tendsto_atTop ht c hc

abbrev DivergentConstantPrimitivesHaveUniformlyZeroDerivatives := p604_l73

theorem p605_l04 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hx : x ∈ Icc a b) :
    ∃ f, UniformLimitOn (fun n t => F n t - F n x) f (Icc a b) ∧ f x = 0 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
  have h (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun y => F n y - F n x) (D n t) (Icc a b) t :=
    (hd n t ht).sub_const (F n x)
  have hz : Tendsto (fun n => F n x - F n x) atTop (𝓝 0) := by
    simp only [sub_self]
    exact tendsto_const_nhds
  obtain ⟨f, hf, _, hf'⟩ := theorem_9_37 h hu hx hz
  exact ⟨f, hf, tendsto_nhds_unique (hf.tendsto_at hx) hz, hf'⟩

abbrev UniformLimitOfDerivativesHasANormalizedPrimitive := @p605_l04

theorem p605_l06 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) :
    ∃ f, ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨f, _, _, hf⟩ := p605_l04 hd hu (left_mem_Icc.mpr hab)
    exact ⟨f, hf⟩
  · exact ⟨fun _ => 0, fun _ ht => (hab.not_ge (ht.1.trans ht.2)).elim⟩

abbrev UniformLimitOfDerivativesIsADerivative := @p605_l06

end Bruckner.ElementaryRealAnalysis.Chapter09
