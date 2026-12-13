import Bruckner.ElementaryRealAnalysis.Chapter08.CauchyPropertiesFTC
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamples
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformExercisesSeries
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! §9.6. For continuous derivatives the two fundamental theorems suffice.
All derivatives on a closed interval are taken within that interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

variable {a b x : ℝ} {F D : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem p600_l58 (hab : a < b) (hc : ∀ n, ContinuousOn (F n) (Icc a b)) :
    (UniformLimitOn F f (Icc a b) →
      Tendsto (fun n => ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, f t))) ∧
    (UniformSeriesOn F f (Icc a b) →
      Chapter03.OrderedSum (fun k => ∫ t in a..b, F k t) (∫ t in a..b, f t)) :=
  ⟨fun hu => (theorem_9_26 hab hc hu).2, fun hu => (corollary_9_27 hab hc hu).2⟩

abbrev IntegrateUniformLimitsAndSeriesPrefixes := @p600_l58

theorem p601_l12 (hab : a < b) (hc : ∀ n, ContinuousOn (D n) (Icc a b))
    (hu : UniformLimitOn D g (Icc a b)) :
    ContinuousOn g (Icc a b) ∧ ∀ x ∈ Icc a b,
      Tendsto (fun n => ∫ t in a..x, D n t) atTop (𝓝 (∫ t in a..x, g t)) := by
  refine ⟨(theorem_9_26 hab hc hu).1, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl | hax
  · simp only [intervalIntegral.integral_same]
    exact tendsto_const_nhds
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  exact (theorem_9_26 hax (fun n => (hc n).mono hs) (hu.mono hs)).2

abbrev IntegrateTheUniformDerivativeLimitToEveryEndpoint := @p601_l12

theorem p601_l25 (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hc : ∀ n, ContinuousOn (D n) (Icc a b)) (n : ℕ) (hx : x ∈ Icc a b) :
    (∫ t in a..x, D n t) = F n x - F n a := by
  rcases hx.1.eq_or_lt with rfl | hax
  · rw [intervalIntegral.integral_same, sub_self]
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  exact Chapter08.theorem_8_9 hax ((hc n).mono hs) fun t ht => (hd n t (hs ht)).mono hs

abbrev IntegralsOfDerivativesGiveEndpointDifferences := @p601_l25

theorem p601_l32 (hab : a < b)
    (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (F n) (D n t) (Icc a b) t)
    (hc : ∀ n, ContinuousOn (D n) (Icc a b)) (hu : UniformLimitOn D g (Icc a b))
    (hp : PointwiseLimitOn F f (Icc a b)) (hx : x ∈ Icc a b) :
    f x = Chapter08.IndefiniteIntegral g a x + f a := by
  have ht := (p601_l12 hab hc hu).2 x hx
  have hs := (hp x hx).sub (hp a (left_mem_Icc.mpr hab.le))
  apply sub_eq_iff_eq_add.mp
  exact tendsto_nhds_unique hs (ht.congr' (Eventually.of_forall fun n => p601_l25 hd hc n hx))

abbrev LimitFunctionRecoveredFromItsInitialValueAndIntegral := @p601_l32

theorem theorem_9_34 (hab : a < b)
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (F n) (D n x) (Icc a b) x)
    (hc : ∀ n, ContinuousOn (D n) (Icc a b)) (hu : UniformLimitOn D g (Icc a b))
    (hp : PointwiseLimitOn F f (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := by
  intro x hx
  have hi := Chapter08.theorem_8_8 hab (p601_l12 hab hc hu).1 x hx
  exact (hi.add_const (f a)).congr_of_mem (fun _ hy => p601_l32 hab hd hc hu hp hy) hx

abbrev DifferentiateAPointwiseLimitWithUniformContinuousDerivatives := @theorem_9_34

theorem corollary_9_35 (hab : a < b)
    (hd : ∀ k, ∀ x ∈ Icc a b, HasDerivWithinAt (F k) (D k x) (Icc a b) x)
    (hc : ∀ k, ContinuousOn (D k) (Icc a b)) (hp : PointwiseSeriesOn F f (Icc a b))
    (hu : UniformSeriesOn D g (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := by
  refine theorem_9_34 (F := FunctionPartialSum F) (D := FunctionPartialSum D) hab ?_ ?_ hu hp
  · exact fun n => p559_l14 (F := F) (G := D) (n := n) fun k _ => hd k
  · exact fun n => p559_l13 (F := D) (n := n) fun k _ => hc k

abbrev DifferentiateASeriesWithUniformContinuousDerivativeSeries := @corollary_9_35

theorem p602_l04 :
    PointwiseSeriesOn (fun k x => x ^ k) (fun x => (1 - x)⁻¹) (Ioo (-1) 1) :=
  fun _ hx => (hasSum_geometric_of_abs_lt_one (abs_lt.mpr hx)).tendsto_sum_nat

abbrev GeometricSeriesOnTheOpenUnitInterval := p602_l04

theorem p602_l22 (hs : Icc a b ⊆ Ioo (-1) 1) :
    UniformSeriesOn (fun k x => ((k : ℝ) + 1) * x ^ k)
      (fun x => ∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) (Icc a b) := by
  obtain ⟨g, hg⟩ := exercise_9_3_17_c hs
  exact TendstoUniformlyOn.congr_right hg fun x hx =>
    tendsto_nhds_unique (hg.tendsto_at hx) (exercise_9_3_17_a x (hs hx))

abbrev LocalUniformSumOfTheGeometricDerivatives := @p602_l22

private theorem geometricDerivativeValue (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) = 1 / (1 - x) ^ 2 := by
  obtain ⟨u, hu, hux⟩ := exists_between hx.1
  obtain ⟨v, hxv, hv⟩ := exists_between hx.2
  have hs : Icc u v ⊆ Ioo (-1) 1 := fun _ hy => ⟨hu.trans_le hy.1, hy.2.trans_lt hv⟩
  have hp : PointwiseSeriesOn (fun k t => t ^ (k + 1))
      (fun t => (1 - t)⁻¹ - 1) (Icc u v) := by
    intro t ht
    have h := (Chapter03.p145_l26 (fun k => t ^ k) 1 ((1 - t)⁻¹)).mp (p602_l04 t (hs ht))
    rw [show (fun k : ℕ => t ^ (1 + k)) = (fun k => t ^ (k + 1)) by
      funext k; rw [Nat.add_comm], Finset.sum_range_one, pow_zero] at h
    exact h
  have hd (k : ℕ) (t : ℝ) (_ : t ∈ Icc u v) :
      HasDerivWithinAt (fun y => y ^ (k + 1)) (((k : ℝ) + 1) * t ^ k) (Icc u v) t := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
      (hasDerivWithinAt_pow (s := Icc u v) (k + 1) t)
  have h := corollary_9_35 (F := fun k t => t ^ (k + 1))
    (D := fun k t => ((k : ℝ) + 1) * t ^ k) (hux.trans hxv) hd
    (fun k => (continuous_const.mul (continuous_id.pow k)).continuousOn) hp (p602_l22 hs)
    x ⟨hux.le, hxv.le⟩
  have h' : HasDerivAt (fun t => (1 - t)⁻¹ - 1) (1 / (1 - x) ^ 2) x := by
    have hr := (((hasDerivAt_id' x).const_sub 1).inv (sub_ne_zero.mpr hx.2.ne')).sub_const 1
    rw [neg_neg] at hr
    exact hr
  exact (h.hasDerivAt (Icc_mem_nhds hux hxv)).unique h'

/-- In (16), index `k` stands for the positive index `k + 1`. -/
theorem example_9_36 :
    PointwiseSeriesOn (fun k x => ((k : ℝ) + 1) * x ^ k)
      (fun x => 1 / (1 - x) ^ 2) (Ioo (-1) 1) ∧
    ∀ a b : ℝ, Icc a b ⊆ Ioo (-1) 1 →
      UniformSeriesOn (fun k x => ((k : ℝ) + 1) * x ^ k)
        (fun x => 1 / (1 - x) ^ 2) (Icc a b) := by
  constructor
  · intro x hx
    dsimp only
    rw [← geometricDerivativeValue hx]
    exact exercise_9_3_17_a x hx
  · intro a b hs
    exact TendstoUniformlyOn.congr_right (p602_l22 hs) fun _ hx =>
      geometricDerivativeValue (hs hx)

abbrev DifferentiateTheGeometricSeriesOnCompactSubintervals := example_9_36

theorem p602_l33 :
    (∀ n x, HasDerivWithinAt (ScaledPower n) (x ^ n) (Icc 0 1) x) ∧
    (∀ n : ℕ, ContinuousOn (fun x : ℝ => x ^ n) (Icc 0 1)) ∧
    PointwiseLimitOn ScaledPower (fun _ => 0) (Icc 0 1) ∧
    PointwiseLimitOn (fun n => derivWithin (ScaledPower n) (Icc 0 1))
      PowerEndpointLimit (Icc 0 1) ∧
    (∀ x : ℝ, HasDerivWithinAt (fun _ => (0 : ℝ)) 0 (Icc 0 1) x) ∧
    ¬ Tendsto (fun n => derivWithin (ScaledPower n) (Icc 0 1) 1) atTop
      (𝓝 (derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) 1)) :=
  ⟨example_9_5.1, fun n => continuousOn_pow n, example_9_5.2⟩

abbrev PointwiseDerivativeConvergenceDoesNotSuffice := p602_l33

end Bruckner.ElementaryRealAnalysis.Chapter09
