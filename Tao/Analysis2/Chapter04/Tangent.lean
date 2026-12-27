import Tao.Analysis2.Chapter04.TrigonometricPeriod
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Exercise 4.7.8 (PDF 105). On the principal open interval cosine is
positive. Differentiate the quotient, determine both infinite limits and
use the intermediate value theorem to show surjectivity. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09

abbrev tangentInterval := Ioo (-(firstSineZero/2)) (firstSineZero/2)

def exercise_4_7_8_tan (x : ℝ) := Real.sin x / Real.cos x

abbrev tangent := exercise_4_7_8_tan

theorem tangentIntervalOrder : -(firstSineZero/2) < firstSineZero/2 := by linarith [p104_l06.1]

theorem positiveCosine {x : ℝ} (hx : x ∈ tangentInterval) : 0 < Real.cos x := by
  rw [← exercise_4_7_3_hint.2.2 x]
  exact p104_l07 ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem exercise_4_7_8_derivative {x : ℝ} (hx : x ∈ tangentInterval) :
    HasDerivAt tangent (1 + tangent x ^ 2) x := by
  have hn := (positiveCosine hx).ne'
  apply ((theorem_4_7_2_b x).1.fun_div (theorem_4_7_2_b x).2 hn).congr_deriv
  unfold tangent exercise_4_7_8_tan
  field_simp
  ring

abbrev TangentDerivative := @exercise_4_7_8_derivative

theorem tangentContinuous : ContinuousOn tangent tangentInterval :=
  fun _ hx => (exercise_4_7_8_derivative hx).continuousAt.continuousWithinAt

theorem exercise_4_7_8_mono : StrictMonoOn tangent tangentInterval := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) tangentContinuous
  intro x hx
  rw [(exercise_4_7_8_derivative (interior_subset hx)).deriv]
  positivity

abbrev TangentStrictlyIncreasing := exercise_4_7_8_mono

theorem exercise_4_7_8_limits :
    Tendsto tangent (𝓝[tangentInterval] (firstSineZero/2)) atTop ∧
    Tendsto tangent (𝓝[tangentInterval] (-(firstSineZero/2))) atBot := by
  have hc (x : ℝ) (hx : Real.cos x = 0) :
      Tendsto (fun t => (Real.cos t)⁻¹) (𝓝[tangentInterval] x) atTop := by
    apply tendsto_inv_nhdsGT_zero.comp (f := Real.cos)
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · rw [← hx]
      exact (p103_l16.2.1.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact positiveCosine ht
  have hs (x : ℝ) := (p103_l16.1.tendsto x).mono_left
    (nhdsWithin_le_nhds (s := tangentInterval))
  obtain ⟨hu,hv,_⟩ := exercise_4_7_3_hint
  rw [show tangent = fun t => Real.sin t * (Real.cos t)⁻¹ from
    funext fun t => div_eq_mul_inv _ _]
  exact ⟨(hs _).pos_mul_atTop (by rw [hu]; exact zero_lt_one) (hc _ hv),
    (hs _).neg_mul_atTop (by rw [(theorem_4_7_2_c _).1,hu]; norm_num)
      (hc _ ((theorem_4_7_2_c _).2.trans hv))⟩

abbrev TangentEndpointLimits := exercise_4_7_8_limits

theorem tangentBracket (y : ℝ) :
    ∃ a ∈ tangentInterval, ∃ b ∈ tangentInterval, a < b ∧ tangent a < y ∧ y < tangent b := by
  haveI : NeBot (𝓝[tangentInterval] (firstSineZero/2)) :=
    right_nhdsWithin_Ioo_neBot tangentIntervalOrder
  haveI : NeBot (𝓝[tangentInterval] (-(firstSineZero/2))) :=
    left_nhdsWithin_Ioo_neBot tangentIntervalOrder
  have hmem (x : ℝ) : ∀ᶠ a in 𝓝[tangentInterval] x, a ∈ tangentInterval := self_mem_nhdsWithin
  obtain ⟨a,ha,hl⟩ := ((hmem _).and
    (exercise_4_7_8_limits.2.eventually (eventually_lt_atBot y))).exists
  obtain ⟨b,hb,hu⟩ := ((hmem _).and
    (exercise_4_7_8_limits.1.eventually (eventually_gt_atTop y))).exists
  exact ⟨a,ha,b,hb,(exercise_4_7_8_mono.lt_iff_lt ha hb).mp (hl.trans hu),hl,hu⟩

theorem tangentBracketInside {a b : ℝ} (ha : a ∈ tangentInterval) (hb : b ∈ tangentInterval) :
    Icc a b ⊆ tangentInterval := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩

theorem exercise_4_7_8_bij : BijOn tangent tangentInterval univ := by
  refine ⟨fun _ _ => mem_univ _,exercise_4_7_8_mono.injOn,fun y _ => ?_⟩
  obtain ⟨a,ha,b,hb,h,hl,hu⟩ := tangentBracket y
  have hs := tangentBracketInside ha hb
  obtain ⟨x,hx,he⟩ := theorem_9_7_1 h (tangentContinuous.mono hs) (.inl ⟨hl.le,hu.le⟩)
  exact ⟨x,hs hx,he⟩

abbrev PrincipalTangentBijection := exercise_4_7_8_bij

end

end Tao.Analysis2.Chapter04
