import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityGlobal
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeDarboux
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §7.9, Exercises 3–4 and the unbounded range in Exercise 1(d).
Both products are bounded, even though their difference rules out primitives. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter Real
open scoped Topology

noncomputable section

theorem p469_l08 (p q : Polynomial ℝ) (f g : ℝ → ℝ) :
    (∀ x, (p + q).eval x = p.eval x + q.eval x ∧ (p * q).eval x = p.eval x * q.eval x) ∧
    (Continuous f → Continuous g → Continuous (f + g) ∧ Continuous (f * g)) ∧
    (Differentiable ℝ f → Differentiable ℝ g →
      Differentiable ℝ (f + g) ∧ Differentiable ℝ (f * g)) :=
  ⟨fun _ => ⟨Polynomial.eval_add, Polynomial.eval_mul⟩, fun hf hg => ⟨hf.add hg, hf.mul hg⟩,
    fun hf hg => ⟨hf.add hg, hf.mul hg⟩⟩

abbrev FamiliarFunctionClassesClosedUnderSumsAndProducts := p469_l08

abbrev p469_l09_class (u : ℝ → ℝ) : Prop := ∃ P : ℝ → ℝ, ∀ x, HasDerivAt P (u x) x

abbrev IsRealDerivative := p469_l09_class

theorem p469_l09 {u v : ℝ → ℝ} (hu : IsRealDerivative u) (hv : IsRealDerivative v) :
    IsRealDerivative (u + v) ∧ IsRealDerivative (u - v) := by
  obtain ⟨P, hP⟩ := hu
  obtain ⟨Q, hQ⟩ := hv
  exact ⟨⟨P + Q, fun x => (hP x).add (hQ x)⟩, ⟨P - Q, fun x => (hP x).sub (hQ x)⟩⟩

abbrev DerivativesClosedUnderAdditionAndSubtraction := @p469_l09

def p469_l12 (x : ℝ) := x ^ 2 * sin (1 / x ^ 3)

abbrev DarbouxF := p469_l12

def p469_l14 (x : ℝ) := x ^ 2 * cos (1 / x ^ 3)

abbrev DarbouxG := p469_l14

private theorem sineSlope {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt DarbouxF (2 * x * sin (1 / x ^ 3) - 3 * cos (1 / x ^ 3) / x ^ 2) x := by
  have hp := (hasDerivAt_id' x).fun_pow 2
  have hq := (hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).fun_pow 3)
    (pow_ne_zero 3 hx)
  refine (hp.fun_mul hq.sin).congr_deriv ?_
  norm_num
  field_simp
  <;> ring

private theorem cosineSlope {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt DarbouxG (2 * x * cos (1 / x ^ 3) + 3 * sin (1 / x ^ 3) / x ^ 2) x := by
  have hp := (hasDerivAt_id' x).fun_pow 2
  have hq := (hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).fun_pow 3)
    (pow_ne_zero 3 hx)
  refine (hp.fun_mul hq.cos).congr_deriv ?_
  norm_num
  field_simp
  <;> ring

theorem exercise_7_9_3_a : DarbouxF 0 = 0 ∧ DarbouxG 0 = 0 ∧
    Differentiable ℝ DarbouxF ∧ Differentiable ℝ DarbouxG := by
  have hf := example_7_5 (f := DarbouxF) (Eventually.of_forall fun x => by
    change |x ^ 2 * sin (1 / x ^ 3)| ≤ x ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (sq_nonneg x) (abs_sin_le_one _))
  have hg := example_7_5 (f := DarbouxG) (Eventually.of_forall fun x => by
    change |x ^ 2 * cos (1 / x ^ 3)| ≤ x ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (sq_nonneg x) (abs_cos_le_one _))
  refine ⟨hf.1, hg.1, ?_, ?_⟩
  · intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact hf.2.differentiableAt
    exact (sineSlope hx).differentiableAt
  · intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact hg.2.differentiableAt
    exact (cosineSlope hx).differentiableAt

abbrev CubicPhasePairDifferentiableEverywhere := exercise_7_9_3_a

private def commonPart (x : ℝ) := 2 * (x ^ 3 * sin (1 / x ^ 3)) * cos (1 / x ^ 3)

private theorem productsAway {x : ℝ} (hx : x ≠ 0) :
    DarbouxF x * deriv DarbouxG x = commonPart x + 3 * sin (1 / x ^ 3) ^ 2 ∧
    DarbouxG x * deriv DarbouxF x = commonPart x - 3 * cos (1 / x ^ 3) ^ 2 := by
  rw [(cosineSlope hx).deriv, (sineSlope hx).deriv]
  unfold DarbouxF DarbouxG p469_l12 p469_l14 commonPart
  constructor <;> field_simp <;> ring

private theorem commonBound {x : ℝ} (hx : x ≠ 0) : |commonPart x| ≤ 2 := by
  have hs : |x ^ 3 * sin (1 / x ^ 3)| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ |x ^ 3| * |1 / x ^ 3| := mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)
      _ = 1 := by rw [← abs_mul, mul_one_div_cancel (pow_ne_zero 3 hx), abs_one]
  unfold commonPart
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2 * |x ^ 3 * sin (1 / x ^ 3)| :=
      mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    _ ≤ 2 := mul_le_of_le_one_right (by norm_num) hs

theorem exercise_7_9_3_b :
    Chapter04.GloballyBoundedOn (fun x => DarbouxF x * deriv DarbouxG x) univ ∧
    Chapter04.GloballyBoundedOn (fun x => DarbouxG x * deriv DarbouxF x) univ := by
  have bounds (x : ℝ) : |DarbouxF x * deriv DarbouxG x| ≤ 5 ∧
      |DarbouxG x * deriv DarbouxF x| ≤ 5 := by
    rcases eq_or_ne x 0 with rfl | hx
    · norm_num [exercise_7_9_3_a.1, exercise_7_9_3_a.2.1]
    obtain ⟨h₁, h₂⟩ := productsAway hx
    obtain ⟨hl, hu⟩ := abs_le.mp (commonBound hx)
    rw [h₁, h₂, abs_le, abs_le]
    have ht := sin_sq_add_cos_sq (1 / x ^ 3)
    constructor <;> constructor <;>
      linarith [sq_nonneg (sin (1 / x ^ 3)), sq_nonneg (cos (1 / x ^ 3))]
  exact ⟨⟨5, fun x _ => (bounds x).1⟩, ⟨5, fun x _ => (bounds x).2⟩⟩

abbrev CrossProductsAreGloballyBounded := exercise_7_9_3_b

theorem exercise_7_9_3_c (x : ℝ) :
    DarbouxF x * deriv DarbouxG x - deriv DarbouxF x * DarbouxG x =
      if x = 0 then 0 else 3 := by
  split_ifs with hx
  · subst x
    simp [exercise_7_9_3_a.1, exercise_7_9_3_a.2.1]
  obtain ⟨h₁, h₂⟩ := productsAway hx
  rw [mul_comm (deriv DarbouxF x), h₁, h₂]
  linarith [sin_sq_add_cos_sq (1 / x ^ 3)]

abbrev CrossProductDifferenceIsThreeExceptAtZero := exercise_7_9_3_c

theorem note_204 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    (IsRealDerivative (fun x => f x * deriv g x) ↔ IsRealDerivative (fun x => g x * deriv f x)) ∧
    (IsRealDerivative (fun x => f x * deriv g x) →
      IsRealDerivative (fun x => f x * deriv g x - deriv f x * g x)) := by
  have he : IsRealDerivative (fun x => f x * deriv g x) ↔
      IsRealDerivative (fun x => g x * deriv f x) := by
    constructor <;> rintro ⟨P, hP⟩ <;> refine ⟨f * g - P, fun x => ?_⟩ <;>
      refine (((hf x).hasDerivAt.mul (hg x).hasDerivAt).sub (hP x)).congr_deriv ?_ <;> ring
  refine ⟨he, fun hu => ?_⟩
  obtain ⟨Q, hQ⟩ := (p469_l09 hu (he.mp hu)).2
  exact ⟨Q, fun x => (hQ x).congr_deriv (by simp only [Pi.sub_apply, mul_comm (g x)])⟩

abbrev ProductRulePairsTheCrossProducts := @note_204

theorem exercise_7_9_3_d :
    ¬ IsRealDerivative (fun x => DarbouxF x * deriv DarbouxG x) ∧
    ¬ IsRealDerivative (fun x => DarbouxG x * deriv DarbouxF x) := by
  obtain ⟨_, _, hf, hg⟩ := exercise_7_9_3_a
  obtain ⟨he, hd⟩ := note_204 hf hg
  have hn : ¬ IsRealDerivative (fun x => DarbouxF x * deriv DarbouxG x) := by
    intro h
    obtain ⟨P, hP⟩ := hd h
    let D : ℝ → ℝ := fun x => if x = 0 then 0 else 3
    have hp : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt P (D x) univ x :=
      fun x _ => ((hP x).congr_deriv (exercise_7_9_3_c x)).hasDerivWithinAt
    have hlevel : (1 : ℝ) ∈ uIoo (D 0) (D 1) :=
      Ioo_subset_uIoo (by norm_num [D])
    obtain ⟨c, hc, heq⟩ := theorem_7_31 ordConnected_univ hp (mem_univ 0) (mem_univ 1)
      zero_lt_one hlevel
    norm_num [D, hc.1.ne'] at heq
  exact ⟨hn, fun h => hn (he.mpr h)⟩

abbrev NeitherCrossProductIsADerivative := exercise_7_9_3_d

theorem p469_l26 : ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧
    ¬ IsRealDerivative (fun x => f x * deriv g x) :=
  ⟨DarbouxF, DarbouxG, exercise_7_9_3_a.2.2.1, exercise_7_9_3_a.2.2.2, exercise_7_9_3_d.1⟩

abbrev DifferentiableMultiplierCanDestroyPrimitives := p469_l26

theorem note_205 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : ℝ) :
    f x * deriv g x = deriv (f * g) x - deriv f x * g x := by
  rw [((hf x).hasDerivAt.mul (hg x).hasDerivAt).deriv]
  ring

abbrev RearrangeProductRuleToFindPrimitive := @note_205

theorem exercise_7_9_4 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hc : Continuous (deriv f))
    (hg : Differentiable ℝ g) : IsRealDerivative (fun x => f x * deriv g x) := by
  let u := fun x => deriv f x * g x
  have hu : Continuous u := hc.mul hg.continuous
  refine ⟨fun y => f y * g y - ∫ x in (0 : ℝ)..y, u x, ?_⟩
  intro y
  have hp : HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, u x) (u y) y :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  exact (((hf.mul hg) y).hasDerivAt.sub hp).congr_deriv (note_205 hf hg y).symm

abbrev ContinuouslyDifferentiableMultiplierPreservesPrimitives := @exercise_7_9_4

/-- If both ranges were bounded, the two products would vanish continuously at zero. -/
theorem exercise_7_9_1_d : ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
    (deriv f '' Icc (-1) 1).OrdConnected ∧ ¬ Bornology.IsBounded (deriv f '' Icc (-1) 1) := by
  let S := Icc (-1 : ℝ) 1
  have interval (f : ℝ → ℝ) (hf : Differentiable ℝ f) : (deriv f '' S).OrdConnected :=
    ordConnected_Icc.image_deriv (fun x _ => hf x)
  obtain ⟨hf₀, hg₀, hf, hg⟩ := exercise_7_9_3_a
  by_cases hF : Bornology.IsBounded (deriv DarbouxF '' S)
  · refine ⟨DarbouxG, hg, interval _ hg, ?_⟩
    intro hG
    have near {u : ℝ → ℝ} (h : Bornology.IsBounded (u '' S)) :
        ∃ U ∈ 𝓝 (0 : ℝ), Chapter04.GloballyBoundedOn u U := by
      obtain ⟨M, hM⟩ := h.exists_norm_le
      refine ⟨S, Icc_mem_nhds (by norm_num) zero_lt_one, M, fun x hx => ?_⟩
      simpa only [Real.norm_eq_abs] using hM (u x) (mem_image_of_mem u hx)
    have h₁ := Chapter05.exercise_5_4_25 hf₀ (hf 0).continuousAt (near hG)
    have h₂ := Chapter05.exercise_5_4_25 hg₀ (hg 0).continuousAt (near hF)
    have ht := continuousAt_iff_punctured_nhds.mp (h₁.sub h₂)
    have ht' : Tendsto (fun x => DarbouxF x * deriv DarbouxG x - DarbouxG x * deriv DarbouxF x)
        (𝓝[≠] 0) (𝓝 3) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mul_comm (DarbouxG x), exercise_7_9_3_c, if_neg (show x ≠ 0 from hx)]
    have he := tendsto_nhds_unique ht ht'
    norm_num [hf₀, hg₀] at he
  · exact ⟨DarbouxF, hf, interval _ hf, hF⟩

abbrev UnboundedDerivativeIntervalOnCompactDomain := exercise_7_9_1_d

end
end Bruckner.ElementaryRealAnalysis.Chapter07
