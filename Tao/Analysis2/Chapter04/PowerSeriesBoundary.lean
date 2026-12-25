import Tao.Analysis2.Chapter04.PowerSeriesIntegral
import Tao.Analysis2.Chapter04.HarmonicEndpoints
import Tao.Analysis2.Chapter04.RadiusExamples

/-! Remarks 4.1.8–9 and Exercise 4.1.2 (PDF 81). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Filter Topology Set
open scoped ENNReal

/-- Degree i+1 uses the ith prescribed coefficient. The constant term
can be discarded when testing convergence. -/
def positiveCoefficients (b : ℕ → ℝ) (n : ℕ) := b (n-1)

theorem positiveRadiusOne {b : ℕ → ℝ}
    (roots : Tendsto (fun i => |b i| ^ (((i+1:ℕ):ℝ)⁻¹)) atTop (𝓝 1)) :
    Radius (positiveCoefficients b) = 1 := by
  have limit : Tendsto (coefficientRoots (positiveCoefficients b)) atTop (𝓝 1) := by
    apply roots.congr
    intro i
    rw [coefficientRootAt, positiveCoefficients, Nat.add_sub_cancel]
  rw [Radius, definition_4_1_3, rootUpperLimitOfTendsto limit,
    EReal.real_coe_toENNReal, ENNReal.ofReal_one, inv_one]

theorem positiveEndpoints (b : ℕ → ℝ) :
    (atUnitRadius (positiveCoefficients b) 1 ↔ NumericalSeriesConverges b) ∧
    (atUnitRadius (positiveCoefficients b) (-1) ↔
      NumericalSeriesConverges (fun i => b i * (-1)^(i+1))) := by
  have tail (x : ℝ) : (fun i => terms 0 (positiveCoefficients b) x (1+i)) =
      fun i => b i * x^(i+1) := by
    funext i
    simp [terms, PowerTerm, definition_4_1_1, positiveCoefficients, Nat.add_comm 1 i]
  unfold atUnitRadius
  rw [← convergenceAfterConstant (terms _ _ 1), ← convergenceAfterConstant (terms _ _ (-1)),
    tail, tail]
  simp

/-- For n ≥ 1 compare 1/(n+1)² with the telescoping difference
1/n − 1/(n+1), then restore the first term. -/
lemma reciprocalSquareConvergence : NumericalSeriesConverges (fun i => (harmonicTerm i)^2) := by
  have zero : Tendsto harmonicTerm atTop (𝓝 0) := by
    unfold harmonicTerm
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have telescopes : NumericalSeriesConverges (fun i => harmonicTerm i - harmonicTerm (i+1)) := by
    refine ⟨harmonicTerm 0 - 0, ?_⟩
    apply (zero.const_sub (harmonicTerm 0)).congr'
    filter_upwards with n
    rw [Finset.sum_range_sub']
  apply convergenceFromTail 1
  apply orderedSeriesComparison _ telescopes
  intro i
  rw [abs_of_nonneg (sq_nonneg _), Nat.add_comm 1 i]
  unfold harmonicTerm
  push_cast
  field_simp
  nlinarith

theorem exercise_4_1_2_d :
    ∃ c, Radius c = 1 ∧ atUnitRadius c 1 ∧ atUnitRadius c (-1) := by
  let b (i : ℕ) := (harmonicTerm i)^2
  refine ⟨positiveCoefficients b, positiveRadiusOne ?_,
    (positiveEndpoints b).1.mpr reciprocalSquareConvergence, (positiveEndpoints b).2.mpr ?_⟩
  · have limit := harmonicRootLimit.mul harmonicRootLimit
    rw [one_mul] at limit
    apply limit.congr
    intro i
    unfold b
    rw [coefficientRootAt, harmonicTerm, pow_two, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  · apply orderedSeriesComparison _ reciprocalSquareConvergence
    intro i
    simp [b, abs_mul, abs_pow]

abbrev BothEndpointsConverge := exercise_4_1_2_d

theorem exercise_4_1_2_e :
    ∃ c, Radius c = 1 ∧ (∀ x ∈ Chapter03.openSegment, atUnitRadius c x) ∧
      ¬ ∃ f, UniformSeries (fun n (x : Chapter03.openSegment) => indexedPowers 0 c n x) f := by
  refine ⟨fun _ => 1,constantUnitRadius,fun x hx => (constantConverges x).mpr (abs_lt.mpr hx),?_⟩
  rintro ⟨f,h⟩
  obtain ⟨N,_,hb⟩ := h (1/4) (by norm_num)
  obtain ⟨x,hx,hp⟩ := largePowerNearOne (N+1)
  let t : Chapter03.openSegment := ⟨x,by linarith [hx.1],hx.2⟩
  let F (n : ℕ) (y : Chapter03.openSegment) := indexedPowers 0 (fun _ => 1) n y
  have h₁ : |FunctionSum F (N+1) t - f t| < 1/4 := hb (N+1) (by omega) t
  have h₂ : |FunctionSum F (N+2) t - f t| < 1/4 := hb (N+2) (by omega) t
  have he : F (N+2) t = x^(N+1) := by simp [F,t,indexedPowers,PowerTerm,definition_4_1_1]
  rw [functionSumSucc] at h₂
  dsimp only at h₂
  rw [he] at h₂
  linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]

abbrev PointwiseOnlyOnOpenInterval := exercise_4_1_2_e

theorem remark_4_1_8 :
    ∀ p q : Prop, ∃ c, Radius c = 1 ∧ (atUnitRadius c 1 ↔ p) ∧ (atUnitRadius c (-1) ↔ q) := by
  intro p q
  by_cases hp : p <;> by_cases hq : q
  · simpa [hp,hq] using exercise_4_1_2_d
  · simpa [hp,hq] using exercise_4_1_2_c
  · simpa [hp,hq] using exercise_4_1_2_b
  · simpa [hp,hq] using exercise_4_1_2_a

abbrev IndependentEndpointBehavior := remark_4_1_8

theorem remark_4_1_9 :
    ∃ c, Radius c = 1 ∧ (∀ y z, y ≤ z → Icc y z ⊆ Chapter03.openSegment →
        SeriesOnInterval y z (indexedPowers 0 c) (PowerSeriesSum 0 c)) ∧
      ¬ ∃ f, UniformSeries (fun n (x : Chapter03.openSegment) => indexedPowers 0 c n x) f := by
  obtain ⟨c,hc,_,h⟩ := exercise_4_1_2_e
  refine ⟨c,hc,fun y z hyz hs => uniformOnClosedSubinterval hyz ?_,h⟩
  intro x hx
  change ENNReal.ofReal |x-0| < Radius c
  rw [hc,sub_zero,← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (abs_lt.mpr (hs hx))

abbrev UniformOnEveryClosedSubintervalOnly := remark_4_1_9

end

end Tao.Analysis2.Chapter04
