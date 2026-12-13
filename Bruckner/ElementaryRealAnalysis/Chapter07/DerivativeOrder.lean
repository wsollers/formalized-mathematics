import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Bruckner.ElementaryRealAnalysis.Chapter05.FunctionalEquations
import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue

/-! §7.2.1, Exercises 7.2.12–15 and Notes 164–167. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

theorem exercise_7_2_12_a {E : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ} (hx : x₀ ∈ interior E)
    (hf : (∃ d : ℝ, HasDerivWithinAt f d E x₀ ∧ 0 < d) ∨
      Tendsto (fun x => (f x - f x₀) / (x - x₀)) (𝓝[≠] x₀) atTop) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (x₀ - δ) (x₀ + δ) ⊆ E ∧
      ∀ x y : ℝ, x₀ - δ < x → x < x₀ → x₀ < y → y < x₀ + δ →
        f x < f x₀ ∧ f x₀ < f y := by
  have hE := mem_interior_iff_mem_nhds.mp hx
  have hq : ∀ᶠ x in 𝓝[≠] x₀, 0 < (f x - f x₀) / (x - x₀) := by
    rcases hf with ⟨d, h, hd⟩ | h
    · exact ((Chapter05.p287_l14 f x₀ d).mp (h.hasDerivAt hE)).eventually (lt_mem_nhds hd)
    · exact h.eventually (eventually_gt_atTop 0)
  let S := {x : ℝ | x ≠ x₀ → 0 < (f x - f x₀) / (x - x₀)}
  have hS : S ∈ 𝓝 x₀ := eventually_nhdsWithin_iff.mp hq
  obtain ⟨δ, hδ, hsub⟩ := (Chapter04.definition_4_1 (E ∩ S) x₀).mp
    (mem_interior_iff_mem_nhds.mpr (inter_mem hE hS))
  refine ⟨δ, hδ, hsub.trans inter_subset_left, ?_⟩
  intro x y hl hx₀ hy₀ hr
  have hx' : x ∈ S := (hsub ⟨hl, hx₀.trans (lt_add_of_pos_right _ hδ)⟩).2
  have hy' : y ∈ S := (hsub ⟨(sub_lt_self _ hδ).trans hy₀, hr⟩).2
  constructor
  · have h := (lt_div_iff_of_neg (sub_neg.mpr hx₀)).mp (hx' hx₀.ne)
    rw [zero_mul] at h
    exact sub_neg.mp h
  · exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hy₀)).mp (hy' hy₀.ne'))

abbrev PositiveDerivativeOrdersValuesAcrossCenter := @exercise_7_2_12_a

theorem note_164 :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ HasDerivAt f 1 0 ∧
      ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ StrictMonoOn f I := by
  classical
  let f := fun x : ℝ => if Irrational x then x else x + x ^ 2
  refine ⟨f, by simp [f], ?_, ?_⟩
  · have he : ∀ᶠ x in 𝓝 (0 : ℝ), |f x - x| ≤ x ^ 2 := by
      refine Eventually.of_forall fun x => ?_
      by_cases hx : Irrational x
      · simpa only [f, if_pos hx, sub_self, abs_zero] using sq_nonneg x
      · simp [f, hx, abs_of_nonneg (sq_nonneg x)]
    have hd := (example_7_5 (f := fun x => f x - x) he).2
    simpa only [sub_add_cancel, zero_add] using hd.fun_add (hasDerivAt_id' (0 : ℝ))
  · intro I hI hN hm
    obtain ⟨a, ha, b, hb, hab⟩ := hN.exists_lt
    obtain ⟨r, har, hrb, hr⟩ : ∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b ∧ (r : ℝ) ≠ 0 := by
      obtain ⟨q, haq, hqb⟩ := Chapter01.p042_l09 a b hab
      by_cases hq : (q : ℝ) = 0
      · obtain ⟨r, hqr, hrb⟩ := Chapter01.p042_l09 q b hqb
        exact ⟨r, haq.trans hqr, hrb, (hq ▸ hqr : (0 : ℝ) < r).ne'⟩
      · exact ⟨q, haq, hqb, hq⟩
    obtain ⟨y, hy, hry, hy'⟩ := exists_irrational_btwn
      (lt_min hrb (lt_add_of_pos_right _ (sq_pos_iff.mpr hr)))
    obtain ⟨hyb, hyf⟩ := lt_min_iff.mp hy'
    have hr' : ¬ Irrational (r : ℝ) := fun h => h ⟨r, rfl⟩
    have hlt := hm (hI.out ha hb ⟨har.le, hrb.le⟩)
      (hI.out ha hb ⟨(har.trans hry).le, hyb.le⟩) hry
    simp only [f, if_neg hr', if_pos hy] at hlt
    exact hlt.not_ge hyf.le

abbrev UnitSlopeAtZeroButIncreasingOnNoInterval := note_164

theorem exercise_7_2_12_b :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ HasDerivAt f 1 0 ∧
      ∀ δ : ℝ, 0 < δ → ¬ StrictMonoOn f (Ioo (-δ) δ) := by
  obtain ⟨f, h₀, hf, hbad⟩ := note_164
  exact ⟨f, h₀, hf, fun δ hδ =>
    hbad _ ordConnected_Ioo (Ioo_infinite (neg_lt_self hδ)).nontrivial⟩

abbrev PositiveDerivativeDoesNotImplyLocalIncrease := exercise_7_2_12_b

/-- Nontriviality keeps the relative punctured limit meaningful, including at endpoints. -/
theorem exercise_7_2_13_a {I : Set ℝ} {f : ℝ → ℝ} {x d : ℝ}
    (hI : I.OrdConnected) (hN : I.Nontrivial) (hm : StrictMonoOn f I)
    (hx : x ∈ I) (hd : HasDerivWithinAt f d I x) : 0 ≤ d := by
  exact hd.nonneg_of_monotoneOn (hI.isPreconnected.preperfect_of_nontrivial hN x hx)
    hm.monotoneOn

abbrev IncreasingIntervalDerivativeIsNonnegative := @exercise_7_2_13_a

theorem exercise_7_2_13_b :
    StrictMono (fun x : ℝ => x ^ 3) ∧
    (∀ x : ℝ, HasDerivAt (fun y => y ^ 3) (3 * x ^ 2) x ∧ (0 < 3 * x ^ 2 ↔ x ≠ 0)) ∧
    HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
  have hc (x : ℝ) : HasDerivAt (fun y => y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  refine ⟨(show Odd (3 : ℕ) from ⟨1, rfl⟩).strictMono_pow, fun x => ⟨hc x, ?_⟩,
    by simpa using hc 0⟩
  rw [mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 3), sq_pos_iff]

abbrev IncreasingCubicHasOneStationaryPoint := exercise_7_2_13_b

/-- The improvement requested in Note 165: prescribe the entire finite zero set.
Cubing after translating the value at `a` to zero adds just that stationary point. -/
theorem note_165 (S : Finset ℝ) :
    ∃ p : Polynomial ℝ, StrictMono (fun x => p.eval x) ∧
      ∀ x : ℝ, ∃ d : ℝ, HasDerivAt (fun y => p.eval y) d x ∧ (d = 0 ↔ x ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Polynomial.X, ?_, fun x => ⟨1, ?_, by simp⟩⟩
    · intro x y hxy
      simpa only [Polynomial.eval_X] using hxy
    · simpa only [Polynomial.eval_X] using hasDerivAt_id' x
  | @insert a S _ ih =>
    obtain ⟨p, hm, hp⟩ := ih
    refine ⟨(p - Polynomial.C (p.eval a)) ^ 3, ?_, ?_⟩
    · intro x y hxy
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C]
      exact exercise_7_2_13_b.1 (sub_lt_sub_right (hm hxy) _)
    · intro x
      obtain ⟨d, hd, hd₀⟩ := hp x
      refine ⟨3 * (p.eval x - p.eval a) ^ 2 * d, ?_, ?_⟩
      · simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C]
        simpa using (hd.sub_const (p.eval a)).fun_pow 3
      · have he : p.eval x = p.eval a ↔ x = a := hm.injective.eq_iff
        simp [mul_eq_zero, sub_eq_zero, he, hd₀]

abbrev IncreasingPolynomialWithPrescribedStationaryPoints := note_165

theorem exercise_7_2_14_a {f g : ℝ → ℝ} {a b x₀ d e : ℝ} (hx : x₀ ∈ Ioo a b)
    (he : f x₀ = g x₀) (hle : ∀ x ∈ Ioo a b, f x ≤ g x)
    (hf : HasDerivAt f d x₀) (hg : HasDerivAt g e x₀) : d = e := by
  have hm : IsLocalMax (f - g) x₀ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x hx'
    change f x - g x ≤ f x₀ - g x₀
    rw [he, sub_self]
    exact sub_nonpos.mpr (hle x hx')
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hf.sub hg))

abbrev OrderedDifferentiableFunctionsHaveEqualContactSlopes := @exercise_7_2_14_a

theorem note_166 {f : ℝ → ℝ}
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), -(x ^ 2) ≤ f x ∧ f x ≤ x ^ 2) :
    HasDerivAt f 0 0 := by
  exact (example_7_5 (f := f) (h.mono fun _ hx => abs_le.mpr hx)).2

abbrev TwoQuadraticBoundsForceDerivativeExistence := @note_166

theorem exercise_7_2_14_b :
    (∀ f : ℝ → ℝ, (∀ᶠ x in 𝓝 (0 : ℝ), -(x ^ 2) ≤ f x ∧ f x ≤ x ^ 2) →
      HasDerivAt f 0 0) ∧
    ∃ f : ℝ → ℝ, f 0 = (0 : ℝ) ^ 2 ∧ (∀ x, f x ≤ x ^ 2) ∧
      HasDerivAt (fun x : ℝ => x ^ 2) 0 0 ∧ ¬ DifferentiableAt ℝ f 0 := by
  refine ⟨fun f => note_166 (f := f), fun x => -|x|, by simp, fun x =>
    (neg_nonpos.mpr (abs_nonneg x)).trans (sq_nonneg x), ?_, ?_⟩
  · simpa using (example_7_2 0).2
  · intro h
    exact example_7_4.2.2 (by simpa only [neg_neg] using h.fun_neg)

abbrev UpperContactAloneDoesNotForceDifferentiability := exercise_7_2_14_b

abbrev note_167 := @Chapter05.exercise_5_10_3

abbrev ExponentialEquationTranslationHint := @note_167

theorem exercise_7_2_15 {f : ℝ → ℝ} (h : ∀ x y, f (x + y) = f x * f y)
    (h₀ : HasDerivAt f 1 0) : Continuous f ∧ ∀ x : ℝ, HasDerivAt f (f x) x := by
  refine ⟨@note_167 f h h₀.continuousAt, fun x => ?_⟩
  have hd : HasDerivAt f 1 (x - x) := by simpa only [sub_self] using h₀
  have ht := (HasDerivAt.comp_sub_const x x hd).mul_const (f x)
  simpa only [← h, sub_add_cancel, one_mul] using ht

abbrev ExponentialEquationWithUnitSlopeIsItsOwnDerivative := @exercise_7_2_15

end Bruckner.ElementaryRealAnalysis.Chapter07
