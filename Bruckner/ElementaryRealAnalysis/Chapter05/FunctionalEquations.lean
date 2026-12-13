import Bruckner.ElementaryRealAnalysis.Chapter01.Density
import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.UrysohnsLemma

/-! §5.10. Functional equations, and continuous separation of two sets. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set

variable {f : ℝ → ℝ}

theorem note_142 (h : ∀ x y, f (x + y) = f x + f y) :
    f 0 = 0 ∧ ∀ x y, f (x - y) = f x - f y := by
  constructor
  · have h₀ := h 0 0
    rw [zero_add] at h₀
    exact add_left_cancel (h₀.symm.trans (add_zero (f 0)).symm)
  · intro x y
    rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]

abbrev AdditiveEquationAtZeroAndDifferences := @note_142

private def additiveMap (h : ∀ x y, f (x + y) = f x + f y) : ℝ →+ ℝ where
  toFun := f
  map_zero' := (note_142 h).1
  map_add' := h

theorem exercise_5_10_1 (h : ∀ x y, f (x + y) = f x + f y) (hc : ContinuousAt f 0) :
    Continuous f := by
  exact continuous_of_continuousAt_zero (additiveMap h) hc

abbrev AdditiveContinuityPropagatesFromZero := @exercise_5_10_1

theorem note_143 (h : ∀ x y, f (x + y) = f x + f y) (q : ℚ) :
    f q = (q : ℝ) * f 1 := by
  simpa only [additiveMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, mul_one] using map_ratCast_smul (additiveMap h) ℝ ℝ q 1

abbrev AdditiveEquationOnRationals := @note_143

theorem exercise_5_10_2 (h : ∀ x y, f (x + y) = f x + f y) (hc : ContinuousAt f 0) :
    ∃ c : ℝ, ∀ x, f x = c * x := by
  have he : f = fun x => f 1 * x := by
    refine Continuous.ext_on Chapter01.theorem_1_15 (exercise_5_10_1 h hc)
      (continuous_const.mul continuous_id) ?_
    rintro _ ⟨q, rfl⟩
    exact (note_143 h q).trans (mul_comm _ _)
  exact ⟨f 1, fun x => congrFun he x⟩

abbrev ContinuousAdditiveFunctionsAreLinear := @exercise_5_10_2

theorem note_144 (h : ∀ x y, f (x + y) = f x * f y) :
    (∀ x, f x = 0) ∨
      (f 0 = 1 ∧ (∀ y, f y ≠ 0) ∧ ∀ x y, f (x - y) = f x / f y) := by
  by_cases hz : ∀ x, f x = 0
  · exact Or.inl hz
  obtain ⟨a, ha⟩ := not_forall.mp hz
  have h₀ : f 0 = 1 := by
    apply mul_left_cancel₀ ha
    rw [← h, add_zero, mul_one]
  have hn (y : ℝ) : f y ≠ 0 := by
    intro hy
    have he := h y (-y)
    rw [add_neg_cancel, h₀, hy, zero_mul] at he
    exact one_ne_zero he
  refine Or.inr ⟨h₀, hn, fun x y => (eq_div_iff (hn y)).mpr ?_⟩
  rw [← h, sub_add_cancel]

abbrev ExponentialEquationZeroOrNowhereZero := @note_144

theorem exercise_5_10_3 (h : ∀ x y, f (x + y) = f x * f y) (hc : ContinuousAt f 0) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hz : ContinuousAt f (x - x) := by simpa only [sub_self] using hc
  have he : f = fun y => f (y - x) * f x := by
    funext y
    rw [← h, sub_add_cancel]
  have hsub : ContinuousAt (fun y : ℝ => y - x) x := continuousAt_id.sub continuousAt_const
  have ht : ContinuousAt (fun y => f (y - x) * f x) x :=
    (hz.comp (f := fun y : ℝ => y - x) hsub).mul continuousAt_const
  rw [he]
  exact ht

abbrev ExponentialContinuityPropagatesFromZero := @exercise_5_10_3

theorem exercise_5_10_5 (A B : Set ℝ) :
    (∃ g : ℝ → ℝ, Continuous g ∧ EqOn g 0 A ∧ EqOn g 1 B) ↔
      Disjoint (closure A) (closure B) := by
  constructor
  · rintro ⟨g, hg, ha, hb⟩
    apply disjoint_left.mpr
    intro x hx hy
    have h₀ : g x = 0 := ha.closure hg continuous_const hx
    have h₁ : g x = 1 := hb.closure hg continuous_const hy
    exact zero_ne_one (h₀.symm.trans h₁)
  · intro hd
    obtain ⟨g, ha, hb, _⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure hd
    exact ⟨g, g.continuous, ha.mono subset_closure, hb.mono subset_closure⟩

abbrev ContinuousSeparationIffDisjointClosures := exercise_5_10_5

end Bruckner.ElementaryRealAnalysis.Chapter05
