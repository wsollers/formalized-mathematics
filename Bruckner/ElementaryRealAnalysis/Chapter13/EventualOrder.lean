import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Algebra

/-! Exercise 13.1.7. Strict eventual comparison works on polynomials
but identifies too little of a continuous function to give trichotomy. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Polynomial

abbrev p818_l28 (f g : ℝ → ℝ) := ∀ᶠ x in atTop, f x < g x

abbrev TailStrictlyBelow := p818_l28

theorem p818_l28_cutoff (f g : ℝ → ℝ) :
    TailStrictlyBelow f g ↔ ∃ n : ℕ, 0 < n ∧ ∀ x : ℝ, n ≤ x → f x < g x := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := eventually_atTop.mp h
    obtain ⟨n, hn⟩ := exists_nat_gt (max b 0)
    exact ⟨n, by exact_mod_cast (lt_of_le_of_lt (le_max_right b 0) hn),
      fun x hx => hb x ((le_max_left _ _).trans (hn.le.trans hx))⟩
  · rintro ⟨n, _, hn⟩
    exact eventually_atTop.mpr ⟨n, hn⟩

abbrev EventualComparisonHasAPositiveIntegerCutoff := p818_l28_cutoff

theorem exercise_13_1_7_laws (f g h : ℝ → ℝ) :
    ¬ TailStrictlyBelow f f ∧
    (TailStrictlyBelow f g → ¬ TailStrictlyBelow g f) ∧
    (TailStrictlyBelow f g → TailStrictlyBelow g h → TailStrictlyBelow f h) ∧
    (TailStrictlyBelow f g → TailStrictlyBelow (f + h) (g + h)) ∧
    (TailStrictlyBelow f g → TailStrictlyBelow 0 h → TailStrictlyBelow (f * h) (g * h)) := by
  refine ⟨fun he => ?_, fun hfg hgf => ?_, fun hfg hgh => ?_, fun hfg => ?_, fun hfg hh => ?_⟩
  · obtain ⟨x, hx⟩ := Filter.Eventually.exists he
    exact (lt_irrefl _ hx)
  · obtain ⟨x, hx, hy⟩ := (Filter.Eventually.and hfg hgf).exists
    exact lt_asymm hx hy
  · filter_upwards [hfg, hgh] with x hx hy using hx.trans hy
  · filter_upwards [hfg] with x hx using (add_lt_add_iff_right (h x)).mpr hx
  · filter_upwards [hfg, hh] with x hx hy using mul_lt_mul_of_pos_right hx hy

abbrev TailOrderIsStrictTransitiveAndCompatibleWithArithmetic := exercise_13_1_7_laws

private theorem eventualSign {p : ℝ[X]} (hp : p ≠ 0) :
    (∀ᶠ x in atTop, 0 < p.eval x) ∨ (∀ᶠ x in atTop, p.eval x < 0) := by
  by_cases hd : 0 < p.degree
  · rcases le_total 0 p.leadingCoeff with h | h
    · exact Or.inl ((p.tendsto_atTop_of_leadingCoeff_nonneg hd h).eventually (eventually_gt_atTop 0))
    · exact Or.inr ((p.tendsto_atBot_of_leadingCoeff_nonpos hd h).eventually (eventually_lt_atBot 0))
  · have he := eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hc : p.coeff 0 ≠ 0 := fun h => hp (he.trans (by rw [h, map_zero]))
    rcases lt_or_gt_of_ne hc with h | h
    · exact Or.inr (Eventually.of_forall fun x => by
        calc
          _ = (C (p.coeff 0)).eval x := congrArg (eval x) he
          _ < _ := by simpa using h)
    · exact Or.inl (Eventually.of_forall fun x => by
        calc
          _ < (C (p.coeff 0)).eval x := by simpa using h
          _ = _ := congrArg (eval x) he.symm)

theorem exercise_13_1_7 (p q : ℝ[X]) :
    p = q ∨ TailStrictlyBelow (fun x => p.eval x) (fun x => q.eval x) ∨
      TailStrictlyBelow (fun x => q.eval x) (fun x => p.eval x) := by
  by_cases h : p = q
  · exact Or.inl h
  · right
    simpa only [eval_sub, sub_pos, sub_neg, TailStrictlyBelow, p818_l28] using
      eventualSign (sub_ne_zero.mpr (Ne.symm h))

abbrev RealPolynomialsAreTotallyOrderedByEventualStrictComparison := exercise_13_1_7

theorem exercise_13_1_7_arithmetic (p q r : ℝ[X])
    (hpq : TailStrictlyBelow (fun x => p.eval x) (fun x => q.eval x)) :
    TailStrictlyBelow (fun x => (p + r).eval x) (fun x => (q + r).eval x) ∧
    (TailStrictlyBelow 0 (fun x => r.eval x) →
      TailStrictlyBelow (fun x => (p * r).eval x) (fun x => (q * r).eval x)) := by
  constructor
  · filter_upwards [hpq] with x hx
    rw [eval_add, eval_add]
    exact (add_lt_add_iff_right _).mpr hx
  · intro hr
    filter_upwards [hpq, hr] with x hx hy
    rw [eval_mul, eval_mul]
    exact mul_lt_mul_of_pos_right hx hy

abbrev PolynomialTailComparisonRespectsRingOperations := exercise_13_1_7_arithmetic

theorem exercise_13_1_7_continuous :
    ∃ f g : C(ℝ, ℝ), f ≠ g ∧ ¬ TailStrictlyBelow f g ∧ ¬ TailStrictlyBelow g f := by
  let f : C(ℝ, ℝ) := ⟨fun x => min x 0, continuous_id.min continuous_const⟩
  have he : ∀ᶠ x : ℝ in atTop, f x = (0 : C(ℝ, ℝ)) x :=
    (eventually_ge_atTop 0).mono fun x hx => min_eq_right hx
  refine ⟨f, 0, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hx := DFunLike.congr_fun h (-1)
    norm_num [f] at hx
  · obtain ⟨x, hx, hy⟩ := (he.and h).exists
    exact hy.ne hx
  · obtain ⟨x, hx, hy⟩ := (he.and h).exists
    exact hy.ne hx.symm

abbrev DistinctContinuousFunctionsMayAgreeOnATail := exercise_13_1_7_continuous

end Bruckner.ElementaryRealAnalysis.Chapter13
