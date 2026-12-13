import Bruckner.ElementaryRealAnalysis.Chapter07.ChainRule
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! §7.3.2. Exercises 7.3.12–15. The extended slope proof does not use the
chain rule itself. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology Real

noncomputable section

variable {f g : ℝ → ℝ} {x a b : ℝ}

theorem note_174 :
    let f : ℝ → ℝ := fun t => t ^ 2 * Real.sin t⁻¹
    f 0 = 0 ∧ HasDerivAt f 0 0 ∧ (0 : ℝ) ∈ derivedSet {t | f t = 0} := by
  intro f
  have h0 : f 0 = 0 := by simp [f]
  refine ⟨h0, chainQuadraticBoundAtZero h0 ?_, (Chapter05.p292_l04 _ _).mpr ?_⟩
  · intro y
    change |y ^ 2 * Real.sin y⁻¹| ≤ y ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact mul_le_of_le_one_right (sq_nonneg y) (Real.abs_sin_le_one _)
  · let u : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ) * π)⁻¹
    refine ⟨u, ?_, ?_, ?_⟩
    · intro n
      change f (u n) = 0
      simp only [f, u, inv_inv, Real.sin_nat_mul_pi, mul_zero]
    · intro n
      dsimp [u]
      positivity
    · have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * π) atTop atTop :=
        (tendsto_mul_const_atTop_of_pos Real.pi_pos).mpr
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact tendsto_inv_atTop_zero.comp ht

abbrev OscillatingQuadraticHasAccumulatingZeros := note_174

/-- The identity outer function has derivative one. Its unpatched quotient
after substitution is undefined at accumulating points; even Mathlib's
totalized division gives the wrong outer limit there. -/
theorem exercise_7_3_12 :
    let f : ℝ → ℝ := fun t => t ^ 2 * Real.sin t⁻¹
    let g : ℝ → ℝ := id
    HasDerivAt f 0 0 ∧ HasDerivAt g 1 (f 0) ∧ HasDerivAt (g ∘ f) 0 0 ∧
      (∀ U ∈ 𝓝 (0 : ℝ), ∃ t ∈ U, t ≠ 0 ∧ f t - f 0 = 0) ∧
      ¬ Tendsto (fun t => (g (f t) - g (f 0)) / (f t - f 0)) (𝓝[≠] 0) (𝓝 1) := by
  intro f g
  obtain ⟨h0, hd, hc⟩ := note_174
  obtain ⟨u, hu, hn, ht⟩ := (Chapter05.p292_l04 _ _).mp hc
  have he (n : ℕ) : f (u n) - f 0 = 0 :=
    sub_eq_zero.mpr ((show f (u n) = 0 from hu n).trans h0.symm)
  refine ⟨hd, hasDerivAt_id _, hd, ?_, ?_⟩
  · intro U hU
    obtain ⟨n, h⟩ := (ht.eventually_mem hU).exists
    exact ⟨u n, h, hn n, he n⟩
  · intro h
    have hp : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hn⟩
    apply one_ne_zero (α := ℝ)
    apply tendsto_nhds_unique (h.comp hp)
    apply tendsto_nhds_of_eventually_eq
    exact Eventually.of_forall fun n => by simp only [Function.comp_apply, he n, div_zero]

abbrev AccumulatingZerosBlockNaiveCancellation := exercise_7_3_12

theorem exercise_7_3_13 (hf : HasDerivAt f a x) (hg : HasDerivAt g b (f x)) :
    |deriv (g ∘ f) x| = |b| * |a| ∧
    (0 < deriv (g ∘ f) x ↔ 0 < b ∧ 0 < a ∨ b < 0 ∧ a < 0) ∧
    (deriv (g ∘ f) x < 0 ↔ 0 < b ∧ a < 0 ∨ b < 0 ∧ 0 < a) ∧
    (deriv (g ∘ f) x = 0 ↔ b = 0 ∨ a = 0) := by
  rw [(hg.comp x hf).deriv]
  exact ⟨abs_mul _ _, mul_pos_iff, mul_neg_iff, mul_eq_zero⟩

abbrev SignedMagnificationTracksOrientation := @exercise_7_3_13

abbrev p437_l27 (g : ℝ → ℝ) (u : ℝ) := dslope g u
abbrev ExtendedOuterQuotient := p437_l27

theorem p437_l29 (g : ℝ → ℝ) (u v : ℝ) :
    p437_l27 g u v = if v ≠ u then (g v - g u) / (v - u) else deriv g u := by
  by_cases h : v = u
  · subst v
    simp [p437_l27]
  · rw [if_pos h, p437_l27, dslope_of_ne g h, slope_def_field]

abbrev ExtendedOuterQuotientCases := p437_l29

theorem exercise_7_3_14_a {u : ℝ} (hg : HasDerivAt g b u) :
    ContinuousAt (p437_l27 g u) u ∧ p437_l27 g u u = b :=
  ⟨continuousAt_dslope_same.mpr hg.differentiableAt, (dslope_same g u).trans hg.deriv⟩

abbrev ExtendedOuterQuotientContinuousAtCenter := @exercise_7_3_14_a

theorem exercise_7_3_14_b (g : ℝ → ℝ) (u v : ℝ) :
    p437_l27 g u v * (v - u) = g v - g u := by
  rw [mul_comm]
  simpa only [p437_l27, smul_eq_mul] using sub_smul_dslope g u v

abbrev ExtendedOuterQuotientRecoversIncrement := exercise_7_3_14_b

theorem exercise_7_3_14_c {U V : Set ℝ} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 (f x))
    (hUV : MapsTo f U V) (hf : HasDerivWithinAt f a U x)
    (hg : HasDerivWithinAt g b V (f x)) :
    Tendsto (fun t => ((g ∘ f) t - (g ∘ f) x) / (t - x)) (𝓝[≠] x) (𝓝 (b * a)) := by
  obtain ⟨hc, he⟩ := exercise_7_3_14_a (hg.hasDerivAt hV)
  have h₁ := hf.hasDerivAt hU
  have ht : Tendsto (p437_l27 g (f x) ∘ f) (𝓝[≠] x) (𝓝 b) := by
    have h := hc.tendsto.comp h₁.continuousAt.tendsto
    rw [he] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (ht.mul ((Chapter05.p287_l14 _ _ _).mp h₁)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with t htU
  have hinc : ∀ v ∈ V, p437_l27 g (f x) v * (v - f x) = g v - g (f x) :=
    fun v _ => exercise_7_3_14_b g (f x) v
  simp only [Function.comp_apply, ← mul_div_assoc, hinc _ (hUV htU)]

abbrev ChainLimitByContinuousExtension := @exercise_7_3_14_c

/-- The first `n` functions in application order, numbered from one. -/
def chainPrefix (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n + 1 => F (n + 1) ∘ chainPrefix F n

abbrev InitialCompositionInApplicationOrder := chainPrefix

theorem exercise_7_3_15 (F : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (h : ∀ i < n, HasDerivAt (F (i + 1)) (d (i + 1)) (chainPrefix F i x)) :
    HasDerivAt (chainPrefix F n) (∏ i ∈ Finset.range n, d (i + 1)) x := by
  induction n with
  | zero =>
    rw [chainPrefix, Finset.range_zero, Finset.prod_empty]
    exact hasDerivAt_id x
  | succ n ih =>
    rw [chainPrefix, Finset.prod_range_succ, mul_comm]
    exact (h n (Nat.lt_succ_self n)).comp x
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

abbrev DerivativeOfFiniteComposition := exercise_7_3_15

end

end Bruckner.ElementaryRealAnalysis.Chapter07
