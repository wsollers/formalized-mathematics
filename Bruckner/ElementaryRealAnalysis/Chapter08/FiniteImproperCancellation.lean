import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperRoots
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperBounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §8.4. A principal value is not an integral by the second method.
Even genuine one-sided convergence need not survive taking absolute values. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter
open scoped Topology

noncomputable section

theorem p526_l36_divergent :
    UnboundedFromRight (fun x => x⁻¹) 0 ∧ CauchyLeftDiverges (fun x => x⁻¹) 0 1 := by
  refine ⟨unboundedOfInfiniteLimit tendsto_inv_nhdsGT_zero,
    continuousOn_id.inv₀ (fun _ hx => hx.1.ne'), zero_lt_one, ?_⟩
  rintro ⟨I, _, _, h⟩
  have ht : Tendsto (fun t : ℝ => ∫ x in t..1, x⁻¹) (𝓝[>] 0) atTop := by
    apply (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Function.comp_apply, one_div] using
      (integral_inv_of_pos (show 0 < t from ht) zero_lt_one).symm
  obtain ⟨t, ht₁, ht₂⟩ := ((h.eventually (gt_mem_nhds (lt_add_one I))).and
    (ht.eventually (eventually_gt_atTop (I + 1)))).exists
  exact (not_lt_of_ge ht₂.le) ht₁

abbrev ReciprocalDivergesAtTheLeftEndpoint := p526_l36_divergent

theorem exercise_8_4_7 :
    ContinuousOn (fun x : ℝ => x⁻¹) (Icc (-1) 1 \ {0}) ∧
    ¬ ContinuousWithinAt (fun x : ℝ => x⁻¹) (Icc (-1) 1) 0 ∧
    Tendsto (fun δ : ℝ => (∫ x in (-1)..(-δ), x⁻¹) + ∫ x in δ..1, x⁻¹) (𝓝[>] 0) (𝓝 0) ∧
    (¬ ∃ I, HasCauchyInteriorImproper (fun x => x⁻¹) (-1) 0 1 I) ∧
    ¬ RiemannIntegrable (fun x => x⁻¹) (-1) 1 := by
  refine ⟨continuousOn_id.inv₀ (fun _ hx => hx.2),
    infiniteLimitDiscontinuous (by norm_num) zero_lt_one tendsto_inv_nhdsGT_zero, ?_, ?_,
    exercise_8_2_14 ?_⟩
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with δ hδ
    rw [integral_inv_of_neg (show (-1 : ℝ) < 0 by norm_num) (neg_lt_zero.mpr hδ.1),
      integral_inv_of_pos hδ.1 zero_lt_one, neg_div_neg_eq, div_one, one_div,
      Real.log_inv, add_neg_cancel]
  · rintro ⟨I, L, R, _, hR, _⟩
    exact p526_l36_divergent.2.2.2 ⟨R, hR⟩
  · rintro ⟨M, hM⟩
    obtain ⟨x, hx, hm⟩ := p526_l36_divergent.1 1 zero_lt_one M
    rw [zero_add] at hx
    exact hm.not_ge (hM x ⟨by linarith [hx.1], hx.2.le⟩)

abbrev SymmetricCancellationIsNotImproperConvergence := exercise_8_4_7

private theorem vanishingRadius (u : ℝ → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    Tendsto (fun x : ℝ => x * u x⁻¹) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x : ℝ => |x|) (fun x => norm_nonneg (x * u x⁻¹)) ?_ ?_
  · intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
  · simpa only [abs_zero] using
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).abs

private def sineVelocity (x : ℝ) := Real.sin x⁻¹ - Real.cos x⁻¹ * x⁻¹
private def cosineVelocity (x : ℝ) := Real.cos x⁻¹ + Real.sin x⁻¹ * x⁻¹

private theorem spiralIntegrals :
    CauchyLeftConverges sineVelocity 0 1 ∧ CauchyLeftConverges cosineVelocity 0 1 := by
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Ioc 0 1) :=
    continuousOn_id.inv₀ fun _ hx => hx.1.ne'
  have hs := Real.continuous_sin.comp_continuousOn hi
  have hc := Real.continuous_cos.comp_continuousOn hi
  constructor
  · refine ⟨_, exercise_8_4_8_primitive zero_lt_one (hs.sub (hc.mul hi))
      (continuousOn_id.mul hs) ?_ (vanishingRadius Real.sin Real.abs_sin_le_one)⟩
    intro x hx
    have h := hx.1.ne'
    change HasDerivAt (fun y => y * Real.sin y⁻¹) (Real.sin x⁻¹ - Real.cos x⁻¹ * x⁻¹) x
    convert! (hasDerivAt_id' x).mul (hasDerivAt_inv h).sin using 1
    field_simp [h] <;> ring
  · refine ⟨_, exercise_8_4_8_primitive zero_lt_one (hc.add (hs.mul hi))
      (continuousOn_id.mul hc) ?_ (vanishingRadius Real.cos Real.abs_cos_le_one)⟩
    intro x hx
    have h := hx.1.ne'
    change HasDerivAt (fun y => y * Real.cos y⁻¹) (Real.cos x⁻¹ + Real.sin x⁻¹ * x⁻¹) x
    convert! (hasDerivAt_id' x).mul (hasDerivAt_inv h).cos using 1
    field_simp [h] <;> ring

private theorem spiralLowerBound (x : ℝ) : |x⁻¹| ≤ |sineVelocity x| + |cosineVelocity x| := by
  have he : x⁻¹ = -Real.cos x⁻¹ * sineVelocity x + Real.sin x⁻¹ * cosineVelocity x := by
    calc
      x⁻¹ = (Real.sin x⁻¹ ^ 2 + Real.cos x⁻¹ ^ 2) * x⁻¹ := by
        rw [Real.sin_sq_add_cos_sq, one_mul]
      _ = _ := by unfold sineVelocity cosineVelocity; ring
  calc
    |x⁻¹| = |-Real.cos x⁻¹ * sineVelocity x + Real.sin x⁻¹ * cosineVelocity x| :=
      congrArg abs he
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_neg, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))

private theorem conditionalSingularity {f : ℝ → ℝ} (hf : CauchyLeftConverges f 0 1)
    (ha : ¬ CauchyLeftConverges (fun x => |f x|) 0 1) : UnboundedFromRight f 0 := by
  obtain ⟨_, h⟩ := hf
  intro δ hδ M
  by_contra hn
  have hc : ContinuousOn f (Icc δ 1) :=
    h.1.mono fun _ hx => ⟨hδ.trans_le hx.1, hx.2⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ max M K := by
    intro x hx
    rcases lt_or_ge x δ with hlt | hge
    · apply le_trans _ (le_max_left _ _)
      exact le_of_not_gt fun hgt => hn ⟨x, ⟨hx.1, by simpa using hlt⟩, hgt⟩
    · exact le_trans (by simpa only [Real.norm_eq_abs] using hK x ⟨hge, hx.2⟩) (le_max_right _ _)
  obtain ⟨I, hI, _⟩ := exercise_8_4_6 zero_lt_one h.1.abs
    ⟨max M K, fun x hx => by simpa only [abs_abs] using hb x hx⟩
  exact ha ⟨I, hI⟩

/-- The two velocities of `(x sin(1/x), x cos(1/x))` have convergent
integrals, but if both absolute integrals existed, so would ∫ dx/x. -/
theorem p527_l26 :
    ∃ (f : ℝ → ℝ) (I : ℝ), HasSingularLeftIntegral f 0 1 I ∧
      ¬ CauchyLeftConverges (fun x => |f x|) 0 1 := by
  have witness (f : ℝ → ℝ) (hf : CauchyLeftConverges f 0 1)
      (ha : ¬ CauchyLeftConverges (fun x => |f x|) 0 1) :
      ∃ I, HasSingularLeftIntegral f 0 1 I ∧ ¬ CauchyLeftConverges (fun x => |f x|) 0 1 := by
    have hu := conditionalSingularity hf ha
    obtain ⟨I, hI⟩ := hf
    exact ⟨I, ⟨hu, hI⟩, ha⟩
  by_cases hs : CauchyLeftConverges (fun x => |sineVelocity x|) 0 1
  · by_cases hc : CauchyLeftConverges (fun x => |cosineVelocity x|) 0 1
    · obtain ⟨S, hS⟩ := hs
      obtain ⟨C, hC⟩ := hc
      have h : HasCauchyLeftImproper (fun x => |sineVelocity x| + |cosineVelocity x|) 0 1
          (S + C) := by simpa only [one_mul] using exercise_8_4_8_linear hS hC 1 1
      have ha := p527_l29 h fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
      exact (p526_l36_divergent.2.2.2 (exercise_8_4_4 p526_l36_divergent.2.1 ha
        (fun x _ => (spiralLowerBound x).trans (le_abs_self _))).1).elim
    · exact ⟨cosineVelocity, witness _ spiralIntegrals.2 hc⟩
  · exact ⟨sineVelocity, witness _ spiralIntegrals.1 hs⟩

abbrev AConditionallyConvergentFiniteImproperIntegral := p527_l26

theorem exercise_8_4_4_without_absolute :
    ∃ f g : ℝ → ℝ, ContinuousOn f (Ioc 0 1) ∧ CauchyLeftConverges g 0 1 ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ |g x|) ∧ CauchyLeftDiverges f 0 1 := by
  obtain ⟨g, I, ⟨_, hg⟩, h⟩ := p527_l26
  exact ⟨fun x => |g x|, g, hg.1.abs, ⟨I, hg⟩, fun x _ => (abs_abs _).le,
    hg.1.abs, zero_lt_one, h⟩

abbrev SignedConvergenceAloneCannotSupportAbsoluteComparison := exercise_8_4_4_without_absolute

end

end Bruckner.ElementaryRealAnalysis.Chapter08
