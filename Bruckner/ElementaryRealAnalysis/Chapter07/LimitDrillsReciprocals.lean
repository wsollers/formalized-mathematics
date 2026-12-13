import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSidesInfinite
import Bruckner.ElementaryRealAnalysis.Chapter07.DiscontinuousDerivative
import Mathlib.Topology.Algebra.Order.Field

/-! §7.11, Exercises 2, 3 and 5. A zero denominator is excluded from the
domain; the canonical totalization of division is not a limit convention. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set Real
open scoped Topology

noncomputable section

theorem note_214 {F : Filter ℝ} {f g : ℝ → ℝ} {A : ℝ}
    (hf : Tendsto f F (𝓝 A)) (hg : Tendsto g F (𝓝 0)) (hne : ∀ᶠ x in F, g x ≠ 0) :
    (0 < A → Tendsto (fun x => |f x / g x|) F atTop) ∧
    (A < 0 → Tendsto (fun x => |f x / g x|) F atTop) := by
  have h : Tendsto (fun x => |g x|) F (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hg.abs, hne.mono fun _ hx => abs_pos.mpr hx⟩
  have hi : Tendsto (fun x => |g x|⁻¹) F atTop := tendsto_inv_nhdsGT_zero.comp h
  constructor
  · intro hp
    refine (hf.pos_mul_atTop hp hi).congr' ?_
    filter_upwards [hf.eventually (lt_mem_nhds hp)] with x hx
    rw [abs_div, abs_of_pos hx, div_eq_mul_inv]
  · intro hn
    refine (hf.neg.pos_mul_atTop (neg_pos.mpr hn) hi).congr' ?_
    filter_upwards [hf.eventually (gt_mem_nhds hn)] with x hx
    rw [abs_div, abs_of_neg hx, div_eq_mul_inv]

abbrev AbsoluteQuotientDivergesForEitherNumeratorSign := @note_214

private theorem absoluteQuotient {F : Filter ℝ} {f g : ℝ → ℝ} {A : ℝ}
    (hf : Tendsto f F (𝓝 A)) (ha : A ≠ 0) (hg : Tendsto g F (𝓝 0))
    (hne : ∀ᶠ x in F, g x ≠ 0) : Tendsto (fun x => |f x / g x|) F atTop := by
  obtain ⟨hp, hn⟩ := note_214 hf hg hne
  exact (lt_or_gt_of_ne ha).elim hn hp

/-- On the quotient's own domain the only missing requirement is accumulation.
On the whole puncture the stronger eventual nonvanishing is necessary and sufficient. -/
theorem exercise_7_11_2_corrected {f g : ℝ → ℝ} {x₀ A : ℝ}
    (hf : Tendsto f (𝓝[≠] x₀) (𝓝 A)) (ha : A ≠ 0) (hg : Tendsto g (𝓝[≠] x₀) (𝓝 0)) :
    (x₀ ∈ derivedSet {x | g x ≠ 0} ↔
      (𝓝[{x | g x ≠ 0} \ {x₀}] x₀).NeBot ∧
      Tendsto (fun x => |f x / g x|) (𝓝[{x | g x ≠ 0} \ {x₀}] x₀) atTop) ∧
    (Tendsto (fun x => |f x / g x|) (𝓝[≠] x₀) atTop ↔ ∀ᶠ x in 𝓝[≠] x₀, g x ≠ 0) := by
  have hsub : 𝓝[{x | g x ≠ 0} \ {x₀}] x₀ ≤ 𝓝[≠] x₀ :=
    nhdsWithin_mono _ fun _ hx => hx.2
  rw [Chapter05.p285_l11]
  refine ⟨⟨fun h => ⟨h, absoluteQuotient (hf.mono_left hsub) ha (hg.mono_left hsub) ?_⟩,
    And.left⟩, ⟨?_, absoluteQuotient hf ha hg⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx.1
  · intro h
    filter_upwards [h.eventually_gt_atTop 0] with x hx
    intro he
    simp [he] at hx

abbrev AbsoluteQuotientLimitOnItsExactDomain := @exercise_7_11_2_corrected

theorem exercise_7_11_2_counterexample (x₀ : ℝ) :
    ∃ f g : ℝ → ℝ, Tendsto f (𝓝[≠] x₀) (𝓝 1) ∧ Tendsto g (𝓝[≠] x₀) (𝓝 0) ∧
      x₀ ∉ derivedSet {x | g x ≠ 0} ∧ ¬ Tendsto (fun x => |f x / g x|) (𝓝[≠] x₀) atTop := by
  refine ⟨fun _ => 1, fun _ => 0, tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · intro hx
    exact ((Chapter05.p285_l11 _ _).mp hx).ne (by simp)
  · intro h
    obtain ⟨x, hx⟩ := (h.eventually_gt_atTop 0).exists
    simp at hx

abbrev IdenticallyZeroDenominatorObstruction := exercise_7_11_2_counterexample

private theorem oppositeInfiniteSides {f : ℝ → ℝ}
    (hp : Tendsto f (𝓝[>] 0) atTop) (hn : Tendsto f (𝓝[<] 0) atBot) :
    (¬ ∃ L, Tendsto f (𝓝[≠] 0) (𝓝 L)) ∧ ¬ Tendsto f (𝓝[≠] 0) atTop ∧
      ¬ Tendsto f (𝓝[≠] 0) atBot := by
  refine ⟨?_, fun h => hn.not_tendsto disjoint_atBot_atTop (h.mono_left (nhdsLT_le_nhdsNE _)),
    fun h => hp.not_tendsto disjoint_atTop_atBot (h.mono_left (nhdsGT_le_nhdsNE _))⟩
  rintro ⟨L, h⟩
  exact not_tendsto_nhds_of_tendsto_atTop hp L (h.mono_left (nhdsGT_le_nhdsNE _))

theorem exercise_7_11_3_a :
    Tendsto (fun x : ℝ => 1 / x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => 1 / x) (𝓝[<] 0) atBot ∧
    Tendsto (fun x : ℝ => |1 / x|) (𝓝[≠] 0) atTop ∧
    (¬ ∃ L, Tendsto (fun x : ℝ => 1 / x) (𝓝[≠] 0) (𝓝 L)) ∧
    ¬ Tendsto (fun x : ℝ => 1 / x) (𝓝[≠] 0) atTop ∧
    ¬ Tendsto (fun x : ℝ => 1 / x) (𝓝[≠] 0) atBot := by
  obtain ⟨hp, hn, _⟩ := Chapter05.p298_l28
  refine ⟨hp, hn, ?_, oppositeInfiniteSides hp hn⟩
  exact absoluteQuotient tendsto_const_nhds one_ne_zero
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin

abbrev ReciprocalDivergesWithOppositeSigns := exercise_7_11_3_a

theorem exercise_7_11_3_b :
    Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[≠] 0) atTop := by
  have h : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine ⟨by simpa using ht.pow 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sq_pos_of_ne_zero (show x ≠ 0 from hx)
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h

abbrev ReciprocalSquareTendsToPositiveInfinity := exercise_7_11_3_b

theorem exercise_7_11_3_c :
    Tendsto (fun x : ℝ => 1 / sin x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => 1 / sin x) (𝓝[<] 0) atBot ∧
    Tendsto (fun x : ℝ => |1 / sin x|) (𝓝[≠] 0) atTop ∧
    (¬ ∃ L, Tendsto (fun x : ℝ => 1 / sin x) (𝓝[≠] 0) (𝓝 L)) ∧
    ¬ Tendsto (fun x : ℝ => 1 / sin x) (𝓝[≠] 0) atTop ∧
    ¬ Tendsto (fun x : ℝ => 1 / sin x) (𝓝[≠] 0) atBot := by
  have hs : Tendsto sin (𝓝 0) (𝓝 0) := by simpa using continuous_sin.tendsto 0
  have hr : Tendsto sin (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
    exact sin_pos_of_mem_Ioo hx
  have hl : Tendsto sin (𝓝[<] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr pi_pos)] with x hx
    exact sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1
  have hp := Chapter05.p298_l28.1.comp hr
  have hn := Chapter05.p298_l28.2.1.comp hl
  refine ⟨hp, hn, ?_, oppositeInfiniteSides hp hn⟩
  refine absoluteQuotient tendsto_const_nhds one_ne_zero (hs.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with x hx hi
  exact (sin_eq_zero_iff_of_lt_of_lt hi.1 hi.2).not.mpr hx

abbrev ReciprocalSineDivergesWithOppositeSigns := exercise_7_11_3_c

def exercise_7_11_3_d_domain : Set ℝ := {x | x ≠ 0 ∧ sin x⁻¹ ≠ 0}
abbrev ReciprocalWaveDomain := exercise_7_11_3_d_domain

def exercise_7_11_3_d_function (x : ℝ) : ℝ := 1 / (x * sin x⁻¹)
abbrev ReciprocalDampedWave := exercise_7_11_3_d_function

private def phase (θ : ℝ) (n : ℕ) := θ + n * (2 * π)

private theorem phase_top (θ : ℝ) : Tendsto (phase θ) atTop atTop :=
  tendsto_atTop_add_const_left _ θ
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (mul_pos zero_lt_two pi_pos))

theorem exercise_7_11_3_d_poles :
    (∃ᶠ x in 𝓝[>] (0 : ℝ), sin x⁻¹ = 0) ∧ (∃ᶠ x in 𝓝[<] (0 : ℝ), sin x⁻¹ = 0) := by
  constructor
  · apply (tendsto_inv_atTop_nhdsGT_zero.comp (phase_top 0)).frequently
    exact Frequently.of_forall fun n => by
      simp only [Function.comp_apply, inv_inv, phase, sin_add_nat_mul_two_pi, sin_zero]
  · apply (tendsto_inv_atBot_nhdsLT_zero.comp
      (tendsto_neg_atTop_atBot.comp (phase_top 0))).frequently
    exact Frequently.of_forall fun n => by
      simp only [Function.comp_apply, inv_inv, phase, sin_neg, sin_add_nat_mul_two_pi,
        sin_zero, neg_zero]

abbrev MissingWaveQuotientValuesAccumulateOnBothSides := exercise_7_11_3_d_poles

private theorem waveSamples (θ : ℝ) (hn : sin θ ≠ 0) {S : Set ℝ}
    (hs : ReciprocalWaveDomain ∩ Ioi 0 ⊆ S ∨ ReciprocalWaveDomain ∩ Iio 0 ⊆ S) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[S] 0) ∧
      ∀ n, ReciprocalDampedWave (u n) = phase θ n / sin θ := by
  have he (n : ℕ) : sin (phase θ n) = sin θ := sin_add_nat_mul_two_pi θ n
  have hv (x : ℝ) : ReciprocalDampedWave x⁻¹ = x / sin x := by
    rw [ReciprocalDampedWave, exercise_7_11_3_d_function, inv_inv, one_div, mul_inv_rev,
      inv_inv, inv_mul_eq_div]
  rcases hs with hs | hs
  · refine ⟨fun n => (phase θ n)⁻¹, tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp (phase_top θ), ?_⟩, fun n => by rw [hv, he]⟩
    filter_upwards [(phase_top θ).eventually_gt_atTop 0] with n h
    exact hs ⟨⟨(inv_pos.mpr h).ne', by rw [inv_inv, he]; exact hn⟩, inv_pos.mpr h⟩
  · refine ⟨fun n => (-phase θ n)⁻¹, tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atBot_zero.comp (tendsto_neg_atTop_atBot.comp (phase_top θ)), ?_⟩,
      fun n => by rw [hv, sin_neg, he, neg_div_neg_eq]⟩
    filter_upwards [(phase_top θ).eventually_gt_atTop 0] with n h
    have hl : (-phase θ n)⁻¹ < 0 := by
      rw [inv_neg]
      exact neg_lt_zero.mpr (inv_pos.mpr h)
    exact hs ⟨⟨hl.ne, by rw [inv_inv, sin_neg, he]; exact neg_ne_zero.mpr hn⟩, hl⟩

/-- Take `S` to be the natural domain or its intersection with either open half-line. -/
theorem exercise_7_11_3_d :
    Tendsto (fun x => |ReciprocalDampedWave x|) (𝓝[ReciprocalWaveDomain] 0) atTop ∧
    ∀ S : Set ℝ, S = ReciprocalWaveDomain ∨ S = ReciprocalWaveDomain ∩ Ioi 0 ∨
      S = ReciprocalWaveDomain ∩ Iio 0 →
      (∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝[S] 0) ∧ Tendsto v atTop (𝓝[S] 0) ∧
        Tendsto (ReciprocalDampedWave ∘ u) atTop atTop ∧
        Tendsto (ReciprocalDampedWave ∘ v) atTop atBot) ∧
      (¬ ∃ L, Tendsto ReciprocalDampedWave (𝓝[S] 0) (𝓝 L)) ∧
      ¬ Tendsto ReciprocalDampedWave (𝓝[S] 0) atTop ∧
      ¬ Tendsto ReciprocalDampedWave (𝓝[S] 0) atBot := by
  constructor
  · have ht : Tendsto (fun x : ℝ => x) (𝓝[ReciprocalWaveDomain] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hd : Tendsto (fun x : ℝ => x * sin x⁻¹) (𝓝[ReciprocalWaveDomain] 0) (𝓝 0) := by
      refine (bdd_le_mul_tendsto_zero' (f := fun x : ℝ => sin x⁻¹) 1
        (Eventually.of_forall fun _ => abs_sin_le_one _) ht).congr' ?_
      exact Eventually.of_forall fun x => mul_comm _ _
    refine absoluteQuotient tendsto_const_nhds one_ne_zero hd ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero hx.1 hx.2
  intro S hS
  have hs : ReciprocalWaveDomain ∩ Ioi 0 ⊆ S ∨ ReciprocalWaveDomain ∩ Iio 0 ⊆ S := by
    rcases hS with rfl | rfl | rfl
    · exact Or.inl inter_subset_left
    · exact Or.inl (Subset.refl _)
    · exact Or.inr (Subset.refl _)
  obtain ⟨u, hu, h₁⟩ := waveSamples (π / 2) (by simp) hs
  obtain ⟨v, hv, h₂⟩ := waveSamples (-(π / 2)) (by simp) hs
  have hp : Tendsto (ReciprocalDampedWave ∘ u) atTop atTop := by
    refine (phase_top (π / 2)).congr' ?_
    exact Eventually.of_forall fun n => by simp [h₁]
  have hn : Tendsto (ReciprocalDampedWave ∘ v) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp (phase_top (-(π / 2)))).congr' ?_
    exact Eventually.of_forall fun n => by simp [h₂, div_neg]
  refine ⟨⟨u, v, hu, hv, hp, hn⟩, ?_,
    fun h => hn.not_tendsto disjoint_atBot_atTop (h.comp hv),
    fun h => hp.not_tendsto disjoint_atTop_atBot (h.comp hu)⟩
  rintro ⟨L, h⟩
  exact not_tendsto_nhds_of_tendsto_atTop hp L (h.comp hu)

abbrev ReciprocalWaveUnboundedInBothDirectionsFromEitherSide := exercise_7_11_3_d

theorem exercise_7_11_5 :
    Differentiable ℝ QuadraticSineWave ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => t) 1 x) ∧
    Tendsto (fun x => QuadraticSineWave x / x) (𝓝[≠] 0) (𝓝 0) ∧
    (¬ ∃ L, Tendsto (fun x => deriv QuadraticSineWave x / deriv (fun t : ℝ => t) x)
      (𝓝[≠] 0) (𝓝 L)) ∧
    ¬ Tendsto (fun x => deriv QuadraticSineWave x / deriv (fun t : ℝ => t) x)
      (𝓝[≠] 0) atTop ∧
    ¬ Tendsto (fun x => deriv QuadraticSineWave x / deriv (fun t : ℝ => t) x)
      (𝓝[≠] 0) atBot := by
  have hq : Tendsto (fun x => QuadraticSineWave x / x) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [p443_l24.1, sub_zero] using (p419_l15 _ _ _).mp p443_l24.2.2
  have he : (fun x => deriv QuadraticSineWave x / deriv (fun t : ℝ => t) x) =
      deriv QuadraticSineWave := by
    funext x
    rw [(hasDerivAt_id' x).deriv, div_one]
  rw [he]
  refine ⟨example_7_17.1, fun x => hasDerivAt_id' x, hq, exercise_7_4_1.2, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := ((h.comp p444_l06.1).eventually_gt_atTop 1).exists
    rw [Function.comp_apply, (p444_l06.2 n).2] at hn
    rcases neg_one_pow_eq_or ℝ (n + 1) with h | h <;> linarith
  · intro h
    obtain ⟨n, hn⟩ := ((h.comp p444_l06.1).eventually_lt_atBot (-1)).exists
    rw [Function.comp_apply, (p444_l06.2 n).2] at hn
    rcases neg_one_pow_eq_or ℝ (n + 1) with h | h <;> linarith

abbrev QuotientLimitWithoutAnyDerivativeRatioLimit := exercise_7_11_5

end
end Bruckner.ElementaryRealAnalysis.Chapter07
