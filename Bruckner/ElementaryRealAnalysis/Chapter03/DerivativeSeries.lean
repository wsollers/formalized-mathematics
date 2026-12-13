import Bruckner.ElementaryRealAnalysis.Chapter03.IntegralRemainders
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Exercise 3.6.24. The derivative at one is only required from the right. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter MeasureTheory Real Set
open scoped Topology

variable (F g : ℝ → ℝ) (hd : ∀ x ∈ Ici (1 : ℝ), HasDerivWithinAt F (g x) (Ici 1) x)
  (hg : ∀ x ∈ Ici (1 : ℝ), 0 < g x) (hm : StrictAntiOn g (Ici 1))

include hd hg hm in
theorem note_59 :
    (∃ s, OrderedSum (fun k => g (1 + k)) s) ↔ ∃ L, Tendsto F atTop (𝓝 L) := by
  obtain ⟨δ, _, _, hδ⟩ := (exercise_3_6_21 g hm (fun x hx => (hg x hx).le)).2.2
  have hI : (fun x => ∫ y in (1 : ℝ)..x, g y) =ᶠ[atTop] fun x => F x - F 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    · exact fun y hy => (hd y hy.1).continuousWithinAt.mono Icc_subset_Ici_self
    · exact fun y hy => (hd y hy.1.le).hasDerivAt (Ici_mem_nhds hy.1)
    · apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le hx]
      exact hm.antitoneOn.mono Icc_subset_Ici_self
  constructor
  · rintro ⟨s, hs⟩
    have h := ((hδ s).mp hs).congr' hI
    exact ⟨s - δ + F 1, by simpa only [sub_add_cancel] using h.add_const (F 1)⟩
  · rintro ⟨L, hL⟩
    refine ⟨L - F 1 + δ, (hδ _).mpr ?_⟩
    rw [add_sub_cancel_right]
    exact (hL.sub_const (F 1)).congr' hI.symm

abbrev DerivativeSumIffFinitePrimitiveLimit := note_59

variable (hp : ∀ x ∈ Ici (1 : ℝ), 0 < F x)

include hd hg in
private theorem primitiveMono : MonotoneOn F (Ici 1) := by
  exact (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (1 : ℝ))
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => hg x (interior_subset hx))).monotoneOn

include hd hg hm hp in
private theorem quotientDecreases (p : ℝ) (hp' : 0 ≤ p) :
    StrictAntiOn (fun x => g x / F x ^ p) (Ici 1) := by
  intro x hx y hy hxy
  have hF := primitiveMono F g hd hg hx hy hxy.le
  exact (div_lt_div_of_pos_right (hm hx hy hxy) (Real.rpow_pos_of_pos (hp y hy) p)).trans_le
    (div_le_div_of_nonneg_left (hg x hx).le (Real.rpow_pos_of_pos (hp x hx) p)
      (Real.rpow_le_rpow (hp x hx).le hF hp'))

include hd hg hm hp in
theorem exercise_3_6_24_a :
    (∃ s, OrderedSum (fun k => g (1 + k)) s) ↔
      ∃ s, OrderedSum (fun k => g (1 + k) / F (1 + k)) s := by
  have hq : StrictAntiOn (fun x => g x / F x) (Ici 1) := by
    simpa only [Real.rpow_one] using quotientDecreases F g hd hg hm hp 1 zero_le_one
  rw [note_59 F g hd hg hm, note_59 (fun x => log (F x)) (fun x => g x / F x)
    (fun x hx => (hd x hx).log (hp x hx).ne')
    (fun x hx => div_pos (hg x hx) (hp x hx)) hq]
  constructor
  · rintro ⟨L, hL⟩
    have h : F 1 ≤ L := ge_of_tendsto hL <| (eventually_ge_atTop (1 : ℝ)).mono
      fun x hx => primitiveMono F g hd hg self_mem_Ici hx hx
    exact ⟨log L, hL.log ((hp 1 self_mem_Ici).trans_le h).ne'⟩
  · rintro ⟨L, hL⟩
    exact ⟨exp L, hL.rexp.congr' <| (eventually_ge_atTop (1 : ℝ)).mono
      fun x hx => exp_log (hp x hx)⟩

abbrev LogDerivativeSeriesCriterion := exercise_3_6_24_a

include hd hg hm hp in
theorem exercise_3_6_24_b (p : ℝ) (hdiv : ¬ ∃ s, OrderedSum (fun k => g (1 + k)) s) :
    (∃ s, OrderedSum (fun k => g (1 + k) / F (1 + k) ^ p) s) ↔ 1 < p := by
  have hF : Tendsto F atTop atTop := by
    let G := fun x : ℝ => F (max 1 x)
    have hG : Monotone G := fun x y h => primitiveMono F g hd hg
      (mem_Ici.mpr (le_max_left 1 x)) (mem_Ici.mpr (le_max_left 1 y)) (max_le_max le_rfl h)
    have he : G =ᶠ[atTop] F :=
      (eventually_ge_atTop (1 : ℝ)).mono fun _ hx => congrArg F (max_eq_right hx)
    by_cases hb : BddAbove (range G)
    · exact (hdiv ((note_59 F g hd hg hm).mpr ⟨_, (tendsto_atTop_ciSup hG hb).congr' he⟩)).elim
    exact (tendsto_atTop_atTop_of_monotone' hG hb).congr' he
  constructor
  · rintro ⟨s, hs⟩
    by_contra! h
    have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hF.comp ht).eventually (eventually_ge_atTop 1))
    have h1 (k : ℕ) : 1 ≤ 1 + (k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨t, ht'⟩ := (theorem_3_11 (fun k => g (1 + k) / F (1 + k) ^ p) N).mp ⟨s, hs⟩
    have hu : Summable (fun k : ℕ => g (1 + ↑(N + k)) / F (1 + ↑(N + k)) ^ p) :=
      ⟨t, (hasSum_iff_tendsto_nat_of_nonneg
        (fun k => (div_pos (hg _ (h1 (N + k))) (rpow_pos_of_pos (hp _ (h1 (N + k))) p)).le) t).mpr ht'⟩
    have hv : Summable (fun k : ℕ => g (1 + ↑(N + k)) / F (1 + ↑(N + k))) := by
      refine Summable.of_nonneg_of_le
        (fun k => (div_pos (hg _ (h1 (N + k))) (hp _ (h1 (N + k)))).le) (fun k => ?_) hu
      apply div_le_div_of_nonneg_left (hg _ (h1 (N + k))).le (rpow_pos_of_pos (hp _ (h1 (N + k))) p)
      simpa only [rpow_one, Function.comp_apply] using
        rpow_le_rpow_of_exponent_le (hN (N + k) (Nat.le_add_right _ _)) h
    apply hdiv
    apply (exercise_3_6_24_a F g hd hg hm hp).mpr
    exact (theorem_3_11 _ N).mpr ⟨_, hv.hasSum.tendsto_sum_nat⟩
  · intro h
    have he : 1 - p ≠ 0 := sub_ne_zero.mpr h.ne
    have hD (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
        HasDerivWithinAt (fun y => F y ^ (1 - p) / (1 - p)) (g x / F x ^ p) (Ici 1) x := by
      have hh := ((hd x hx).rpow_const (p := 1 - p) (Or.inl (hp x hx).ne')).div_const (1 - p)
      rw [show 1 - p - 1 = -p by ring, rpow_neg (hp x hx).le,
        mul_right_comm (g x) (1 - p), mul_div_cancel_right₀ _ he, ← div_eq_mul_inv] at hh
      exact hh
    apply (note_59 _ _ hD (fun x hx => div_pos (hg x hx) (rpow_pos_of_pos (hp x hx) p))
      (quotientDecreases F g hd hg hm hp p (zero_le_one.trans h.le))).mpr
    refine ⟨0 / (1 - p), ?_⟩
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp hF
    simpa only [Function.comp_def, neg_sub] using ht.div_const (1 - p)

abbrev WeightedDerivativeSeriesThreshold := exercise_3_6_24_b

end Bruckner.ElementaryRealAnalysis.Chapter03
