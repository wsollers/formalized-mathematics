import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionExamples
import Mathlib.Analysis.Normed.Field.Lemmas

/-! §7.2.1, Exercises 7.2.9–11. The first term of the sequence is `c 0`,
at the reciprocal of the first positive denominator. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

private theorem reciprocalSpikes (c w : ℕ → ℝ) (hp : ∀ n, 0 < w n) (hw : StrictMono w)
    (ht : Tendsto w atTop atTop) :
    let u := fun n => 1 / w n
    let f := Function.extend u c (fun _ => 0)
    (∀ n, f (u n) = c n) ∧ (∀ x ∉ range u, f x = 0) ∧
      (DifferentiableAt ℝ f 0 ↔ Tendsto (fun n => w n * c n) atTop (𝓝 0)) ∧
      (∀ d, HasDerivAt f d 0 → d = 0) := by
  intro u f
  have hu : StrictAnti u := fun m _ h => one_div_lt_one_div_of_lt (hp m) (hw h)
  have hup (n : ℕ) : 0 < u n := one_div_pos.mpr (hp n)
  have hon (n : ℕ) : f (u n) = c n := hu.injective.extend_apply c (fun _ => 0) n
  have hoff (x : ℝ) (hx : x ∉ range u) : f x = 0 :=
    Function.extend_apply' (f := u) c (fun _ => 0) x hx
  have hn (x : ℝ) (hx : x ≤ 0) : f x = 0 := by
    apply hoff
    rintro ⟨n, rfl⟩
    exact (hup n).not_ge hx
  have h₀ := hn 0 le_rfl
  let Q := fun x : ℝ => (f x - f 0) / (x - 0)
  have hQ (n : ℕ) : Q (u n) = w n * c n := by
    dsimp only [Q]
    rw [hon, h₀, sub_zero, sub_zero]
    simp only [u, one_div, div_inv_eq_mul, mul_comm]
  have hleft : Tendsto Q (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    simp only [Q, hn x (le_of_lt hx), h₀, sub_zero, zero_div]
  have hd (d : ℝ) (h : HasDerivAt f d 0) : d = 0 :=
    tendsto_nhds_unique (((Chapter05.p287_l14 f 0 d).mp h).mono_left
      (nhdsLT_le_nhdsNE 0)) hleft
  refine ⟨hon, hoff, ⟨?_, ?_⟩, hd⟩
  · intro hf
    have h := hf.hasDerivAt
    rw [hd _ h] at h
    have hut : Tendsto u atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun n => (hup n).ne'⟩
      simpa only [u, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
    exact (((Chapter05.p287_l14 f 0 0).mp h).comp hut).congr' (Eventually.of_forall hQ)
  · intro hc
    suffices h : Tendsto Q (𝓝[≠] 0) (𝓝 0) from
      ((Chapter05.p287_l14 f 0 0).mpr h).differentiableAt
    refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.eventually_mem hS)
    -- Below the Nth spike, every nonzero quotient belongs to the tail.
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hup N))] with x hx
    by_cases hx' : x ∈ range u
    · obtain ⟨n, rfl⟩ := hx'
      rw [hQ]
      exact hN n (hu.lt_iff_gt.mp hx).le
    · simpa only [Q, hoff x hx', h₀, sub_zero, zero_div] using
        (mem_of_mem_nhds hS : (0 : ℝ) ∈ S)

theorem exercise_7_2_9 (c : ℕ → ℝ) :
    let u := fun n : ℕ => 1 / ((n : ℝ) + 1)
    let f := Function.extend u c (fun _ => 0)
    (∀ n, f (u n) = c n) ∧ (∀ x ∉ range u, f x = 0) ∧
      (DifferentiableAt ℝ f 0 ↔ Tendsto (fun n : ℕ => ((n : ℝ) + 1) * c n) atTop (𝓝 0)) ∧
      (∀ d, HasDerivAt f d 0 → d = 0) := by
  refine reciprocalSpikes c (fun n => (n : ℝ) + 1) (fun n => n.cast_add_one_pos) ?_
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  intro m n h
  exact add_lt_add_left (Nat.cast_lt.mpr h) 1

abbrev DerivativeCriterionForReciprocalSpikes := exercise_7_2_9

theorem exercise_7_2_10 (c : ℕ → ℝ) :
    let u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2
    let f := Function.extend u c (fun _ => 0)
    (∀ n, f (u n) = c n) ∧ (∀ x ∉ range u, f x = 0) ∧
      (DifferentiableAt ℝ f 0 ↔ Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * c n) atTop (𝓝 0)) ∧
      (∀ d, HasDerivAt f d 0 → d = 0) := by
  refine reciprocalSpikes c (fun n => ((n : ℝ) + 1) ^ 2) (fun n => by positivity) ?_
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  intro m n h
  exact pow_lt_pow_left₀ (add_lt_add_left (Nat.cast_lt.mpr h) 1) (by positivity) (by decide)

abbrev DerivativeCriterionForReciprocalSquareSpikes := exercise_7_2_10

theorem exercise_7_2_11_a :
    ∃ f : ℝ → ℝ, Tendsto (fun x => (f x - f 0) / (x - 0)) (𝓝[≠] 0) atTop := by
  refine ⟨fun x => ‖x⁻¹‖ * x, (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℝ)).congr' ?_⟩
  refine eventually_nhdsWithin_of_forall fun x hx => ?_
  simp only [mul_zero, sub_zero, mul_div_cancel_right₀ _ (show x ≠ 0 from hx)]

abbrev TwoSidedPositiveInfiniteDerivative := exercise_7_2_11_a

theorem exercise_7_2_11_b :
    ∃ f : ℝ → ℝ, Tendsto (fun x => (f x - f 0) / (x - 0)) (𝓝[>] 0) atTop ∧
      Tendsto (fun x => (f x - f 0) / (x - 0)) (𝓝[<] 0) atBot := by
  refine ⟨fun x => if x = 0 then 0 else 1, Chapter05.p318_l07.2.2.1.congr' ?_,
    Chapter05.p318_l07.2.2.2.congr' ?_⟩
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    simp [(show 0 < x from hx).ne']
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    simp [(show x < 0 from hx).ne]

abbrev OppositeInfiniteOneSidedDerivatives := exercise_7_2_11_b

end Bruckner.ElementaryRealAnalysis.Chapter07
