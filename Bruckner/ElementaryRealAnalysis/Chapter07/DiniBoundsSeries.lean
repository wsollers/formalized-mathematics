import Bruckner.ElementaryRealAnalysis.Chapter07.DiniBoundsExceptional
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Note 202 and the example in Exercise 7.8.10. The unmodified series
requires control of the enumeration. With repetitions allowed there is
always a suitable enumeration of a nonempty countable set. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

noncomputable section

/-- At zero this enumeration makes every term equal to `-1`. -/
theorem note_202_obstruction :
    ¬ Summable (fun k : ℕ => -|(0 : ℝ) - 2 ^ k| / 2 ^ k) := by
  have he : (fun k : ℕ => -|(0 : ℝ) - 2 ^ k| / 2 ^ k) = fun _ => (-1 : ℝ) := by
    funext k
    have hp : 0 < (2 : ℝ) ^ k := by positivity
    rw [zero_sub, abs_neg, abs_of_pos hp, neg_div, div_self hp.ne']
  rw [he]
  intro hs
  have h : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  norm_num at h

abbrev ExponentialListingBreaksTheCornerSeries := note_202_obstruction

private theorem summableCornerSeries {a : ℕ → ℝ}
    (ha : Summable fun k => |a k| / 2 ^ k) (x : ℝ) :
    Summable fun k => -|x - a k| / 2 ^ k := by
  have hx : Summable (fun k : ℕ => |x| / 2 ^ k) := by
    simpa only [one_div_pow, ← mul_div_assoc, mul_one] using summable_geometric_two.mul_left |x|
  refine Summable.of_norm_bounded (hx.add ha) fun k => ?_
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_abs, abs_of_pos hp, ← add_div,
    div_le_div_iff_of_pos_right hp]
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 (a k)

private theorem cornerSupport {a : ℕ → ℝ} {x : ℝ}
    (hs : ∀ t : ℝ, Summable fun k => -|t - a k| / 2 ^ k)
    {d : ℕ → ℝ} (hd : Summable d)
    (h : ∀ k, (x ≤ a k ∧ d k = 1 / 2 ^ k) ∨ (a k ≤ x ∧ d k = -(1 / 2 ^ k)))
    (y : ℝ) :
    (∑' k, -|y - a k| / 2 ^ k) - (∑' k, -|x - a k| / 2 ^ k) ≤
      (∑' k, d k) * (y - x) := by
  rw [← (hs y).tsum_sub (hs x), ← hd.tsum_mul_right]
  refine ((hs y).sub (hs x)).tsum_le_tsum (fun k => ?_) (hd.mul_right (y - x))
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  rw [← sub_div]
  rcases h k with ⟨hx, hk⟩ | ⟨hx, hk⟩
  · rw [hk, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp, abs_of_nonpos (sub_nonpos.mpr hx)]
    linarith only [neg_le_abs (y - a k)]
  · rw [hk, ← neg_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp,
      abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith only [le_abs_self (y - a k)]

/-- The two supporting slopes agree termwise except at the occurrences
of `x`. Even one such occurrence gives a strict gap in the sums. -/
theorem note_202_corrected (a : ℕ → ℝ) (ha : Summable fun k => |a k| / 2 ^ k) :
    (∀ t : ℝ, Summable fun k => -|t - a k| / 2 ^ k) ∧
    ∀ x ∈ range a, let f (t : ℝ) := ∑' k, -|t - a k| / 2 ^ k;
      UpperRightDini f x < LowerLeftDini f x := by
  have hs := summableCornerSeries ha
  refine ⟨hs, ?_⟩
  intro x hx f
  obtain ⟨n, hn⟩ := hx
  let u (k : ℕ) : ℝ := if x < a k then 1 / 2 ^ k else -(1 / 2 ^ k)
  let v (k : ℕ) : ℝ := if x ≤ a k then 1 / 2 ^ k else -(1 / 2 ^ k)
  have hu (k : ℕ) : (x ≤ a k ∧ u k = 1 / 2 ^ k) ∨ (a k ≤ x ∧ u k = -(1 / 2 ^ k)) := by
    by_cases h : x < a k
    · exact Or.inl ⟨h.le, if_pos h⟩
    · exact Or.inr ⟨le_of_not_gt h, if_neg h⟩
  have hv (k : ℕ) : (x ≤ a k ∧ v k = 1 / 2 ^ k) ∨ (a k ≤ x ∧ v k = -(1 / 2 ^ k)) := by
    by_cases h : x ≤ a k
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨(lt_of_not_ge h).le, if_neg h⟩
  have su : Summable u := by
    refine Summable.of_norm_bounded summable_geometric_two fun k => ?_
    rw [Real.norm_eq_abs, one_div_pow]
    dsimp only [u]
    split <;> simp [abs_of_pos (by positivity : 0 < (1 : ℝ) / 2 ^ k)]
  have sv : Summable v := by
    refine Summable.of_norm_bounded summable_geometric_two fun k => ?_
    rw [Real.norm_eq_abs, one_div_pow]
    dsimp only [v]
    split <;> simp [abs_of_pos (by positivity : 0 < (1 : ℝ) / 2 ^ k)]
  have huv : (∑' k, u k) < ∑' k, v k := by
    refine su.tsum_lt_tsum (i := n) (fun k => ?_) ?_ sv
    · rcases lt_trichotomy x (a k) with h | h | h
      · simp [u, v, h, h.le]
      · simp only [u, v, if_neg (not_lt.mpr h.ge), if_pos h.le]
        exact (neg_lt_self (by positivity : 0 < (1 : ℝ) / 2 ^ k)).le
      · simp [u, v, h.not_gt, h.not_ge]
    · simp only [u, v, hn, if_neg (lt_irrefl x), if_pos (le_refl x)]
      exact neg_lt_self (by positivity)
  have hr : UpperRightDini f x ≤ ((∑' k, u k : ℝ) : EReal) := by
    refine limsup_le_of_le (h := eventually_nhdsWithin_of_forall fun y hy => ?_)
    rw [EReal.coe_le_coe_iff, slope_def_field, div_le_iff₀ (sub_pos.mpr (mem_Ioi.mp hy))]
    exact cornerSupport hs su hu y
  have hl : ((∑' k, v k : ℝ) : EReal) ≤ LowerLeftDini f x := by
    refine le_liminf_of_le (h := eventually_nhdsWithin_of_forall fun y hy => ?_)
    rw [EReal.coe_le_coe_iff, slope_def_field, le_div_iff_of_neg (sub_neg.mpr (mem_Iio.mp hy))]
    exact cornerSupport hs sv hv y
  exact hr.trans_lt ((EReal.coe_lt_coe_iff.mpr huv).trans_le hl)

abbrev SummableWeightedLocationsGiveStrictDiniGaps := note_202_corrected

/-- Pad a listing with repeats of its first point. The index `pair N n`
is large enough to accommodate point `n` once `N` exceeds its magnitude. -/
theorem note_202_listing {A : Set ℝ} (hA : A.Countable) (hne : A.Nonempty) :
    ∃ a : ℕ → ℝ, A = range a ∧ (∀ t : ℝ, Summable fun k => -|t - a k| / 2 ^ k) ∧
      ∀ x ∈ A, let f (t : ℝ) := ∑' k, -|t - a k| / 2 ^ k;
        UpperRightDini f x < LowerLeftDini f x := by
  obtain ⟨u, rfl⟩ := hA.exists_eq_range hne
  let a (k : ℕ) := if |u (Nat.unpair k).2| ≤ (k : ℝ) then u (Nat.unpair k).2 else u 0
  have he : range u = range a := by
    apply Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      obtain ⟨N, hN⟩ := exists_nat_gt |u n|
      have h : |u n| ≤ (Nat.pair N n : ℝ) := hN.le.trans (Nat.cast_le.mpr (Nat.left_le_pair N n))
      exact ⟨Nat.pair N n, by simp only [a, Nat.unpair_pair, if_pos h]⟩
    · rintro _ ⟨k, rfl⟩
      dsimp only [a]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  have ha (k : ℕ) : |a k| ≤ (k : ℝ) + |u 0| := by
    dsimp only [a]
    split
    · rename_i h
      exact h.trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hs : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num [Real.norm_eq_abs])
  have hw : Summable (fun k : ℕ => |a k| / 2 ^ k) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (hs.add (summable_geometric_two.mul_left |u 0|))
    rw [← add_mul, one_div_pow, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (ha k) (by positivity)
  refine ⟨a, he, (note_202_corrected a hw).1, ?_⟩
  rw [he]
  exact (note_202_corrected a hw).2

abbrev EveryNonemptyCountableSetAdmitsAConvergentCornerListing := @note_202_listing

theorem exercise_7_8_10_example :
    ∃ f : ℝ → ℝ, {x | UpperRightDini f x < LowerLeftDini f x}.Infinite := by
  let A := range ((↑) : ℕ → ℝ)
  have hi : A.Infinite := infinite_range_of_injective Nat.cast_injective
  obtain ⟨a, _, _, h⟩ := note_202_listing (countable_range ((↑) : ℕ → ℝ)) hi.nonempty
  exact ⟨fun t => ∑' k, -|t - a k| / 2 ^ k, hi.mono (fun x hx => h x hx)⟩

abbrev StrictUpperRightLowerLeftGapsOnAnInfiniteSet := exercise_7_8_10_example

end

end Bruckner.ElementaryRealAnalysis.Chapter07
