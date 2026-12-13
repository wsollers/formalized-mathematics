import Bruckner.ElementaryRealAnalysis.Chapter07.DiniOrder
import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaCountable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.LeftRight

/-! Exercises 7.8.9–10 and Note 201. The gap in 7.8.10 is between the
upper right and the **lower** left derivate. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

/-- Note 201. The fibres contain the dense translates `n√2 + ℚ`.
Put points not in any translate in the zeroth fibre. -/
theorem note_201 :
    ∃ g : ℝ → ℕ, (∀ n, Dense {x | g x = n}) ∧
      (Pairwise fun m n => Disjoint {x | g x = m} {x | g x = n}) ∧
      (⋃ n, {x | g x = n}) = univ := by
  classical
  let P (x : ℝ) (n : ℕ) := ∃ q : ℚ, x = (n : ℝ) * Real.sqrt 2 + q
  let g (x : ℝ) : ℕ := if h : ∃ n, P x n then h.choose else 0
  have hlevel (x : ℝ) (n : ℕ) (h : P x n) : g x = n := by
    have hex : ∃ m, P x m := ⟨n, h⟩
    dsimp only [g]
    rw [dif_pos hex]
    by_contra hne
    obtain ⟨p, hp⟩ := hex.choose_spec
    obtain ⟨q, hq⟩ := h
    have hn : (hex.choose : ℚ) - n ≠ 0 :=
      sub_ne_zero.mpr fun e => hne (Nat.cast_injective e)
    apply (irrational_sqrt_two.ratCast_mul hn).ne_rat (q - p)
    rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, sub_mul]
    linarith only [hp, hq]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro n
    apply dense_iff_inter_open.mpr
    intro U ho hU
    obtain ⟨a, b, hab, hi⟩ := ho.exists_Ioo_subset hU
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn
      (show a - (n : ℝ) * Real.sqrt 2 < b - (n : ℝ) * Real.sqrt 2 by linarith)
    refine ⟨(n : ℝ) * Real.sqrt 2 + q, hi ⟨?_, ?_⟩, hlevel _ n ⟨q, rfl⟩⟩
    · linarith
    · linarith
  · intro m n hne
    exact disjoint_left.mpr fun x hx hy => hne ((show g x = m from hx).symm.trans hy)
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨g x, rfl⟩

abbrev NaturalHeightsPartitionTheLineIntoDenseFibres := note_201

/-- Subtract the linear function with the endpoint secant slope. The result
would have to increase strictly, despite taking equal endpoint values. -/
theorem exercise_7_8_9 {f : ℝ → ℝ} (hc : Continuous f) :
    ¬ ∀ x, UpperRightDini f x = ⊤ := by
  intro h
  let m := f 1 - f 0
  let g (t : ℝ) := f t - m * t
  have hg : ContinuousOn g (Icc 0 1) :=
    (hc.sub (continuous_const.mul continuous_id)).continuousOn
  have hpos (x : ℝ) (_ : x ∈ Ico 0 1) : 0 < UpperRightDini g x := by
    apply lt_of_not_ge
    intro hn
    have hlt := eventually_lt_of_limsup_lt
      (show UpperRightDini g x < (1 : EReal) from hn.trans_lt zero_lt_one)
    have hb : UpperRightDini f x ≤ ((m + 1 : ℝ) : EReal) := by
      refine limsup_le_of_le (h := ?_)
      filter_upwards [hlt, self_mem_nhdsWithin] with t ht hxt
      have hp := sub_pos.mpr (mem_Ioi.mp hxt)
      change (slope g x t : EReal) < 1 at ht
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff, slope_def_field, div_lt_iff₀ hp] at ht
      rw [EReal.coe_le_coe_iff, slope_def_field, div_le_iff₀ hp]
      dsimp only [g] at ht
      nlinarith only [ht]
    rw [h x] at hb
    exact (EReal.coe_lt_top _).not_ge hb
  have hinc := theorem_7_30 hg hpos
  have h01 : g 0 < g 1 :=
    hinc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  dsimp only [g, m] at h01
  linarith

abbrev ContinuousFunctionCannotHaveEveryUpperRightDiniInfinite := @exercise_7_8_9

theorem exercise_7_8_9_example :
    ∃ f : ℝ → ℝ, (∀ x, UpperRightDini f x = ⊤) ∧ ¬ Continuous f := by
  obtain ⟨g, hd, _, _⟩ := note_201
  let f (t : ℝ) := (g t : ℝ)
  have hall (x : ℝ) : UpperRightDini f x = ⊤ := by
    by_contra hn
    obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hn)
    obtain ⟨b, hb, hs⟩ := (nhdsGT_basis x).eventually_iff.mp (eventually_lt_of_limsup_lt hr)
    obtain ⟨n, hn'⟩ := exists_nat_gt (f x + |r|)
    obtain ⟨y, hy, hy'⟩ := (hd n).inter_open_nonempty (Ioo x (min b (x + 1))) isOpen_Ioo
      (nonempty_Ioo.mpr (lt_min hb (lt_add_one x)))
    have hfy : f y = n := congrArg (fun k : ℕ => (k : ℝ)) (show g y = n from hy')
    obtain ⟨hyb, hy1⟩ := lt_min_iff.mp hy.2
    have hlt : (slope f x y : EReal) < (r : EReal) := hs ⟨hy.1, hyb⟩
    rw [EReal.coe_lt_coe_iff, slope_def_field, div_lt_iff₀ (sub_pos.mpr hy.1)] at hlt
    have hle : r * (y - x) ≤ |r| := by
      calc
        _ ≤ |r| * (y - x) := mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hy.1.le)
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (by linarith only [hy1]) (abs_nonneg _)
        _ = _ := mul_one _
    linarith only [hn', hfy, hlt, hle]
  exact ⟨f, hall, fun hc => exercise_7_8_9 hc hall⟩

abbrev DenseHeightsGiveEveryUpperRightDiniInfinite := exercise_7_8_9_example

/-- A rational slope strictly between the two values makes the point a
strict local maximum after subtraction of the corresponding linear function. -/
theorem exercise_7_8_10 (f : ℝ → ℝ) :
    {x | UpperRightDini f x < LowerLeftDini f x}.Countable := by
  refine (countable_iUnion fun q : ℚ =>
    exercise_7_5_6 (fun t => f t - (q : ℝ) * t)).mono ?_
  intro x hx
  change UpperRightDini f x < LowerLeftDini f x at hx
  obtain ⟨q, hr, hl⟩ := EReal.exists_rat_btwn_of_lt hx
  refine mem_iUnion.mpr ⟨q, ?_⟩
  change ∀ᶠ y in 𝓝[≠] x, f y - (q : ℝ) * y < f x - (q : ℝ) * x
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · filter_upwards [eventually_lt_of_lt_liminf hl, self_mem_nhdsWithin] with y h hy
    rw [EReal.coe_lt_coe_iff, slope_def_field, lt_div_iff_of_neg (sub_neg.mpr (mem_Iio.mp hy))] at h
    nlinarith only [h]
  · filter_upwards [eventually_lt_of_limsup_lt hr, self_mem_nhdsWithin] with y h hy
    rw [EReal.coe_lt_coe_iff, slope_def_field, div_lt_iff₀ (sub_pos.mpr (mem_Ioi.mp hy))] at h
    nlinarith only [h]

abbrev StrictUpperRightLowerLeftGapIsCountable := exercise_7_8_10

end Bruckner.ElementaryRealAnalysis.Chapter07
