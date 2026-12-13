import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! §5.10. Exercises 12 and 13: exact multiplicities on the whole real line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set

noncomputable section

/- A positive excursion between zeros crosses an intermediate level twice.
Surjectivity forces a third crossing outside the interval. -/
private theorem twoFibersForbidExcursion {f : ℝ → ℝ} (hf : Continuous f)
    (htwo : ∀ y : ℝ, {x | f x = y}.ncard = 2) {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (ha : f a = 0) (hb : f b = 0) (hc : 0 < f c) :
    False := by
  obtain ⟨t, ht, htc⟩ := exists_between hc
  have hat : f a < t := by rwa [ha]
  have hbt : f b < t := by rwa [hb]
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Ioo hac.le hf.continuousOn ⟨hat, htc⟩
  obtain ⟨v, hv, hfv⟩ := intermediate_value_Ioo' hcb.le hf.continuousOn ⟨hbt, htc⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hf.continuousOn
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (s := {x | f x = M + 1})
    (by rw [htwo]; norm_num)
  change f z = M + 1 at hz
  have hcM : f c ≤ M := hM (mem_image_of_mem f ⟨hac.le, hcb.le⟩)
  have htz : t < f z := by linarith
  have outside : ∃ w, (w < a ∨ b < w) ∧ f w = t := by
    rcases lt_or_ge z a with hza | haz
    · obtain ⟨w, hw, hfw⟩ := intermediate_value_Ioo' hza.le hf.continuousOn ⟨hat, htz⟩
      exact ⟨w, Or.inl hw.2, hfw⟩
    have hbz : b < z := by
      refine lt_of_not_ge fun hzb => ?_
      have : f z ≤ M := hM (mem_image_of_mem f ⟨haz, hzb⟩)
      linarith
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Ioo hbz.le hf.continuousOn ⟨hbt, htz⟩
    exact ⟨w, Or.inr hw.1, hfw⟩
  obtain ⟨w, hw, hfw⟩ := outside
  have hfin := Set.finite_of_ncard_pos (s := {x | f x = t}) (by rw [htwo]; norm_num)
  have hmore := (Set.two_lt_ncard_iff hfin).mpr
    ⟨u, v, w, hfu, hfv, hfw, (hu.2.trans hv.1).ne,
      by rcases hw with h | h <;> intro he <;> linarith [hu.1, hu.2],
      by rcases hw with h | h <;> intro he <;> linarith [hv.1, hv.2]⟩
  rw [htwo] at hmore
  exact (lt_irrefl 2) hmore

theorem exercise_5_10_12 :
    ¬ ∃ f : ℝ → ℝ, Continuous f ∧ ∀ y : ℝ, {x | f x = y}.ncard = 2 := by
  rintro ⟨f, hf, htwo⟩
  have zeros : ∃ a b : ℝ, a < b ∧ {x | f x = 0} = {a, b} := by
    obtain ⟨a, b, hab, h⟩ := Set.ncard_eq_two.mp (htwo 0)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, h⟩
    · exact ⟨b, a, hgt, h.trans (Set.pair_comm a b)⟩
  obtain ⟨a, b, hab, h⟩ := zeros
  have hz (x : ℝ) : f x = 0 ↔ x = a ∨ x = b := by
    change x ∈ {t | f t = 0} ↔ _
    rw [h, mem_insert_iff, mem_singleton_iff]
  have ha := (hz a).mpr (Or.inl rfl)
  have hb := (hz b).mpr (Or.inr rfl)
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : f c ≠ 0 := fun he => ((hz c).mp he).elim hac.ne' hcb.ne
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have htwo' (y : ℝ) : {x | -f x = y}.ncard = 2 := by
      simpa only [neg_eq_iff_eq_neg] using htwo (-y)
    exact twoFibersForbidExcursion (f := fun x => -f x) hf.neg htwo' hac hcb
      (by simp [ha]) (by simp [hb]) (neg_pos.mpr hneg)
  · exact twoFibersForbidExcursion hf htwo hac hcb ha hb hpos

abbrev NoContinuousExactlyTwoToOneMap := exercise_5_10_12

/- Add a periodic correction to the identity. On each unit interval the
result runs from the lower endpoint to the upper, back down, and up again. -/
private def lapCorrection (t : ℝ) : ℝ :=
  max (2 * t - 2) (min (2 * t) (2 - 4 * t))

private def threeLap (x : ℝ) : ℝ := x + lapCorrection (Int.fract x)

private theorem lapCorrection_endpoints : lapCorrection 0 = lapCorrection 1 := by
  norm_num [lapCorrection, max_def, min_def]

private theorem continuous_threeLap : Continuous threeLap := by
  have h : Continuous lapCorrection := by unfold lapCorrection; fun_prop
  exact continuous_id.add (h.continuousOn.comp_fract'' lapCorrection_endpoints)

private theorem lapCorrection_pieces (t : ℝ) :
    lapCorrection t =
      if 3 * t ≤ 1 then 2 * t else if 3 * t ≤ 2 then 2 - 4 * t else 2 * t - 2 := by
  unfold lapCorrection
  split_ifs
  · rw [min_eq_left, max_eq_right] <;> linarith
  · rw [min_eq_right, max_eq_right] <;> linarith
  · rw [min_eq_right, max_eq_left] <;> linarith

private theorem threeLap_on_cell {n : ℤ} {x : ℝ} (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    threeLap x = x + lapCorrection (x - n) := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · have hfloor : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hx.1, h⟩
    rw [threeLap, Int.fract, hfloor]
  · have he : x = ((n + 1 : ℤ) : ℝ) := by simpa only [Int.cast_add, Int.cast_one] using h
    rw [threeLap, he, Int.fract_intCast, Int.cast_add, Int.cast_one, add_sub_cancel_left,
      lapCorrection_endpoints]

private theorem threeLap_graph (x y : ℝ) :
    threeLap x = y ↔ ∃ n : ℤ, (n : ℝ) ≤ y ∧ y ≤ (n : ℝ) + 1 ∧
      (3 * x = 2 * (n : ℝ) + y ∨ 3 * x = 4 * (n : ℝ) + 2 - y ∨
        3 * x = 2 * (n : ℝ) + y + 2) := by
  constructor
  · intro h
    have hx₀ := Int.floor_le x
    have hx₁ := Int.lt_floor_add_one x
    refine ⟨⌊x⌋, ?_⟩
    rw [threeLap, Int.fract, lapCorrection_pieces] at h
    split_ifs at h
    · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, by linarith, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨by linarith, by linarith, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨n, hy₀, hy₁, hx⟩
    have hcell : x ∈ Icc (n : ℝ) ((n : ℝ) + 1) := by
      rcases hx with h | h | h <;> constructor <;> linarith
    rw [threeLap_on_cell hcell, lapCorrection_pieces]
    rcases hx with h | h | h <;> split_ifs <;> linarith

private theorem threeLap_interior_count {n : ℤ} {y : ℝ}
    (hy₀ : (n : ℝ) < y) (hy₁ : y < (n : ℝ) + 1) :
    {x | threeLap x = y}.ncard = 3 := by
  refine Set.ncard_eq_three.mpr
    ⟨(2 * (n : ℝ) + y) / 3, (4 * (n : ℝ) + 2 - y) / 3, (2 * (n : ℝ) + y + 2) / 3,
      by intro h; linarith, by intro h; linarith, by intro h; linarith, ?_⟩
  ext x
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff, threeLap_graph]
  constructor
  · rintro ⟨m, hm₀, hm₁, hx⟩
    have hn : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hy₀.le, hy₁⟩
    have hm : y < (m : ℝ) + 1 := by
      refine lt_of_le_of_ne hm₁ fun he => ?_
      have hi : y = ((m + 1 : ℤ) : ℝ) := by simpa only [Int.cast_add, Int.cast_one] using he
      have hfloor : (⌊y⌋ : ℝ) = y := by rw [hi, Int.floor_intCast]
      rw [hn] at hfloor
      exact hy₀.ne hfloor
    have hfloor : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨hm₀, hm⟩
    rw [hfloor.symm.trans hn] at hx
    rcases hx with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · intro hx
    refine ⟨n, hy₀.le, hy₁.le, ?_⟩
    rcases hx with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith

/- At an integer the two adjacent cells each contribute a turning point,
and their common endpoint is a single additional solution. -/
private theorem threeLap_integer_count (n : ℤ) :
    {x | threeLap x = (n : ℝ)}.ncard = 3 := by
  refine Set.ncard_eq_three.mpr
    ⟨(n : ℝ) - 2 / 3, (n : ℝ), (n : ℝ) + 2 / 3,
      by intro h; linarith, by intro h; linarith, by intro h; linarith, ?_⟩
  ext x
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff, threeLap_graph]
  constructor
  · rintro ⟨m, hm₀, hm₁, hx⟩
    rcases lt_or_eq_of_le hm₁ with hlt | he
    · have hfloor : ⌊(n : ℝ)⌋ = m := Int.floor_eq_iff.mpr ⟨hm₀, hlt⟩
      rw [Int.floor_intCast] at hfloor
      subst m
      rcases hx with h | h | h
      · right; left; linarith
      · right; right; linarith
      · right; right; linarith
    · rcases hx with h | h | h
      · left; linarith
      · left; linarith
      · right; left; linarith
  · rintro (h | h | h)
    · refine ⟨n - 1, ?_⟩
      rw [Int.cast_sub, Int.cast_one]
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact ⟨n, le_rfl, by linarith, Or.inl (by linarith)⟩
    · exact ⟨n, le_rfl, by linarith, Or.inr (Or.inr (by linarith))⟩

theorem exercise_5_10_13 :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ y : ℝ, {x | f x = y}.ncard = 3 := by
  refine ⟨threeLap, continuous_threeLap, fun y => ?_⟩
  rcases lt_or_eq_of_le (Int.floor_le y) with h | h
  · exact threeLap_interior_count h (Int.lt_floor_add_one y)
  · simpa only [h] using threeLap_integer_count ⌊y⌋

abbrev ContinuousExactlyThreeToOneMapExists := exercise_5_10_13

end

end Bruckner.ElementaryRealAnalysis.Chapter05
