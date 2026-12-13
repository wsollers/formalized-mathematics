import Bruckner.ElementaryRealAnalysis.Chapter08.GaugeExtensionsPartitions
import Mathlib.Tactic.SplitIfs

/-! Exercise 8.9.2 (PDF 555), with Note 239 (PDF 558). No global bound
on the integrands is needed. At a join only a cell tagged at the join
can straddle it, so cutting that cell leaves its contribution unchanged. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set GaugeBlocks

variable {f g δ γ : ℝ → ℝ} {a b c I J S : ℝ}

theorem GaugeBlocks.scaleError {r k ε : ℝ} (h : |r| < ε / (|k| + 1)) :
    |r * k| < ε := by
  have hp : 0 < |k| + 1 := by linarith [abs_nonneg k]
  have he := (lt_div_iff₀ hp).mp h
  rw [mul_add, mul_one] at he
  rw [abs_mul]
  linarith [abs_nonneg r]

theorem exercise_8_9_2_constant (hab : a < b) (k : ℝ) :
    HasGaugeIntegral (fun _ => k) a b (k * (b - a)) := by
  refine ⟨hab, fun ε hε => ⟨fun _ => 1, fun _ _ => zero_lt_one, ?_⟩⟩
  intro n x t hp _ _
  rw [TaggedSum, p510_l19, ← Finset.sum_mul, sumWidths hp, mul_comm, sub_self, abs_zero]
  exact hε

abbrev ConstantGaugeIntegralByTelescoping := @exercise_8_9_2_constant

private theorem gaugeScaled (hf : HasGaugeIntegral f a b I) (k : ℝ) :
    HasGaugeIntegral (fun z => k * f z) a b (k * I) := by
  refine ⟨hf.1, fun ε hε => ?_⟩
  have hp : 0 < |k| + 1 := by linarith [abs_nonneg k]
  obtain ⟨δ, hd, h⟩ := hf.2 _ (div_pos hε hp)
  refine ⟨δ, hd, fun n x t hx hw ht => ?_⟩
  have he : TaggedSum (fun z => k * f z) n x t = k * TaggedSum f n x t := by
    simp only [TaggedSum, p510_l19, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he, ← mul_sub, mul_comm k]
  exact scaleError (h n x t hx hw ht)

private theorem gaugeSum (hf : HasGaugeIntegral f a b I) (hg : HasGaugeIntegral g a b J) :
    HasGaugeIntegral (fun z => f z + g z) a b (I + J) := by
  refine ⟨hf.1, fun ε hε => ?_⟩
  obtain ⟨δ, hd, h⟩ := hf.2 _ (half_pos hε)
  obtain ⟨γ, hg', k⟩ := hg.2 _ (half_pos hε)
  refine ⟨fun z => min (δ z) (γ z), fun z hz => lt_min (hd z hz) (hg' z hz), ?_⟩
  intro n x t hx hw ht
  have hi := abs_lt.mp (h n x t hx (fun i hᵢ => (lt_min_iff.mp (hw i hᵢ)).1) ht)
  have hj := abs_lt.mp (k n x t hx (fun i hᵢ => (lt_min_iff.mp (hw i hᵢ)).2) ht)
  have he : TaggedSum (fun z => f z + g z) n x t =
      TaggedSum f n x t + TaggedSum g n x t := by
    simp only [TaggedSum, p510_l19, mul_add, Finset.sum_add_distrib]
  rw [he, abs_lt]
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

theorem exercise_8_9_2 (hf : HasGaugeIntegral f a b I) (hg : HasGaugeIntegral g a b J)
    (α β : ℝ) :
    HasGaugeIntegral (fun z => α * f z + β * g z) a b (α * I + β * J) :=
  gaugeSum (gaugeScaled hf α) (gaugeScaled hg β)

abbrev GaugeIntegralLinearity := @exercise_8_9_2

theorem exercise_8_9_2_mono (hf : HasGaugeIntegral f a b I) (hg : HasGaugeIntegral g a b J)
    (hle : ∀ z ∈ Icc a b, f z ≤ g z) : I ≤ J := by
  apply le_of_not_gt
  intro hji
  have hε := half_pos (sub_pos.mpr hji)
  obtain ⟨δ, hd, h⟩ := hf.2 _ hε
  obtain ⟨γ, hg', k⟩ := hg.2 _ hε
  obtain ⟨n, x, t, hx, hw, ht⟩ := p554_l35 (δ := fun z => min (δ z) (γ z)) hf.1
    (fun z hz => lt_min (hd z hz) (hg' z hz))
  have hi := abs_lt.mp (h n x t hx (fun i hᵢ => (lt_min_iff.mp (hw i hᵢ)).1) ht)
  have hj := abs_lt.mp (k n x t hx (fun i hᵢ => (lt_min_iff.mp (hw i hᵢ)).2) ht)
  have hs : TaggedSum f n x t ≤ TaggedSum g n x t := by
    apply Finset.sum_le_sum
    intro i hi'
    have hᵢ := Finset.mem_range.mp hi'
    exact mul_le_mul_of_nonneg_left (hle _ (cellSubset hx hᵢ (ht i hᵢ)))
      (sub_nonneg.mpr (hx.2.2.2 i hᵢ).le)
  linarith [hi.1, hj.2]

abbrev GaugeIntegralMonotonicity := @exercise_8_9_2_mono

private noncomputable def splice (δ γ : ℝ → ℝ) (b z : ℝ) : ℝ :=
  if z < b then min (δ z) (b - z)
  else if b < z then min (γ z) (z - b)
  else min (δ z) (γ z)

private theorem splitCell {u v z : ℝ} (hz : z ∈ Icc u v) (hw : v - u < splice δ γ b z) :
    ∃ L R, Block f δ (min u b) (min v b) L ∧ Block f γ (max u b) (max v b) R ∧
      (v - u) * f z = L + R := by
  rcases lt_trichotomy z b with h | rfl | h
  · rw [splice, if_pos h, lt_min_iff] at hw
    have hv : v ≤ b := by linarith [hw.2, hz.1]
    have hu := hz.1.trans h.le
    rw [min_eq_left hu, min_eq_left hv, max_eq_right hu, max_eq_right hv]
    exact ⟨_, _, .single hz hw.1, .nil _, (add_zero _).symm⟩
  · rw [splice, if_neg (lt_irrefl _), if_neg (lt_irrefl _), lt_min_iff] at hw
    rw [min_eq_left hz.1, min_eq_right hz.2, max_eq_right hz.1, max_eq_left hz.2]
    refine ⟨_, _, .single ⟨hz.1, le_rfl⟩ (by linarith [hz.2, hw.1]),
      .single ⟨le_rfl, hz.2⟩ (by linarith [hz.1, hw.2]), ?_⟩
    ring
  · rw [splice, if_neg h.not_gt, if_pos h, lt_min_iff] at hw
    have hu : b ≤ u := by linarith [hw.2, hz.2]
    have hv := h.le.trans hz.2
    rw [min_eq_right hu, min_eq_right hv, max_eq_left hu, max_eq_left hv]
    exact ⟨_, _, .nil _, .single hz hw.1, (zero_add _).symm⟩

private theorem splitBlock (h : Block f (splice δ γ b) a c S) :
    ∃ L R, Block f δ (min a b) (min c b) L ∧ Block f γ (max a b) (max c b) R ∧
      S = L + R := by
  induction h with
  | nil => exact ⟨_, _, .nil _, .nil _, (zero_add _).symm⟩
  | cons _ ht hw _ ih =>
    obtain ⟨L, R, hl, hr, he⟩ := splitCell (f := f) ht hw
    obtain ⟨P, Q, hp, hq, hs⟩ := ih
    refine ⟨_, _, hl.append hp, hr.append hq, ?_⟩
    rw [he, hs]
    ring

theorem exercise_8_9_2_join (hl : HasGaugeIntegral f a b I) (hr : HasGaugeIntegral f b c J) :
    HasGaugeIntegral f a c (I + J) := by
  refine blockCriterion.mpr ⟨hl.1.trans hr.1, fun ε hε => ?_⟩
  obtain ⟨δ, hd, h⟩ := (blockCriterion.mp hl).2 _ (half_pos hε)
  obtain ⟨γ, hg, k⟩ := (blockCriterion.mp hr).2 _ (half_pos hε)
  refine ⟨splice δ γ b, ?_, ?_⟩
  · intro z hz
    unfold splice
    split_ifs with h₁ h₂
    · exact lt_min (hd z ⟨hz.1, h₁.le⟩) (sub_pos.mpr h₁)
    · exact lt_min (hg z ⟨h₂.le, hz.2⟩) (sub_pos.mpr h₂)
    · exact lt_min (hd z ⟨hz.1, le_of_not_gt h₂⟩) (hg z ⟨le_of_not_gt h₁, hz.2⟩)
  · intro S hs
    obtain ⟨L, R, hL, hR, rfl⟩ := splitBlock hs
    rw [min_eq_left hl.1.le, min_eq_right hr.1.le] at hL
    rw [max_eq_right hl.1.le, max_eq_left hr.1.le] at hR
    have hi := abs_lt.mp (h L hL)
    have hj := abs_lt.mp (k R hR)
    rw [abs_lt]
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

abbrev GaugeIntegralOnAdjacentIntervals := @exercise_8_9_2_join

theorem note_239 (hf : HasGaugeIntegral f a b I) :
    (∀ g J, HasGaugeIntegral g a b J → HasGaugeIntegral (fun z => f z + g z) a b (I + J)) ∧
    (∀ c J, HasGaugeIntegral f b c J → HasGaugeIntegral f a c (I + J)) :=
  ⟨fun _ _ => gaugeSum hf, fun _ _ => exercise_8_9_2_join hf⟩

abbrev GaugeAdditionInFunctionAndInterval := @note_239

end Bruckner.ElementaryRealAnalysis.Chapter08
