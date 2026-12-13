import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamplesSpikes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Example 8.14, PDF 536:4–6. One large point per cell does not imply
one cell per large point. The printed numerical bound is nevertheless
valid: only the right endpoint can have height greater than one half. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set

local notation "D" => Chapter05.DirichletOnUnitInterval

private theorem spikeOne : D 1 = 1 := by
  have h := p535_l16.2.2 1 (by norm_num)
  norm_num at h
  exact h

private theorem spikeHalf : D (1 / 2) = 1 / 2 := by
  have h := p535_l16.2.2 (1 / 2) (by norm_num)
  have hd : (1 / 2 : ℚ).den = 2 := by norm_num
  rw [hd] at h
  norm_num at h
  exact h

private theorem aboveThird {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (h : 1 / 3 < D z) :
    z = 1 ∨ z = 1 / 2 := by
  obtain ⟨⟨q, rfl⟩, hne⟩ :=
    (Chapter05.p319_l20_corrected z).2.mp (lt_trans (by norm_num) h)
  rw [p535_l16.2.2 q hne] at h
  have hd : (q.den : ℝ) < 3 :=
    lt_of_not_ge fun hge => h.not_ge (one_div_le_one_div_of_le (by norm_num) hge)
  have hd' : q.den < 3 := by exact_mod_cast hd
  have he : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
      congrArg (fun r : ℚ => (r : ℝ)) (Rat.mul_den_eq_num q)
  have hn : 0 < (q.num : ℝ) := by
    rw [← he]
    exact mul_pos (lt_of_le_of_ne hz.1 hne.symm) (Nat.cast_pos.mpr q.den_pos)
  have hu : (q.num : ℝ) ≤ q.den := by
    rw [← he]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hz.2
  have hn' : 0 < q.num := by exact_mod_cast hn
  have hu' : q.num ≤ (q.den : ℤ) := by exact_mod_cast hu
  rcases (show q.den = 1 ∧ q.num = 1 ∨ q.den = 2 ∧ q.num = 1 ∨ q.den = 2 ∧ q.num = 2
      from by omega) with ⟨hd, hn⟩ | ⟨hd, hn⟩ | ⟨hd, hn⟩
  · left; norm_num [hd, hn] at he; exact he
  · right; norm_num [hd, hn] at he; linarith
  · left; norm_num [hd, hn] at he; linarith

/-- With ε = 1, q₀ = 3, δ₁ = 1/5 and δ = 3/20 the two separated
points are 1/2 and 1. Three cells use them, even on a uniform mesh. -/
theorem p536_l05_counterexample :
    ∃ (E : Finset ℝ) (x t : ℕ → ℝ),
      (∀ z : ℝ, z ∈ E ↔ z ∈ Icc (0 : ℝ) 1 ∧ 1 / 3 < D z) ∧
      (∀ z ∈ E, ∀ y ∈ E, z ≠ y → 2 * (1 / 5 : ℝ) < |z - y|) ∧
      (3 / 20 : ℝ) < 1 / 5 ∧ (E.card : ℝ) * (3 / 20) < 1 / 2 ∧
      IntervalPartition 0 1 8 x ∧ MeshBelow 8 x (3 / 20) ∧ TagsOn 8 x t ∧
      E.card < ((Finset.range 8).filter fun i => t i ∈ E).card := by
  let E : Finset ℝ := {1, 1 / 2}
  let x (i : ℕ) := (i : ℝ) / 8
  let t (i : ℕ) := if i = 4 then x i else x (i + 1)
  have hw (i : ℕ) : x (i + 1) - x i = 1 / 8 := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  have hp : IntervalPartition 0 1 8 x := by
    refine ⟨by decide, by norm_num [x], by norm_num [x], ?_⟩
    intro i _
    rw [← sub_pos, hw]
    norm_num
  have hcard : E.card = 2 := Finset.card_pair_eq_two_iff.mpr (by norm_num)
  refine ⟨E, x, t, ?_, ?_, by norm_num, by rw [hcard]; norm_num, hp, ?_, ?_, ?_⟩
  · intro z
    simp only [E, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · rw [spikeOne]
        norm_num [mem_Icc]
      · rw [spikeHalf]
        norm_num [mem_Icc]
    exact fun h => aboveThird h.1 h.2
  · simp only [E, Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl) y (rfl | rfl) <;> norm_num
  · intro i _
    rw [hw]
    norm_num
  · intro i hi
    dsimp [t]
    split
    · exact leftTags hp i hi
    · exact rightTags hp i hi
  · rw [hcard, Finset.two_lt_card_iff]
    refine ⟨3, 4, 7, ?_, ?_, ?_, by decide, by decide, by decide⟩ <;>
      norm_num [Finset.mem_filter, E, t, x]

abbrev TwoSeparatedSpikesCanTagThreeCells := p536_l05_counterexample

variable {n : ℕ} {x t : ℕ → ℝ} {δ : ℝ}

theorem p536_l05_corrected (hp : IntervalPartition 0 1 n x) (ht : TagsOn n x t)
    (hδ : 0 < δ) (hm : MeshBelow n x δ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    let S := (Finset.range n).filter fun i => t i = z
    S.card ≤ 2 ∧ (z = 1 → S.card ≤ 1) ∧
      (∑ i ∈ S, (x (i + 1) - x i) * D (t i)) ≤ δ := by
  let S := (Finset.range n).filter fun i => t i = z
  have hx : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hp.2.2.2
  have hmem (i : ℕ) (hi : i ∈ S) : i < n ∧ z ∈ Icc (x i) (x (i + 1)) := by
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp hi, he ▸ ht i (Finset.mem_range.mp hi)⟩
  have hadj (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) : i ≤ j + 1 := by
    obtain ⟨hi', hzi⟩ := hmem i hi
    obtain ⟨hj', hzj⟩ := hmem j hj
    exact le_of_not_gt fun h =>
      (hx (Nat.succ_le_of_lt hj') hi'.le h).not_ge (hzi.1.trans hzj.2)
  have htwo : S.card ≤ 2 := by
    apply le_of_not_gt
    intro hc
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hc
    have h₁ := hadj i j hi hj
    have h₂ := hadj j i hj hi
    have h₃ := hadj i k hi hk
    have h₄ := hadj k i hk hi
    have h₅ := hadj j k hj hk
    have h₆ := hadj k j hk hj
    omega
  have hone (he : z = 1) : S.card ≤ 1 := by
    have hr (i : ℕ) (hi : i ∈ S) : x (i + 1) = 1 := by
      obtain ⟨hi', hzi⟩ := hmem i hi
      exact le_antisymm (cellSubset hp hi' (rightTags hp i hi')).2 (he ▸ hzi.2)
    refine Finset.card_le_one.mpr fun i hi j hj => Nat.succ.inj ?_
    exact hx.injOn (Nat.succ_le_of_lt (hmem i hi).1) (Nat.succ_le_of_lt (hmem j hj).1)
      ((hr i hi).trans (hr j hj).symm)
  have hweight : (S.card : ℝ) * D z ≤ 1 := by
    by_cases he : z = 1
    · rw [he, spikeOne, mul_one]
      exact_mod_cast hone he
    have hhalf : D z ≤ 1 / 2 := by
      rcases le_or_gt (D z) (1 / 3) with h | h
      · linarith
      rw [(aboveThird hz h).resolve_left he, spikeHalf]
    have hc : (S.card : ℝ) ≤ 2 := by exact_mod_cast htwo
    exact (mul_le_mul hc hhalf (Chapter05.p319_l20_corrected z).1 (by norm_num)).trans
      (by norm_num)
  refine ⟨htwo, hone, ?_⟩
  calc
    (∑ i ∈ S, (x (i + 1) - x i) * D (t i)) ≤ ∑ _i ∈ S, δ * D z := by
      apply Finset.sum_le_sum
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
      exact mul_le_mul_of_nonneg_right (hm i (hmem i hi).1).le
        (Chapter05.p319_l20_corrected z).1
    _ = δ * ((S.card : ℝ) * D z) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ δ := mul_le_of_le_one_right hδ.le hweight

abbrev RepeatedDirichletTagContributesAtMostOneMeshWidth := @p536_l05_corrected

theorem p536_l05_bound (hp : IntervalPartition 0 1 n x) (ht : TagsOn n x t)
    (hδ : 0 < δ) (hm : MeshBelow n x δ) {E : Finset ℝ} (hE : (E : Set ℝ) ⊆ Icc 0 1) :
    (∑ i ∈ Finset.range n with t i ∈ E, (x (i + 1) - x i) * D (t i)) ≤
      (E.card : ℝ) * δ := by
  rw [← Finset.sum_fiberwise_eq_sum_filter (Finset.range n) E t]
  calc
    _ ≤ ∑ _z ∈ E, δ :=
      Finset.sum_le_sum fun z hz => (p536_l05_corrected hp ht hδ hm (hE hz)).2.2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

abbrev LargeDirichletTagsContributeAtMostCardTimesMesh := @p536_l05_bound

end Bruckner.ElementaryRealAnalysis.Chapter08
