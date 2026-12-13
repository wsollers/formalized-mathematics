import Bruckner.ElementaryRealAnalysis.Chapter01.SupsInfs
import Mathlib.Tactic.Choose
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Sequences

/-! §4.7, Exercises 11–13 and Note 88. Separation uses the infimum of all pairwise
distances from Exercise 1.6.23, not the Hausdorff distance. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

noncomputable section

abbrev exercise_4_7_11_definition := Chapter01.RealSetDistance
abbrev DistanceBetweenRealSets := exercise_4_7_11_definition

theorem exercise_4_7_11_a (A B : Set ℝ) (h : (A ∩ B).Nonempty) :
    DistanceBetweenRealSets A B = 0 := by
  obtain ⟨x, hxA, hxB⟩ := h
  have hg := Chapter01.exercise_1_6_23 A B ⟨x, hxA⟩ ⟨x, hxB⟩
  exact le_antisymm (hg.1 ⟨x, hxA, x, hxB, by simp⟩)
    (hg.2 (Chapter01.SupsInfs.separation_nonneg A B))

abbrev IntersectingSetsHaveZeroDistance := exercise_4_7_11_a

theorem exercise_4_7_11_b :
    ∃ A B : Set ℝ, A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧
      A ∩ B = ∅ ∧ DistanceBetweenRealSets A B = 0 := by
  let u : ℕ → ℝ := fun n => n
  let v : ℕ → ℝ := fun n => (n : ℝ) + 1 / ((n : ℝ) + 2)
  have hu : Tendsto u atTop atTop := tendsto_natCast_atTop_atTop
  have hv : Tendsto v atTop atTop :=
    tendsto_atTop_mono (f := u) (g := v)
      (fun n => le_add_of_nonneg_right (by positivity : 0 ≤ 1 / ((n : ℝ) + 2))) hu
  have closedRange (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) : IsClosed (range w) := by
    exact isClosed_range_of_not_tendsto fun l φ hφ =>
      not_tendsto_nhds_of_tendsto_atTop (hw.comp hφ.tendsto_atTop) l
  refine ⟨range u, range v, range_nonempty _, range_nonempty _, closedRange u hu,
    closedRange v hv, ?_, ?_⟩
  · apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
    change (n : ℝ) + 1 / ((n : ℝ) + 2) = (m : ℝ) at hn
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hnm : (n : ℝ) < m := by linarith
    have hsucc : n + 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hnm)
    have hreal : (n : ℝ) + 1 ≤ m := by exact_mod_cast hsucc
    linarith
  · apply (Chapter01.exercise_1_6_23 _ _ (range_nonempty u) (range_nonempty v)).unique
    refine (Chapter01.exercise_1_6_18 _ _).mpr
      ⟨mem_lowerBounds.mp (Chapter01.SupsInfs.separation_nonneg _ _), ?_⟩
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨_, ⟨u n, mem_range_self n, v n, mem_range_self n, rfl⟩, ?_⟩
    change |(n : ℝ) - ((n : ℝ) + 1 / ((n : ℝ) + 2))| < 0 + ε
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    rw [abs_sub_comm, add_sub_cancel_left, abs_of_pos hp, zero_add]
    have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    exact (one_div_lt_one_div_of_lt (by positivity) hlt).trans hn

abbrev DisjointClosedSetsCanHaveZeroDistance := exercise_4_7_11_b

theorem note_88_c (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : IsCompact A) (hB : IsClosed B) (hzero : DistanceBetweenRealSets A B = 0) :
    ∃ x y : ℕ → ℝ, (∀ n : ℕ, x n ∈ A ∧ y n ∈ B ∧ |x n - y n| < 1 / ((n : ℝ) + 1)) ∧
      ∃ z ∈ A ∩ B, ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (x ∘ k) atTop (𝓝 z) ∧ Tendsto (y ∘ k) atTop (𝓝 z) := by
  have hg := Chapter01.exercise_1_6_23 A B ha hb
  change Chapter01.RealSetDistance A B = 0 at hzero
  rw [hzero] at hg
  have hpair (n : ℕ) : ∃ a b : ℝ, a ∈ A ∧ b ∈ B ∧ |a - b| < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨a, ha', b, hb', rfl⟩, hlt⟩ :=
      ((Chapter01.exercise_1_6_18 _ _).mp hg).2 (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨a, b, ha', hb', by simpa only [zero_add] using hlt⟩
  choose x y hxy using hpair
  obtain ⟨z, hz, k, hk, hx⟩ := hA.tendsto_subseq (x := x) (fun n => (hxy n).1)
  have hd : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) :=
    squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1))
      (fun _ => dist_nonneg) (fun n => (hxy n).2.2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (y ∘ k) atTop (𝓝 z) := hx.congr_dist (hd.comp hk.tendsto_atTop)
  have hzB : z ∈ B := hB.mem_of_tendsto hy (Eventually.of_forall fun n => (hxy (k n)).2.1)
  exact ⟨x, y, hxy, z, ⟨hz, hzB⟩, k, hk, hx, hy⟩

abbrev ZeroDistancePairsHaveCommonSubsequenceLimit := note_88_c

theorem exercise_4_7_11_c (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : IsCompact A) (hB : IsClosed B) (hdis : A ∩ B = ∅) :
    0 < DistanceBetweenRealSets A B := by
  have hnonneg : 0 ≤ DistanceBetweenRealSets A B :=
    (Chapter01.exercise_1_6_23 A B ha hb).2 (Chapter01.SupsInfs.separation_nonneg A B)
  apply lt_of_le_of_ne hnonneg
  intro he
  obtain ⟨_, _, _, z, hz, _⟩ := note_88_c A B ha hb hA hB he.symm
  exact (show (A ∩ B).Nonempty from ⟨z, hz⟩).ne_empty hdis

abbrev PositiveSeparationOfCompactAndClosedSets := exercise_4_7_11_c

theorem note_88_b (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : IsClosed A) (hB : IsClosed B) (hdis : A ∩ B = ∅)
    (hzero : DistanceBetweenRealSets A B = 0) :
    ¬ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B := by
  constructor
  · intro h
    have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hA, h⟩
    exact (exercise_4_7_11_c A B ha hb hc hB hdis).ne' hzero
  · intro h
    have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hB, h⟩
    have hsym : DistanceBetweenRealSets B A = DistanceBetweenRealSets A B := by
      unfold DistanceBetweenRealSets exercise_4_7_11_definition Chapter01.RealSetDistance
        Chapter01.exercise_1_6_23_definition Chapter01.SupsInfs.separations
      apply congrArg sInf
      exact image2_comm (fun a b : ℝ => abs_sub_comm a b)
    exact (exercise_4_7_11_c B A hb ha hc hA ((inter_comm B A).trans hdis)).ne'
      (hsym.trans hzero)

abbrev BothZeroSeparatedDisjointClosedSetsAreUnbounded := note_88_b

theorem exercise_4_7_12 (E : Set ℝ) (hE : IsClosed E) :
    ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n)) ∧ E = ⋂ n : ℕ, G (n + 1) := by
  obtain ⟨F, hF, _, hu, _⟩ := hE.isOpen_compl.exists_iUnion_isClosed
  refine ⟨fun n => (F (n - 1))ᶜ, fun n => (hF _).isOpen_compl, ?_⟩
  simp only [Nat.add_sub_cancel, ← compl_iUnion, hu, compl_compl]

abbrev ClosedSetIsIntersectionOfOpenSequence := exercise_4_7_12

theorem exercise_4_7_13 (E : Set ℝ) (hE : IsOpen E) :
    ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ E = ⋃ n : ℕ, F (n + 1) := by
  obtain ⟨F, hF, _, hu, _⟩ := hE.exists_iUnion_isClosed
  refine ⟨fun n => F (n - 1), fun n => hF _, ?_⟩
  simp only [Nat.add_sub_cancel, hu]

abbrev OpenSetIsUnionOfClosedSequence := exercise_4_7_13

end

end Bruckner.ElementaryRealAnalysis.Chapter04
