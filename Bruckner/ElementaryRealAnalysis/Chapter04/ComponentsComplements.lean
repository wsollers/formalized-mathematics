import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exercises 4.3.19–20. The first counting point is 1. Reciprocation reverses
the ends of each bounded gap; the two exterior rays require separate treatment. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

private theorem between_counting_points (x : ℝ) :
    (1 ≤ x ∧ x ∉ CountingPoints) ↔
      ∃ n : ℕ, x ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2) := by
  constructor
  · rintro ⟨h1, hx⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.mpr h1).ne'
    have hl := Nat.floor_le (zero_le_one.trans h1)
    have hu := Nat.lt_floor_add_one x
    rw [hn, Nat.cast_succ] at hl hu
    exact ⟨n, hl.lt_of_ne (fun he => hx ⟨n, he⟩), by linarith⟩
  · rintro ⟨n, hl, hu⟩
    refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
    rintro ⟨m, hm⟩
    change (m : ℝ) + 1 = x at hm
    have hnm : (n : ℝ) < m := by linarith
    have hmn : (m : ℝ) < ((n + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; linarith
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.cast_lt.mp hnm))) (Nat.cast_lt.mp hmn)

theorem exercise_4_3_19 :
    IsOpen CountingPointsᶜ ∧ ComponentIntervals CountingPointsᶜ =
      insert (Iio 1) (range fun n : ℕ => Ioo ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
  let I := fun n : ℕ => Ioo ((n : ℝ) + 1) ((n : ℝ) + 2)
  have hu : ⋃₀ insert (Iio 1) (range I) = CountingPointsᶜ := by
    rw [sUnion_insert, sUnion_range]
    ext x
    rw [mem_union, mem_Iio, mem_iUnion, mem_compl_iff]
    constructor
    · rintro (hlt | h)
      · rintro ⟨n, rfl⟩
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · exact ((between_counting_points x).mpr h).2
    · intro hx
      rcases lt_or_ge x 1 with h | h
      · exact Or.inl h
      · exact Or.inr ((between_counting_points x).mp ⟨h, hx⟩)
  have hi : ∀ J ∈ insert (Iio 1) (range I), J.Nonempty ∧ IsOpen J ∧ J.OrdConnected := by
    intro J hJ
    rcases mem_insert_iff.mp hJ with rfl | ⟨n, rfl⟩
    · exact ⟨nonempty_Iio, isOpen_Iio, ordConnected_Iio⟩
    · exact ⟨nonempty_Ioo.mpr (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2), isOpen_Ioo,
        ordConnected_Ioo⟩
  have hd : (range I).Pairwise Disjoint := by
    apply ComponentProof.disjoint_range
    intro i j hij
    have h : ((i + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr hij
    rw [Nat.cast_add, Nat.cast_one] at h
    exact Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.2, hy.1]
  refine ⟨hu ▸ isOpen_sUnion (fun J h => (hi J h).2.1), p254_l16 hi (hd.insert_of_symm ?_) hu⟩
  rintro _ ⟨n, rfl⟩ _
  exact Set.disjoint_left.mpr fun x hx hy => by
    change x < 1 at hx
    linarith [hy.1, Nat.cast_nonneg (α := ℝ) n]

abbrev ComponentsOffCountingPoints := exercise_4_3_19

theorem exercise_4_3_20 :
    let F : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))
    IsClosed F ∧ ComponentIntervals Fᶜ =
      insert (Iio 0) (insert (Ioi 1)
        (range fun n : ℕ => Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)))) := by
  let F : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))
  let I := fun n : ℕ => Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  let S := insert (Iio (0 : ℝ)) (insert (Ioi 1) (range I))
  have h1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := by
    intro n
    exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hF : F ⊆ Icc 0 1 := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨n, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by positivity, h1 n⟩
  have hI : ∀ n, I n ⊆ Ioo 0 1 := by
    intro n x hx
    exact ⟨lt_trans (by positivity : 0 < 1 / ((n : ℝ) + 2)) hx.1, hx.2.trans_le (h1 n)⟩
  have hinv : ∀ x : ℝ, 0 < x → (x ∉ F ↔ 1 / x ∉ CountingPoints) := by
    intro x hx
    constructor
    · rintro h ⟨n, hn⟩
      change (n : ℝ) + 1 = 1 / x at hn
      exact h (mem_insert_iff.mpr (Or.inr ⟨n, by dsimp only; rw [hn, one_div_one_div]⟩))
    · intro h hmem
      rcases mem_insert_iff.mp hmem with he | ⟨n, rfl⟩
      · exact hx.ne' he
      · exact h ⟨n, (one_div_one_div _).symm⟩
  have gap : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      x ∈ I n ↔ 1 / x ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2) := by
    intro x hx n
    have h1' : 0 < (n : ℝ) + 1 := by positivity
    have h2' : 0 < (n : ℝ) + 2 := by positivity
    exact (and_congr (one_div_lt h2' hx) (lt_one_div hx h1')).trans and_comm
  have hu : ⋃₀ S = Fᶜ := by
    dsimp only [S]
    rw [sUnion_insert, sUnion_insert, sUnion_range]
    ext x
    rw [mem_union, mem_Iio, mem_union, mem_Ioi, mem_iUnion, mem_compl_iff]
    constructor
    · rintro (hx | hx | ⟨n, hn⟩)
      · exact fun h => hx.not_ge (hF h).1
      · exact fun h => hx.not_ge (hF h).2
      · have hp := (hI n hn).1
        exact (hinv x hp).mpr ((between_counting_points (1 / x)).mpr
          ⟨n, (gap x hp n).mp hn⟩).2
    · intro hx
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl h
      rcases lt_or_ge 1 x with h' | h'
      · exact Or.inr (Or.inl h')
      have hp : 0 < x := h.lt_of_ne (fun he => hx (he ▸ (show (0 : ℝ) ∈ F from
        mem_insert _ _)))
      obtain ⟨n, hn⟩ := (between_counting_points (1 / x)).mp
        ⟨one_le_one_div hp h', (hinv x hp).mp hx⟩
      exact Or.inr (Or.inr ⟨n, (gap x hp n).mpr hn⟩)
  have hi : ∀ J ∈ S, J.Nonempty ∧ IsOpen J ∧ J.OrdConnected := by
    intro J hJ
    rcases mem_insert_iff.mp hJ with rfl | h
    · exact ⟨nonempty_Iio, isOpen_Iio, ordConnected_Iio⟩
    rcases mem_insert_iff.mp h with rfl | ⟨n, rfl⟩
    · exact ⟨nonempty_Ioi, isOpen_Ioi, ordConnected_Ioi⟩
    · have hn : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact ⟨nonempty_Ioo.mpr hn, isOpen_Ioo, ordConnected_Ioo⟩
  have hd : (range I).Pairwise Disjoint := by
    apply ComponentProof.disjoint_range
    intro i j hij
    have h : ((i + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr hij
    rw [Nat.cast_add, Nat.cast_one] at h
    have h' : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact Set.disjoint_left.mpr fun _ hx hy => hx.1.not_ge (hy.2.le.trans h')
  have hd' : (insert (Ioi 1) (range I)).Pairwise Disjoint := by
    refine hd.insert_of_symm ?_
    rintro _ ⟨n, rfl⟩ _
    exact Set.disjoint_left.mpr fun _ hx hy => (hI n hy).2.not_ge (le_of_lt hx)
  have ho : IsOpen Fᶜ := hu ▸ isOpen_sUnion (fun J h => (hi J h).2.1)
  refine ⟨isOpen_compl_iff.mp ho, p254_l16 hi (hd'.insert_of_symm ?_) hu⟩
  intro J hJ _
  rcases mem_insert_iff.mp hJ with rfl | ⟨n, rfl⟩
  · exact Set.disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge (le_of_lt (lt_trans zero_lt_one (mem_Ioi.mp hy)))) (mem_Iio.mp hx)
  · exact Set.disjoint_left.mpr fun _ hx hy => (hI n hy).1.not_ge (le_of_lt hx)

abbrev ClosedReciprocalsAndComplementComponents := exercise_4_3_20

end Bruckner.ElementaryRealAnalysis.Chapter04
