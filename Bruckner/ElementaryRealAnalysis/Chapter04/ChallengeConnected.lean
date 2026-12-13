import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Bruckner.ElementaryRealAnalysis.Chapter04.OpenClosed
import Mathlib.Analysis.PSeries
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Topology.Order.IntermediateValue

/-! §4.7, Exercises 14–17. Finite intersections, connected subsets of the line
and a divergent series selected from an uncountable set. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter

abbrev exercise_4_7_14 {ι : Type*} (S : ι → Set ℝ) : Prop :=
  ∀ F : Finset ι, (⋂ i ∈ F, S i).Nonempty

abbrev FiniteIntersectionProperty := @exercise_4_7_14

theorem exercise_4_7_14_a {ι : Type*} (S : ι → Set ℝ)
    (hS : ∀ i, IsCompact (S i)) (hF : exercise_4_7_14 S) :
    (⋂ i, S i).Nonempty := by
  classical
  by_cases hn : Nonempty ι
  swap
  · letI : IsEmpty ι := not_nonempty_iff.mp hn
    exact ⟨0, mem_iInter.mpr fun j => isEmptyElim j⟩
  obtain ⟨i⟩ := hn
  have hfinite (F : Finset ι) : (S i ∩ ⋂ j ∈ F, S j).Nonempty := by
    obtain ⟨x, hx⟩ := hF (insert i F)
    rw [mem_iInter₂] at hx
    exact ⟨x, hx i (Finset.mem_insert_self i F),
      mem_iInter₂.mpr fun j hj => hx j (Finset.mem_insert_of_mem hj)⟩
  exact ((hS i).inter_iInter_nonempty S (fun j => (hS j).isClosed) hfinite).mono
    inter_subset_right

abbrev CompactFamilyHasCommonPoint := @exercise_4_7_14_a

theorem exercise_4_7_14_b :
    ∃ S : ℕ → Set ℝ, (∀ n, IsClosed (S n)) ∧ exercise_4_7_14 S ∧ (⋂ n, S n) = ∅ := by
  refine ⟨fun n => Ici ((n : ℝ) + 1), fun _ => isClosed_Ici, ?_, ?_⟩
  · intro F
    let N : ℕ := F.sup id
    refine ⟨(N : ℝ) + 1, mem_iInter₂.mpr fun n hn => ?_⟩
    have h : n ≤ N := Finset.le_sup (f := id) hn
    change (n : ℝ) + 1 ≤ (N : ℝ) + 1
    exact add_le_add (Nat.cast_le.mpr h) le_rfl
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have h : (n : ℝ) + 1 ≤ x := mem_iInter.mp hx n
    exact hn.not_ge ((le_add_of_nonneg_right zero_le_one).trans h)

abbrev ClosedRaysWithoutCommonPoint := exercise_4_7_14_b

abbrev exercise_4_7_15_disconnected (S : Set ℝ) : Prop :=
  ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    (S ∩ U).Nonempty ∧ (S ∩ V).Nonempty ∧ S ⊆ U ∪ V

abbrev DisconnectedRealSet := exercise_4_7_15_disconnected

/-- The book allows the empty set. Mathlib's `IsConnected` additionally requires nonemptiness. -/
abbrev exercise_4_7_15 (S : Set ℝ) : Prop := IsPreconnected S

abbrev ConnectedRealSet := exercise_4_7_15

/-- Mathlib tests disjointness on `S`. On the line, a missing point between two
members of `S` gives a pair of open sets disjoint on the whole line. -/
theorem exercise_4_7_15_iff (S : Set ℝ) :
    ConnectedRealSet S ↔ ¬ DisconnectedRealSet S := by
  constructor
  · rintro h ⟨U, V, hU, hV, hd, hSU, hSV, hcov⟩
    obtain ⟨x, _, hxU, hxV⟩ := h U V hU hV hcov hSU hSV
    exact Set.disjoint_left.mp hd hxU hxV
  · intro h
    apply isPreconnected_iff_ordConnected.mpr
    apply ordConnected_of_Ioo
    intro x hx y hy _ z hz
    by_contra hn
    apply h
    refine ⟨Iio z, Ioi z, isOpen_Iio, isOpen_Ioi, Ioi_disjoint_Iio_same.symm,
      ⟨x, hx, hz.1⟩, ⟨y, hy, hz.2⟩, ?_⟩
    intro w hw
    exact lt_or_gt_of_ne (show w ≠ z from fun he => hn (he ▸ hw))

abbrev ConnectedIffNoDisjointOpenSeparation := exercise_4_7_15_iff

theorem exercise_4_7_15_a : DisconnectedRealSet (Iio 0 ∪ Ioi 0) := by
  have hn : (-1 : ℝ) < 0 := neg_lt_zero.mpr zero_lt_one
  exact ⟨Iio 0, Ioi 0, isOpen_Iio, isOpen_Ioi, Ioi_disjoint_Iio_same.symm,
    ⟨-1, Or.inl hn, hn⟩, ⟨1, Or.inr (mem_Ioi.mpr zero_lt_one), mem_Ioi.mpr zero_lt_one⟩, Subset.rfl⟩

abbrev PuncturedRealLineDisconnected := exercise_4_7_15_a

theorem exercise_4_7_15_b (a b : ℝ) : ConnectedRealSet (Icc a b) := by
  exact isPreconnected_Icc

abbrev CompactRealIntervalConnected := exercise_4_7_15_b

theorem exercise_4_7_15_c : IsConnected (Set.univ : Set ℝ) := by
  exact isConnected_univ

abbrev RealLineConnected := exercise_4_7_15_c

theorem exercise_4_7_15_d (S : Set ℝ) (hS : IsConnected S) :
    S.OrdConnected ∧ ∃ a b : ℝ, S ∈ ({Icc a b, Ico a b, Ioc a b, Ioo a b,
      Ici a, Ioi a, Iic b, Iio b, univ} : Set (Set ℝ)) := by
  refine ⟨hS.isPreconnected.ordConnected, sInf S, sSup S, ?_⟩
  simpa only [mem_insert_iff, mem_singleton_iff, hS.nonempty.ne_empty, or_false] using
    hS.isPreconnected.mem_intervals

abbrev NonemptyConnectedRealSetIsInterval := exercise_4_7_15_d

theorem exercise_4_7_16 (S : Set ℝ) :
    IsOpen S ∧ IsClosed S ↔ S = ∅ ∨ S = univ := by
  exact and_comm.trans (example_4_13_5.2 S)

abbrev OnlyClopenSubsetsOfRealLine := exercise_4_7_16

/-- The integer multiplier selects one sign and keeps the terms away from zero.
The term `a k` has book index `k + 1`. -/
theorem exercise_4_7_17 (E : Set ℝ) (hE : ¬ E.Countable) :
    ∃ a : ℕ → ℝ, (∀ k, a k ∈ E) ∧ Function.Injective a ∧
      ¬ ∃ s, Chapter03.OrderedSum (fun k => a k / (k + 1 : ℝ)) s := by
  let S (m : ℤ) := {x ∈ E | 1 ≤ (m : ℝ) * x}
  have hcover : E ⊆ insert 0 (⋃ m : ℤ, S m) := by
    intro x hx
    rcases lt_trichotomy x 0 with hn | hz | hp
    · obtain ⟨m, hm⟩ := exists_int_le x⁻¹
      exact Or.inr (mem_iUnion.mpr ⟨m, hx,
        (inv_mul_cancel₀ hn.ne).symm.le.trans (mul_le_mul_of_nonpos_right hm hn.le)⟩)
    · exact Or.inl hz
    · obtain ⟨m, hm⟩ := exists_int_ge x⁻¹
      exact Or.inr (mem_iUnion.mpr ⟨m, hx,
        (inv_mul_cancel₀ hp.ne').symm.le.trans (mul_le_mul_of_nonneg_right hm hp.le)⟩)
  have hinf : ∃ m, (S m).Infinite := by
    by_contra h
    have hc (m : ℤ) : (S m).Countable :=
      ((Set.not_infinite (s := S m)).mp (fun hi => h ⟨m, hi⟩)).countable
    exact hE (((countable_iUnion hc).insert 0).mono hcover)
  obtain ⟨m, hm⟩ := hinf
  let f := Set.Infinite.natEmbedding (S m) hm
  let a : ℕ → ℝ := fun k => (f k).val
  refine ⟨a, fun k => (f k).property.1, fun _ _ he => f.injective (Subtype.ext he), ?_⟩
  rintro ⟨s, hs⟩
  have htop : Tendsto (fun n => ∑ k ∈ Finset.range n, (m : ℝ) * (a k / (k + 1 : ℝ)))
      atTop atTop := by
    refine tendsto_atTop_mono (fun n => Finset.sum_le_sum fun k _ => ?_)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (f k).property.2 (by positivity)
  exact not_tendsto_nhds_of_tendsto_atTop htop ((m : ℝ) * s)
    (Chapter03.theorem_3_9 hs (m : ℝ))

abbrev DistinctTermsWithDivergentHarmonicWeights := exercise_4_7_17

end Bruckner.ElementaryRealAnalysis.Chapter04
