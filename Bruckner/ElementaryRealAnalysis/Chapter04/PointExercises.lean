import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

/-! ## §4.2 — Exercises 1–13

The four entries in each classification are the interior, derived set, isolated
points and frontier, in that order. The first reciprocal is 1. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology Real

noncomputable section

private theorem notAccOfAvoidingTail {u : ℕ → ℝ} {x : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 x) (ht : ∀ᶠ n in atTop, u n ∉ U) : x ∉ derivedSet (range u) := by
  intro hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  apply Set.Infinite.of_accPt ((mem_derivedSet.mp hx).nhds_inter hU)
  apply ((finite_lt_nat N).image u).subset
  rintro _ ⟨hy, n, rfl⟩
  exact ⟨n, lt_of_not_ge fun hn => hN n hn hy, rfl⟩

private theorem derivedOfOpen {E : Set ℝ} (h : IsOpen E) : derivedSet E = closure E := by
  exact (derivedSet_closure E).symm.trans (perfect_iff_eq_derivedSet.mp h.perfect_closure).symm

private theorem derivedOfDense {E : Set ℝ} (h : Dense E) : derivedSet E = univ := by
  rw [← derivedSet_closure, h.closure_eq, derivedOfOpen isOpen_univ, closure_univ]

private theorem absentClosurePoint {E : Set ℝ} {x : ℝ} (h : x ∈ closure E) (hx : x ∉ E) :
    x ∈ derivedSet E ∧ x ∉ interior E ∧ x ∈ frontier E := by
  have hi : x ∉ interior E := fun h' => hx (interior_subset h')
  refine ⟨?_, hi, h, hi⟩
  rw [closure_eq_self_union_derivedSet] at h
  exact (mem_or_mem_of_mem_union h).resolve_left hx

private theorem zeroNotReciprocal :
    (0 : ℝ) ∉ range (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  rintro ⟨n, hn⟩
  exact (one_div_pos.mpr (show 0 < (n : ℝ) + 1 from n.cast_add_one_pos)).ne' hn

theorem exercise_4_2_1_a :
    let E := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
    interior E = ∅ ∧ derivedSet E = {0} ∧ E \ derivedSet E = E ∧
      frontier E = insert 0 E := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hlim : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : interior (range u) = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr ((countable_range u).dense_compl ℝ)
  have hd : derivedSet (range u) = {0} := by
    apply Subset.antisymm
    · intro x hx
      apply mem_singleton_iff.mpr
      by_contra h
      obtain ⟨U, V, hU, hV, hdj⟩ := t2_separation_nhds h
      exact notAccOfAvoidingTail (u := u) hU
        ((hlim.eventually hV).mono fun _ hv hu => Set.disjoint_left.mp hdj hu hv) hx
    · have hc : (0 : ℝ) ∈ closure (range u) :=
        mem_closure_iff_seq_limit.mpr ⟨u, fun n => mem_range_self n, hlim⟩
      exact singleton_subset_iff.mpr (absentClosurePoint hc zeroNotReciprocal).1
  refine ⟨hi, hd, ?_, ?_⟩
  · rw [hd, sdiff_singleton_eq_self zeroNotReciprocal]
  · rw [frontier, hi, sdiff_empty, closure_eq_self_union_derivedSet, hd, union_singleton]

abbrev ReciprocalPointClasses := exercise_4_2_1_a

theorem exercise_4_2_1_b :
    let S := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
    let E := insert 0 S
    interior E = ∅ ∧ derivedSet E = {0} ∧ E \ derivedSet E = S ∧ frontier E = E := by
  let S := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
  have hS : derivedSet S = {0} := exercise_4_2_1_a.2.1
  have hc : closure S = insert 0 S := by
    rw [closure_eq_self_union_derivedSet, hS, union_singleton]
  have hi : interior (insert 0 S) = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr (((countable_range _).insert 0).dense_compl ℝ)
  have hd : derivedSet (insert 0 S) = {0} := by rw [← hc, derivedSet_closure, hS]
  refine ⟨hi, hd, ?_, ?_⟩
  · rw [hd, insert_sdiff_self_of_notMem zeroNotReciprocal]
  · rw [frontier, hi, sdiff_empty, ← hc, closure_closure]

abbrev ReciprocalsWithZeroPointClasses := exercise_4_2_1_b

/-- Removing countably many points from a regular closed region leaves it
dense in that region. If the remainder is open, the removed points are its frontier. -/
private theorem openWithHoles {E C T : Set ℝ} (ho : IsOpen E)
    (hr : closure (interior C) = C) (ht : T.Countable) (hs : T ⊆ C) (he : E = C \ T) :
    interior E = E ∧ derivedSet E = C ∧ E \ derivedSet E = ∅ ∧ frontier E = T := by
  have hsub : E ⊆ C := he.symm ▸ sdiff_subset
  have hc : closure E = C := by
    apply Subset.antisymm
    · apply closure_minimal hsub
      rw [← hr]
      exact isClosed_closure
    · have h : interior C ⊆ closure (interior C ∩ Tᶜ) :=
        (ht.dense_compl ℝ).open_subset_closure_inter isOpen_interior
      calc
        C = closure (interior C) := hr.symm
        _ ⊆ closure E := by
          apply closure_minimal _ isClosed_closure
          apply h.trans
          apply closure_mono
          rw [he]
          exact fun _ hx => ⟨interior_subset hx.1, hx.2⟩
  have hd := (derivedOfOpen ho).trans hc
  refine ⟨ho.interior_eq, hd, ?_, ?_⟩
  · rw [hd]
    exact Set.sdiff_eq_empty.mpr hsub
  · rw [ho.frontier_eq, hc, he, Set.sdiff_sdiff_cancel_left hs]

theorem exercise_4_2_1_c :
    let E := ⋃ n : ℕ, Ioo (n : ℝ) ((n : ℝ) + 1)
    interior E = E ∧ derivedSet E = Ici 0 ∧ E \ derivedSet E = ∅ ∧
      frontier E = range ((↑) : ℕ → ℝ) := by
  refine openWithHoles (isOpen_iUnion fun _ => isOpen_Ioo)
    (by rw [interior_Ici, closure_Ioi]) (countable_range _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  · ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      refine ⟨(Nat.cast_nonneg n).trans hn.1.le, ?_⟩
      rintro ⟨k, rfl⟩
      have hl : n < k := Nat.cast_lt.mp hn.1
      have hu : (k : ℝ) < ↑(n + 1) := by simpa only [Nat.cast_add, Nat.cast_one] using hn.2
      exact hl.not_ge (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hu))
    · rintro ⟨hx, hnot⟩
      exact mem_iUnion.mpr ⟨⌊x⌋₊, lt_of_le_of_ne (Nat.floor_le hx)
        (fun h => hnot ⟨⌊x⌋₊, h⟩), Nat.lt_floor_add_one x⟩

abbrev ConsecutiveUnitIntervalPointClasses := exercise_4_2_1_c

theorem exercise_4_2_1_d :
    let r := (1 / 2 : ℝ)
    let E := ⋃ n : ℕ, Ioo (r ^ (n + 1)) (r ^ n)
    interior E = E ∧ derivedSet E = Icc 0 1 ∧ E \ derivedSet E = ∅ ∧
      frontier E = insert 0 (range fun n : ℕ => r ^ n) := by
  let r := (1 / 2 : ℝ)
  have hp : 0 < r := by norm_num [r]
  have hl : r < 1 := by norm_num [r]
  refine openWithHoles (isOpen_iUnion fun _ => isOpen_Ioo)
    (closure_interior_Icc zero_ne_one) ((countable_range _).insert 0) ?_ ?_
  · rintro _ (rfl | ⟨n, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨(pow_pos hp n).le, pow_le_one₀ hp.le hl.le⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      have hpos := (pow_pos hp (n + 1)).trans hn.1
      refine ⟨⟨hpos.le, hn.2.le.trans (pow_le_one₀ hp.le hl.le)⟩, ?_⟩
      rintro (h | ⟨k, hk⟩)
      · exact hpos.ne' h
      · have hkn : k < n + 1 := (pow_lt_pow_iff_right_of_lt_one₀ hp hl).mp (hn.1.trans_eq hk.symm)
        have hnk : n < k := (pow_lt_pow_iff_right_of_lt_one₀ hp hl).mp (hk.trans_lt hn.2)
        exact hnk.not_ge (Nat.lt_succ_iff.mp hkn)
    · rintro ⟨⟨hx, hx'⟩, hnot⟩
      have hpos := lt_of_le_of_ne hx (fun h => hnot (Or.inl h.symm))
      obtain ⟨n, hn, hu⟩ := exists_nat_pow_near_of_lt_one hpos hx' hp hl
      exact mem_iUnion.mpr ⟨n, hn, lt_of_le_of_ne hu (fun h => hnot (Or.inr ⟨n, h.symm⟩))⟩

abbrev ConsecutiveDyadicIntervalPointClasses := exercise_4_2_1_d

private theorem intervalClasses {E : Set ℝ} {a b : ℝ} (he : E = Ioo a b) (hab : a < b) :
    interior E = Ioo a b ∧ derivedSet E = Icc a b ∧ E \ derivedSet E = ∅ ∧
      frontier E = {a, b} := by
  subst E
  exact ⟨isOpen_Ioo.interior_eq, (derivedOfOpen isOpen_Ioo).trans (closure_Ioo hab.ne),
    Set.sdiff_eq_empty.mpr (preperfect_iff_subset_derivedSet.mp isOpen_Ioo.preperfect),
    frontier_Ioo hab⟩

theorem exercise_4_2_1_e :
    let E := {x : ℝ | |x - π| < 1}
    interior E = Ioo (π - 1) (π + 1) ∧ derivedSet E = Icc (π - 1) (π + 1) ∧
      E \ derivedSet E = ∅ ∧ frontier E = {π - 1, π + 1} := by
  refine intervalClasses ?_ (by linarith)
  ext x
  rw [mem_setOf_eq, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

abbrev UnitNeighborhoodOfPiPointClasses := exercise_4_2_1_e

theorem exercise_4_2_1_f :
    let E := {x : ℝ | x ^ 2 < 2}
    interior E = Ioo (-√2) (√2) ∧ derivedSet E = Icc (-√2) (√2) ∧
      E \ derivedSet E = ∅ ∧ frontier E = {-√2, √2} := by
  refine intervalClasses ?_ (by linarith [Real.one_lt_sqrt_two])
  ext x
  exact Real.sq_lt

abbrev SquareBelowTwoPointClasses := exercise_4_2_1_f

theorem exercise_4_2_1_g :
    let E := CountingPointsᶜ
    interior E = E ∧ derivedSet E = univ ∧ E \ derivedSet E = ∅ ∧
      frontier E = CountingPoints := by
  have hc : IsClosed CountingPoints := by
    apply isClosed_iff_accPt.mpr
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt x
    exfalso
    refine notAccOfAvoidingTail (u := fun n : ℕ => (n : ℝ) + 1)
      (Iio_mem_nhds hN) ?_ hx
    apply (eventually_ge_atTop N).mono
    intro n hn
    have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact not_lt.mpr (hle.trans (le_add_of_nonneg_right zero_le_one))
  exact openWithHoles hc.isOpen_compl (by rw [interior_univ, closure_univ])
    (countable_range _) (subset_univ _) (compl_eq_univ_sdiff _)

abbrev NoncountingRealPointClasses := exercise_4_2_1_g

theorem exercise_4_2_1_h :
    let E := RationalPointsᶜ
    interior E = ∅ ∧ derivedSet E = univ ∧ E \ derivedSet E = ∅ ∧ frontier E = univ := by
  have hq : Dense RationalPoints := Chapter01.theorem_1_15
  have hd : Dense RationalPointsᶜ := (countable_range ((↑) : ℚ → ℝ)).dense_compl ℝ
  refine ⟨hq.interior_compl, derivedOfDense hd, ?_, ?_⟩
  · rw [derivedOfDense hd, sdiff_univ]
  · rw [frontier, hd.closure_eq, hq.interior_compl, sdiff_empty]

abbrev IrrationalPointClasses := exercise_4_2_1_h

theorem exercise_4_2_2_a :
    ¬ ∃ E : Set ℝ, E.Nonempty ∧ derivedSet E = ∅ ∧ E \ derivedSet E = ∅ := by
  rintro ⟨E, ⟨x, hx⟩, hd, hi⟩
  rw [hd, sdiff_empty] at hi
  exact notMem_empty x (hi ▸ hx)

abbrev NoNonemptySetWithoutAccumulationOrIsolation := exercise_4_2_2_a

theorem exercise_4_2_2_b :
    ∃ E : Set ℝ, E.Nonempty ∧ interior E = ∅ ∧ E \ derivedSet E = ∅ := by
  exact ⟨RationalPointsᶜ, ((countable_range ((↑) : ℚ → ℝ)).dense_compl ℝ).nonempty,
    exercise_4_2_1_h.1, exercise_4_2_1_h.2.2.1⟩

abbrev NonemptySetWithoutInteriorOrIsolation := exercise_4_2_2_b

theorem exercise_4_2_2_c :
    ∃ E : Set ℝ, E.Nonempty ∧ frontier E = ∅ ∧ E \ derivedSet E = ∅ := by
  refine ⟨univ, univ_nonempty, frontier_univ, ?_⟩
  rw [derivedOfDense dense_univ, sdiff_self]

abbrev NonemptySetWithoutBoundaryOrIsolation := exercise_4_2_2_c

theorem exercise_4_2_3 :
    (∀ E : Set ℝ, interior E ⊆ derivedSet E) ∧
      ∃ E : Set ℝ, ∃ x ∈ derivedSet E, x ∉ interior E := by
  constructor
  · intro E
    exact (preperfect_iff_subset_derivedSet.mp isOpen_interior.preperfect).trans
      (derivedSet_mono _ _ interior_subset)
  · refine ⟨RationalPointsᶜ, 0, ?_, ?_⟩
    · rw [exercise_4_2_1_h.2.1]
      exact mem_univ _
    · rw [exercise_4_2_1_h.1]
      exact notMem_empty _

abbrev InteriorImpliesAccumulationButNotConversely := exercise_4_2_3

theorem exercise_4_2_4 :
    (∀ E : Set ℝ, Disjoint (interior E) (frontier E)) ∧
      (∃ E : Set ℝ, ∃ x ∈ derivedSet E, x ∈ frontier E) ∧
      (∀ E : Set ℝ, E \ derivedSet E ⊆ frontier E) := by
  refine ⟨fun _ => disjoint_interior_frontier, ⟨RationalPointsᶜ, 0, ?_, ?_⟩, ?_⟩
  · rw [exercise_4_2_1_h.2.1]
    exact mem_univ _
  · rw [exercise_4_2_1_h.2.2.2]
    exact mem_univ _
  · exact fun E _ hx => ⟨subset_closure hx.1, fun hi => hx.2 (exercise_4_2_3.1 E hi)⟩

abbrev BoundaryRelationsForThreePointClasses := exercise_4_2_4

theorem exercise_4_2_5 (E : Set ℝ) (hne : E.Nonempty) (hb : BddAbove E)
    (hn : ¬ ∃ m, IsGreatest E m) :
    sSup E ∈ derivedSet E ∧ sSup E ∉ interior E ∧ sSup E ∈ frontier E := by
  have hs := isLUB_csSup hne hb
  exact absentClosurePoint (hs.mem_closure hne) (fun h => hn ⟨_, h, hs.1⟩)

abbrev UnattainedSupremumPointClasses := exercise_4_2_5

theorem exercise_4_2_6 (E : Set ℝ) (hne : E.Nonempty) (hb : BddBelow E)
    (hn : ¬ ∃ m, IsLeast E m) :
    sInf E ∈ derivedSet E ∧ sInf E ∉ interior E ∧ sInf E ∈ frontier E := by
  have hs := isGLB_csInf hne hb
  exact absentClosurePoint (hs.mem_closure hne) (fun h => hn ⟨_, h, hs.1⟩)

abbrev UnattainedInfimumPointClasses := exercise_4_2_6

theorem exercise_4_2_7 (A : Set ℝ) : frontier A = frontier Aᶜ := by
  exact (frontier_compl A).symm

abbrev ComplementHasSameBoundary := exercise_4_2_7

theorem exercise_4_2_8 :
    (∀ A : Set ℝ, frontier A ⊆ derivedSet A ∪ derivedSet Aᶜ) ∧
      ∃ A : Set ℝ, ∃ x ∈ frontier A, x ∈ derivedSet A ∧ x ∈ derivedSet Aᶜ := by
  constructor
  · intro A
    rw [← derivedSet_union, union_compl_self, derivedOfDense dense_univ]
    exact subset_univ _
  · refine ⟨RationalPoints, 0, ?_, ?_, ?_⟩
    · rw [exercise_4_2_7, exercise_4_2_1_h.2.2.2]
      exact mem_univ _
    · have h : Dense RationalPoints := Chapter01.theorem_1_15
      rw [derivedOfDense h]
      exact mem_univ _
    · rw [exercise_4_2_1_h.2.1]
      exact mem_univ _

abbrev BoundaryAccumulatesOnAtLeastOneSide := exercise_4_2_8

theorem exercise_4_2_9 :
    ∃ E : Set ℝ, ∃ x ∈ frontier E, x ∉ derivedSet E := by
  refine ⟨{0}, 0, ?_, ?_⟩
  · exact ⟨subset_closure (mem_singleton _), by rw [interior_singleton]; exact notMem_empty _⟩
  · exact fun h => Set.Infinite.of_accPt (mem_derivedSet.mp h) (finite_singleton _)

abbrev SingletonBoundaryDoesNotAccumulate := exercise_4_2_9

theorem exercise_4_2_10 (E : Set ℝ) : derivedSet E \ E ⊆ frontier E := by
  exact fun _ hx => (absentClosurePoint (derivedSet_subset_closure E hx.1) hx.2).2.2

abbrev ExternalAccumulationPointsAreBoundaryPoints := exercise_4_2_10

theorem exercise_4_2_11 (E : Set ℝ) (x : ℝ) :
    x ∉ interior E ↔ ∃ u : ℕ → ℝ, (∀ n, u n ∉ E) ∧ Tendsto u atTop (𝓝 x) := by
  change x ∈ (interior E)ᶜ ↔ ∃ u : ℕ → ℝ, (∀ n, u n ∈ Eᶜ) ∧ Tendsto u atTop (𝓝 x)
  rw [← closure_compl, mem_closure_iff_seq_limit]

abbrev NoninteriorViaSequenceInComplement := exercise_4_2_11

theorem exercise_4_2_12 (A : Set ℝ) (x : ℝ) (h : x ∈ interior A) :
    x ∉ derivedSet Aᶜ := by
  exact fun hx => mem_interior_iff_not_clusterPt_compl.mp h (mem_derivedSet.mp hx).clusterPt

abbrev InteriorExcludesComplementAccumulation := exercise_4_2_12

theorem exercise_4_2_13 (A : Set ℝ) (x : ℝ) (h : x ∈ derivedSet A) :
    x ∉ interior Aᶜ := by
  rw [interior_compl]
  exact fun hx => hx (derivedSet_subset_closure A h)

abbrev AccumulationExcludesComplementInterior := exercise_4_2_13

end

end Bruckner.ElementaryRealAnalysis.Chapter04
