import Bruckner.ElementaryRealAnalysis.Chapter04.OpenClosed
import Mathlib.Topology.Bases

/-! ## §4.3 — Exercises 6–18

In Exercise 15, nonemptiness is needed for the parenthetical assertion
about real least upper and greatest lower bounds, not for the absence of
extrema of an open set. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

theorem exercise_4_3_6_a {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) : closure E₁ ⊆ closure E₂ := by
  exact closure_mono h

abbrev ClosurePreservesInclusion := @exercise_4_3_6_a

theorem exercise_4_3_6_b (E₁ E₂ : Set ℝ) :
    closure (E₁ ∪ E₂) = closure E₁ ∪ closure E₂ := by
  exact closure_union

abbrev ClosureOfBinaryUnion := exercise_4_3_6_b

theorem exercise_4_3_6_c (E₁ E₂ : Set ℝ) :
    closure (E₁ ∩ E₂) ⊆ closure E₁ ∩ closure E₂ := by
  exact closure_inter_subset

abbrev ClosureOfIntersectionInclusion := exercise_4_3_6_c

theorem exercise_4_3_6_d :
    ∃ E₁ E₂ : Set ℝ, closure (E₁ ∩ E₂) ≠ closure E₁ ∩ closure E₂ := by
  refine ⟨Iio 0, Ioi 0, ?_⟩
  have he : Iio (0 : ℝ) ∩ Ioi 0 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => lt_asymm (mem_Iio.mp h.1) (mem_Ioi.mp h.2)
  rw [he, closure_empty, closure_Iio, closure_Ioi]
  exact (show (Iic (0 : ℝ) ∩ Ici 0).Nonempty from ⟨0, mem_Iic.mpr le_rfl, mem_Ici.mpr le_rfl⟩).ne_empty.symm

abbrev ClosureOfIntersectionCanBeStrictlySmaller := exercise_4_3_6_d

theorem exercise_4_3_6_e (E : Set ℝ) : closure (closure E) = closure E := by
  exact closure_closure

abbrev RealClosureIdempotent := exercise_4_3_6_e

theorem exercise_4_3_7_a {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) : interior E₁ ⊆ interior E₂ := by
  exact interior_mono h

abbrev InteriorPreservesInclusion := @exercise_4_3_7_a

theorem exercise_4_3_7_b (E₁ E₂ : Set ℝ) :
    interior (E₁ ∩ E₂) = interior E₁ ∩ interior E₂ := by
  exact interior_inter

abbrev InteriorOfBinaryIntersection := exercise_4_3_7_b

theorem exercise_4_3_7_c (E₁ E₂ : Set ℝ) :
    interior E₁ ∪ interior E₂ ⊆ interior (E₁ ∪ E₂) := by
  exact subset_interior_union

abbrev UnionOfInteriorsInclusion := exercise_4_3_7_c

theorem exercise_4_3_7_d :
    ∃ E₁ E₂ : Set ℝ, interior (E₁ ∪ E₂) ≠ interior E₁ ∪ interior E₂ := by
  refine ⟨Iic 0, Ici 0, ?_⟩
  rw [Iic_union_Ici, interior_univ, interior_Iic, interior_Ici]
  intro h
  have hz : (0 : ℝ) ∈ Iio 0 ∪ Ioi 0 := by rw [← h]; exact mem_univ _
  simp at hz

abbrev InteriorOfUnionCanExceedUnionOfInteriors := exercise_4_3_7_d

theorem exercise_4_3_7_e (E : Set ℝ) : interior (interior E) = interior E := by
  exact interior_interior

abbrev RealInteriorIdempotent := exercise_4_3_7_e

theorem exercise_4_3_8 {E : Set ℝ} (h : derivedSet E = ∅) : IsClosed E := by
  exact (p249_l17 E).2 h

abbrev NoAccumulationPointsImpliesClosed := @exercise_4_3_8

theorem exercise_4_3_9 (E : Set ℝ) : IsClosed (derivedSet E) := by
  exact isClosed_derivedSet E

abbrev RealDerivedSetIsClosed := exercise_4_3_9

theorem exercise_4_3_10 (E : Set ℝ) : IsOpen (interior E) := by
  exact isOpen_interior

abbrev RealInteriorIsOpen := exercise_4_3_10

theorem exercise_4_3_11 (E : Set ℝ) : IsClosed E ↔ closure E = E := by
  exact closure_eq_iff_isClosed.symm

abbrev ClosedRealSetsAreClosureFixedPoints := exercise_4_3_11

theorem exercise_4_3_12 (E : Set ℝ) : IsOpen E ↔ interior E = E := by
  exact interior_eq_iff_isOpen.symm

abbrev OpenRealSetsAreInteriorFixedPoints := exercise_4_3_12

theorem exercise_4_3_13 {A B : Set ℝ} (ha : IsOpen A) (hb : IsClosed B) :
    IsOpen (A \ B) ∧ IsClosed (B \ A) := by
  exact ⟨ha.sdiff hb, hb.sdiff ha⟩

abbrev DifferencesOfOpenAndClosedSets := @exercise_4_3_13

theorem exercise_4_3_14 {A B : Set ℝ} (h : (IsOpen A ∧ IsOpen B) ∨ (IsClosed A ∧ IsClosed B)) :
    IsLocallyClosed (A \ B) ∧ IsLocallyClosed (B \ A) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨⟨A, Bᶜ, ha, hb.isClosed_compl, rfl⟩, ⟨B, Aᶜ, hb, ha.isClosed_compl, rfl⟩⟩
  · exact ⟨⟨Bᶜ, A, hb.isOpen_compl, ha, sdiff_eq_compl_inter⟩,
      ⟨Aᶜ, B, ha.isOpen_compl, hb, sdiff_eq_compl_inter⟩⟩

abbrev LikeTypeDifferencesAreLocallyClosed := @exercise_4_3_14

theorem exercise_4_3_14_open :
    ∃ A B : Set ℝ, IsOpen A ∧ IsOpen B ∧
      (¬ IsOpen (A \ B) ∧ ¬ IsClosed (A \ B)) ∧ (¬ IsOpen (B \ A) ∧ ¬ IsClosed (B \ A)) := by
  refine ⟨Ioo 0 2, Ioo 1 3, isOpen_Ioo, isOpen_Ioo, ?_⟩
  have h₁ : Ioo (0 : ℝ) 2 \ Ioo 1 3 = Ioc 0 1 := by
    ext x
    rw [Set.mem_sdiff, mem_Ioo, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, h2⟩, h⟩
      exact ⟨h0, le_of_not_gt fun h1 => h ⟨h1, by linarith⟩⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, by linarith⟩, fun h => h1.not_gt h.1⟩
  have h₂ : Ioo (1 : ℝ) 3 \ Ioo 0 2 = Ico 2 3 := by
    ext x
    rw [Set.mem_sdiff, mem_Ioo, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h3⟩, h⟩
      exact ⟨le_of_not_gt fun h2 => h ⟨by linarith, h2⟩, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by linarith, h3⟩, fun h => h2.not_gt h.2⟩
  rw [h₁, h₂]
  refine ⟨⟨fun ho => ?_, by norm_num [isClosed_Ioc_iff]⟩,
    ⟨fun ho => ?_, by norm_num [isClosed_Ico_iff]⟩⟩
  · have h : (1 : ℝ) ∈ interior (Ioc 0 1) := by rw [ho.interior_eq]; norm_num
    rw [interior_Ioc] at h
    exact lt_irrefl _ h.2
  · have h : (2 : ℝ) ∈ interior (Ico 2 3) := by rw [ho.interior_eq]; norm_num
    rw [interior_Ico] at h
    exact lt_irrefl _ h.1

abbrev DifferencesOfOpenSetsCanBothBeNeither := exercise_4_3_14_open

theorem exercise_4_3_14_closed :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧
      (¬ IsOpen (A \ B) ∧ ¬ IsClosed (A \ B)) ∧ (¬ IsOpen (B \ A) ∧ ¬ IsClosed (B \ A)) := by
  obtain ⟨A, B, ha, hb, hab, hba⟩ := exercise_4_3_14_open
  refine ⟨Aᶜ, Bᶜ, ha.isClosed_compl, hb.isClosed_compl, ?_⟩
  rw [compl_sdiff_compl, compl_sdiff_compl]
  exact ⟨hba, hab⟩

abbrev DifferencesOfClosedSetsCanBothBeNeither := exercise_4_3_14_closed

theorem exercise_4_3_15 (E : Set ℝ) (hu : BddAbove E) (hl : BddBelow E) :
    (E.Nonempty → IsClosed E → IsGreatest E (sSup E) ∧ IsLeast E (sInf E)) ∧
      (IsOpen E → (¬ ∃ x, IsGreatest E x) ∧ ¬ ∃ x, IsLeast E x) := by
  refine ⟨fun hn hc => ⟨hc.isGreatest_csSup hn hu, hc.isLeast_csInf hn hl⟩, ?_⟩
  intro ho
  constructor
  · rintro ⟨x, hx⟩
    have hi : x ∈ interior E := by rw [ho.interior_eq]; exact hx.1
    have h := interior_mono (show E ⊆ Iic x from fun _ hy => hx.2 hy) hi
    rw [interior_Iic] at h
    exact lt_irrefl x h
  · rintro ⟨x, hx⟩
    have hi : x ∈ interior E := by rw [ho.interior_eq]; exact hx.1
    have h := interior_mono (show E ⊆ Ici x from fun _ hy => hx.2 hy) hi
    rw [interior_Ici] at h
    exact lt_irrefl x h

abbrev ExtremaOfBoundedClosedAndOpenSets := exercise_4_3_15

theorem exercise_4_3_15_bounds_empty :
    IsOpen (∅ : Set ℝ) ∧ BddAbove (∅ : Set ℝ) ∧ BddBelow (∅ : Set ℝ) ∧
      (¬ ∃ x : ℝ, IsLUB ∅ x) ∧ ¬ ∃ x : ℝ, IsGLB ∅ x := by
  refine ⟨isOpen_empty, bddAbove_empty, bddBelow_empty, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact hx.nonempty.ne_empty rfl
  · rintro ⟨x, hx⟩
    exact hx.nonempty.ne_empty rfl

abbrev EmptySetHasNoRealSupremumOrInfimum := exercise_4_3_15_bounds_empty

theorem exercise_4_3_15_bounds_nonempty (E : Set ℝ) (hn : E.Nonempty)
    (hu : BddAbove E) (hl : BddBelow E) :
    IsLUB E (sSup E) ∧ IsGLB E (sInf E) := by
  exact ⟨isLUB_csSup hn hu, isGLB_csInf hn hl⟩

abbrev RealSupremumAndInfimumForNonemptyBoundedSets := exercise_4_3_15_bounds_nonempty

theorem exercise_4_3_16 {E : Set ℝ} (h : (derivedSet E).Nonempty) :
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ E, ∃ y ∈ E, 0 < |x - y| ∧ |x - y| < ε := by
  obtain ⟨a, ha⟩ := h
  intro ε hε
  have hi := (definition_4_5 E a).mp ha (ε / 2) (half_pos hε)
  obtain ⟨x, ⟨hx, hxE⟩, y, ⟨hy, hyE⟩, hxy⟩ := hi.nontrivial
  refine ⟨x, hxE, y, hyE, abs_pos.mpr (sub_ne_zero.mpr hxy), abs_lt.mpr ?_⟩
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

abbrev AccumulationGivesArbitrarilyClosePairs := @exercise_4_3_16

theorem exercise_4_3_17 :
    ∃ E : Set ℝ, derivedSet E = ∅ ∧
      ∀ ε : ℝ, 0 < ε → ∃ x ∈ E, ∃ y ∈ E, 0 < |x - y| ∧ |x - y| < ε := by
  let u : ℕ → ℝ := fun n => ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr n.cast_add_one_pos
  have hd : derivedSet (range u) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
    apply (definition_4_5 (range u) x).mp hx 1 zero_lt_one
    apply ((finite_lt_nat N).image u).subset
    rintro _ ⟨hy, n, rfl⟩
    have h : u n < x + 1 := hy.2
    dsimp [u] at h
    have hlt : (n : ℝ) < N := by linarith [hp n]
    exact ⟨n, Nat.cast_lt.mp hlt, rfl⟩
  refine ⟨CountingPoints ∪ range u, ?_, ?_⟩
  · rw [derivedSet_union, example_4_6_3, hd, union_empty]
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨u n, Or.inr (mem_range_self n), (n : ℝ) + 1, Or.inl (mem_range_self n), ?_⟩
    dsimp [u]
    rw [add_sub_cancel_left, abs_of_pos (hp n)]
    exact ⟨hp n, hn⟩

abbrev ClosePairsWithoutAccumulation := exercise_4_3_17

theorem exercise_4_3_18 (x : ℕ → ℝ) :
    IsClosed {z : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z)} := by
  have he : {z : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z)} =
      {z : ℝ | MapClusterPt z atTop x} := by
    ext z
    constructor
    · rintro ⟨φ, hφ, ht⟩
      exact MapClusterPt.of_comp hφ.tendsto_atTop ht.mapClusterPt
    · intro hz
      exact MapClusterPt.tendsto_subseq hz
  rw [he]
  exact isClosed_setOf_clusterPt (f := Filter.map x atTop)

abbrev SubsequentialLimitSetIsClosed := exercise_4_3_18

end Bruckner.ElementaryRealAnalysis.Chapter04
