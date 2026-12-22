import Laures.ABasicCourseInTopology.Chapter04.CompactExercises
import Laures.ABasicCourseInTopology.Chapter04.OnePoint
import Laures.ABasicCourseInTopology.Chapter02.Pushout
import Mathlib.Topology.Separation.NotNormal
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Filter Topology TopologicalSpace Chapter02 Cardinal

theorem figure_4_4_rational :
    T2Space ℚ ∧ ¬ LocallyCompactSpace ℚ ∧ ¬ CompactSpace ℚ :=
  ⟨inferInstance, exercise_4_1_74, fun h => noncompact_univ ℚ h.isCompact_univ⟩
abbrev RationalRegion := figure_4_4_rational

theorem figure_4_4_adjoined :
    CompactSpace (OnePoint ℚ) ∧ ¬ LocallyCompactSpace (OnePoint ℚ) ∧ ¬ T2Space (OnePoint ℚ) := by
  have h : ¬ LocallyCompactSpace (OnePoint ℚ) := fun _ =>
    exercise_4_1_74 OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  exact ⟨inferInstance, h, fun _ => h corollary_4_1_14⟩
abbrev CompactWithoutLocalCompactness := figure_4_4_adjoined

theorem figure_4_4_real :
    T2Space ℝ ∧ LocallyCompactSpace ℝ ∧ ¬ CompactSpace ℝ ∧ T4Space ℝ :=
  ⟨inferInstance, inferInstance, fun h => noncompact_univ ℝ h.isCompact_univ, inferInstance⟩
abbrev RealLineRegion := figure_4_4_real

theorem figure_4_4_interval :
    CompactSpace unitInterval ∧ T2Space unitInterval ∧ LocallyCompactSpace unitInterval ∧
      T4Space unitInterval := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
abbrev UnitIntervalRegion := figure_4_4_interval

abbrev Clump := WithTopology Bool ⊤

theorem figure_4_4_clump :
    CompactSpace Clump ∧ LocallyCompactSpace Clump ∧ ¬ T2Space Clump ∧ ¬ T4Space Clump := by
  have hn : ¬ T2Space Clump := by
    intro h
    let a : Clump := WithTopology.toTopology ⊤ true
    let b : Clump := WithTopology.toTopology ⊤ false
    have hne : b ≠ a := fun e => Bool.false_ne_true (congrArg WithTopology.ofTopology e)
    have hcl := closure_indiscrete (singleton_nonempty a)
    rw [isClosed_singleton.closure_eq] at hcl
    exact hne (show b ∈ ({a} : Set Clump) by rw [hcl]; trivial)
  refine ⟨inferInstance, ⟨?_⟩, hn, fun _ => hn inferInstance⟩
  intro x s hs
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hs
  exact ⟨U, ho.mem_nhds hx, hu, (Set.toFinite U).isCompact⟩
abbrev IndiscretePairRegion := figure_4_4_clump

private abbrev stripe := Ico (0 : ℝ) 1
private theorem start : (0 : ℝ) ∈ stripe := ⟨le_rfl, zero_lt_one⟩

theorem figure_4_4_quotient :
    LocallyCompactSpace (Collapse stripe) ∧ ¬ T2Space (Collapse stripe) ∧
      ¬ CompactSpace (Collapse stripe) := by
  let q := collapseMap stripe
  have hq := example_2_4_16_quotient stripe ⟨0, start⟩
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro y U hu
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨V, hv, ho, hx⟩ := mem_nhds_iff.mp hu
    let A := q ⁻¹' V
    have hA : IsOpen A := ho.preimage q.continuous
    have hxa : x ∈ A := hx
    have sat (r : ℝ) (hr : r ∈ stripe) : r ∈ A ↔ (0 : ℝ) ∈ A := by
      change q r ∈ V ↔ q 0 ∈ V
      rw [show q r = q 0 from collapseSame stripe hr start]
    let D := insert x ({0} ∩ A)
    have hd : D.Finite := ((finite_singleton _).inter_of_left A).insert x
    obtain ⟨K, hk, hdK, hka⟩ := exists_compact_between hd.isCompact hA
      (show D ⊆ A from insert_subset hxa inter_subset_right)
    refine ⟨q '' K, ?_, (image_subset_iff.mpr hka).trans hv, hk.image q.continuous⟩
    suffices IsOpen (q '' interior K) from
      mem_of_superset (this.mem_nhds (mem_image_of_mem q (hdK (mem_insert _ _))))
        (image_mono interior_subset)
    apply hq.isCoinducing.isOpen_preimage.mp
    by_cases hz : (0 : ℝ) ∈ A
    · have hs : q ⁻¹' (q '' interior K) = interior K ∪ Ioo 0 1 := by
        have h0 := hdK (show (0 : ℝ) ∈ D from Or.inr ⟨rfl, hz⟩)
        ext r
        constructor
        · rintro ⟨s, hs, he⟩
          rcases (example_2_4_16_kernel stripe s r).mp he with rfl | ⟨_, hr⟩
          · exact Or.inl hs
          rcases hr.1.eq_or_lt with he | hl
          · exact Or.inl (he ▸ h0)
          · exact Or.inr ⟨hl, hr.2⟩
        · rintro (h | h)
          · exact ⟨r, h, rfl⟩
          · exact ⟨0, h0, collapseSame stripe start ⟨h.1.le, h.2⟩⟩
      rw [hs]
      exact isOpen_interior.union isOpen_Ioo
    · have hs : q ⁻¹' (q '' interior K) = interior K := by
        ext r
        constructor
        · rintro ⟨s, hs, he⟩
          rcases (example_2_4_16_kernel stripe s r).mp he with rfl | ⟨hr, _⟩
          · exact hs
          exact (hz ((sat s hr).mp (hka (interior_subset hs)))).elim
        · exact fun h => ⟨r, h, rfl⟩
      rw [hs]
      exact isOpen_interior
  · intro ht
    have he : q ⁻¹' {q 0} = stripe := by
      ext x
      change q x = q 0 ↔ _
      rw [show q x = q 0 ↔ _ from example_2_4_16_kernel stripe x 0]
      exact ⟨fun h => h.elim (fun e => e.symm ▸ start) And.left, fun h => .inr ⟨h, start⟩⟩
    have hc : IsClosed (q ⁻¹' {q 0}) := isClosed_singleton.preimage q.continuous
    rw [he] at hc
    have h := hc.closure_eq
    rw [closure_Ico zero_ne_one] at h
    have endpoint : (1 : ℝ) ∈ stripe := by
      rw [← h]
      exact right_mem_Icc.mpr zero_le_one
    exact lt_irrefl (1 : ℝ) endpoint.2
  · intro hc
    let g : C(ℝ, ℝ) := ⟨fun r => max r 1, continuous_id.max continuous_const⟩
    obtain ⟨k, hk, _⟩ := (example_2_4_16_maps stripe ⟨0, start⟩ g).mpr (by
      intro x hx y hy
      exact (max_eq_right hx.2.le).trans (max_eq_right hy.2.le).symm)
    obtain ⟨B, hB⟩ := (isCompact_range k.continuous).bddAbove
    have h : max (B+1) 1 ≤ B := hB ⟨q (B+1), congrFun hk _⟩
    linarith [le_max_left (B+1) (1 : ℝ)]
abbrev HalfOpenCollapseRegion := figure_4_4_quotient

theorem figure_4_5_implication {X : Type*} [TopologicalSpace X] [T4Space X] : T2Space X :=
  inferInstance
abbrev NormalImpliesHausdorff := @figure_4_5_implication

end Laures.ABasicCourseInTopology.Chapter04
