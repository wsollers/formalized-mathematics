import Zorich.MathematicalAnalysis1.Chapter07.Compact
import Zorich.MathematicalAnalysis2.Chapter09.RelativeAndProduct
import Zorich.MathematicalAnalysis2.Chapter09.TopologicalLimits
import Mathlib.Data.Finset.Option

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Bornology Metric
open Zorich.MathematicalAnalysis1.Chapter07

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

-- PDF 32:12–15, 45–46. Compactness (also called bicompactness).
theorem definition_9_3_1 (K : Set X) : IsCompact K ↔ ∀ {ι : Type u} (G : ι → Set X),
    (∀ i, IsOpen (G i)) → K ⊆ ⋃ i, G i → ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, G i :=
  isCompact_iff_finite_subcover

-- PDF 32:16–23. The real segment, the block, and the criterion of Volume I.
theorem example_9_3_1 (a b : ℝ) : IsCompact (Icc a b) := example_7_1_12 a b

theorem p032_l20 {m : ℕ} (a b : Fin m → ℝ) : IsCompact (p433_l33 a b) :=
  example_7_1_13 a b

theorem p032_l22 {m : ℕ} (K : Set (Point m)) : IsCompact K ↔ IsClosed K ∧ IsBounded K :=
  proposition_7_1_5

-- PDF 32:24–40. Write inclusion as a map, so that a single set can
-- also be represented by its inclusions into two different spaces.
private theorem compactRange {A : Type w} (i : A → X) :
    IsCompact (range i) ↔ @IsCompact A (TopologicalSpace.induced i inferInstance) univ := by
  letI : TopologicalSpace A := TopologicalSpace.induced i inferInstance
  constructor
  · intro ambient
    apply (definition_9_3_1 _).mpr
    intro ι G opened cover
    choose U ambientOpen trace using fun j => isOpen_induced_iff.mp (opened j)
    have covers : range i ⊆ ⋃ j, U j := by
      rintro _ ⟨x,rfl⟩
      obtain ⟨j,h⟩ := mem_iUnion.mp (cover (mem_univ x))
      rw [← trace j] at h
      exact mem_iUnion.mpr ⟨j,h⟩
    obtain ⟨s, finite⟩ := ambient.elim_finite_subcover U ambientOpen covers
    refine ⟨s, ?_⟩
    intro x _
    obtain ⟨j, member, h⟩ := mem_iUnion₂.mp (finite (mem_range_self x))
    exact mem_iUnion₂.mpr ⟨j,member,by rw [← trace j]; exact h⟩
  · intro relative
    apply (definition_9_3_1 _).mpr
    intro ι G opened cover
    let U := fun j => i ⁻¹' G j
    have relativeOpen (j) : IsOpen (U j) := isOpen_induced_iff.mpr ⟨_,opened j,rfl⟩
    have covers : (univ : Set A) ⊆ ⋃ j, U j := by
      intro x _
      obtain ⟨j,h⟩ := mem_iUnion.mp (cover (mem_range_self x))
      exact mem_iUnion.mpr ⟨j,h⟩
    obtain ⟨s, finite⟩ := relative.elim_finite_subcover U relativeOpen covers
    refine ⟨s, ?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨j, member, h⟩ := mem_iUnion₂.mp (finite (mem_univ x))
    exact mem_iUnion₂.mpr ⟨j,member,h⟩

theorem proposition_9_3_1 (K : Set X) : IsCompact K ↔ IsCompact (univ : Set K) := by
  have equivalence := compactRange (Subtype.val : K → X)
  rw [Subtype.range_coe] at equivalence
  exact equivalence

theorem p032_l36 {A : Type w} (i : A → X) (j : A → Y)
    (same : TopologicalSpace.induced i inferInstance = TopologicalSpace.induced j inferInstance) :
    IsCompact (range i) ↔ IsCompact (range j) := by
  rw [compactRange i, compactRange j, same]

-- PDF 32:41–44. The open unit interval as a space in its own right.
theorem example_9_3_2 :
    let I := Ioo (0 : ℝ) 1
    IsClosed (univ : Set I) ∧ IsBounded (univ : Set I) ∧ ¬ IsCompact (univ : Set I) := by
  intro I
  refine ⟨isClosed_univ, Metric.isBounded_iff.mpr ⟨1, ?_⟩, ?_⟩
  · intro x _ y _
    change dist (x : ℝ) (y : ℝ) ≤ 1
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [x.property.1,y.property.2], by linarith [x.property.2,y.property.1]⟩
  · rw [← proposition_9_3_1]
    intro compact
    have identity := compact.isClosed.closure_eq
    change closure (Ioo (0:ℝ) 1) = Ioo 0 1 at identity
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at identity
    have member : (0:ℝ) ∈ Ioo 0 1 := identity ▸ (by norm_num : (0:ℝ) ∈ Icc 0 1)
    exact lt_irrefl _ member.1

-- PDF 33:4–17. Intersect finitely many neighborhoods of the outside point.
theorem lemma_9_3_1 [T2Space X] {K : Set X} (compact : IsCompact K) : IsClosed K := by
  apply (p030_l09 K).mpr
  intro x limit
  by_contra outside
  choose G O opened opened' near contains separate using fun y : K =>
    t2_separation (show y.val ≠ x from fun same => outside (same ▸ y.property))
  have cover : K ⊆ ⋃ y, G y :=
    fun y member => mem_iUnion.mpr ⟨⟨y,member⟩,near ⟨y,member⟩⟩
  obtain ⟨s, finite⟩ := compact.elim_finite_subcover G opened cover
  let V := ⋂ y ∈ s, O y
  have neighborhood : definition_9_2_5 x V :=
    ⟨isOpen_biInter_finset (fun y _ => opened' y), mem_iInter₂.mpr (fun y _ => contains y)⟩
  obtain ⟨z, inside, close⟩ := (limit V neighborhood).nonempty
  obtain ⟨y, chosen, h⟩ := mem_iUnion₂.mp (finite inside)
  exact Set.disjoint_left.mp (separate y) h (mem_iInter₂.mp close y chosen)

-- PDF 33:18–29. The standing Hausdorff convention is at PDF 29:19.
-- Restricting the complements to K₀ gives the author's increasing cover.
theorem lemma_9_3_2 [T2Space X] (K : ℕ → Set X) (nested : Antitone K)
    (inhabited : ∀ n, (K n).Nonempty) (compact : ∀ n, IsCompact (K n)) :
    (⋂ n, K n).Nonempty := by
  by_contra empty
  let G := fun n => (K n)ᶜ
  have opened (n) : IsOpen (G n) := (lemma_9_3_1 (compact n)).isOpen_compl
  have cover : K 0 ⊆ ⋃ n, G n := by
    intro x _
    by_contra missing
    exact empty ⟨x, mem_iInter.mpr (fun n => by
      by_contra outside
      exact missing (mem_iUnion.mpr ⟨n,outside⟩))⟩
  obtain ⟨s, finite⟩ := (compact 0).elim_finite_subcover G opened cover
  obtain ⟨x, inside⟩ := inhabited (s.sup id)
  obtain ⟨n, chosen, outside⟩ := mem_iUnion₂.mp (finite (nested (Nat.zero_le _) inside))
  exact outside (nested (Finset.le_sup (f := id) chosen) inside)

-- PDF 33:30–36. Add the relatively open complement as a single
-- extra member. Erasing that index leaves the finite cover of F.
theorem lemma_9_3_3 {K F : Set X} (compact : IsCompact K) (subset : F ⊆ K)
    (closed : IsClosed ((Subtype.val : K → X) ⁻¹' F)) : IsCompact F := by
  apply (definition_9_3_1 _).mpr
  intro ι G opened cover
  let U : Option ι → Set K
    | none => (Subtype.val ⁻¹' F)ᶜ
    | some i => Subtype.val ⁻¹' G i
  have relativeOpen (j) : IsOpen (U j) := by
    cases j with
    | none => exact closed.isOpen_compl
    | some i => exact (definition_9_2_9 K _).mpr ⟨G i,opened i,rfl⟩
  have extended : (univ : Set K) ⊆ ⋃ j, U j := by
    intro x _
    by_cases inside : x.val ∈ F
    · obtain ⟨i, h⟩ := mem_iUnion.mp (cover inside)
      exact mem_iUnion.mpr ⟨some i,h⟩
    exact mem_iUnion.mpr ⟨none,inside⟩
  obtain ⟨s, finite⟩ :=
    ((proposition_9_3_1 K).mp compact).elim_finite_subcover U relativeOpen extended
  refine ⟨s.eraseNone, ?_⟩
  intro x member
  obtain ⟨j, chosen, belongs⟩ := mem_iUnion₂.mp (finite (mem_univ (⟨x,subset member⟩ : K)))
  cases j with
  | none => exact False.elim (belongs member)
  | some i => exact mem_iUnion₂.mpr ⟨i,Finset.mem_eraseNone.mpr chosen,belongs⟩

abbrev OpenCoverCompactness := @definition_9_3_1
abbrev CompactSegment := @example_9_3_1
abbrev CompactClosedBlock := @p032_l20
abbrev EuclideanCompactnessCriterion := @p032_l22
abbrev CompactnessInSubspace := @proposition_9_3_1
abbrev SameInducedCompactness := @p032_l36
abbrev BoundedNoncompactInterval := @example_9_3_2
abbrev CompactSetsAreClosed := @lemma_9_3_1
abbrev NestedCompactSets := @lemma_9_3_2
abbrev RelativelyClosedSubsetCompact := @lemma_9_3_3

end
end Zorich.MathematicalAnalysis2.Chapter09
