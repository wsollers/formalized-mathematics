import Copson.MetricSpaces.Chapter03.ClosedSets
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto

noncomputable section
open Set Metric
namespace Copson.MetricSpaces.Chapter03

abbrev rayAndIntegers := Iic (0 : ℝ) ∪ range (fun n : ℕ => (n : ℝ) + 1)
abbrev originInRay : rayAndIntegers := ⟨0, Or.inl self_mem_Iic⟩

private lemma rayOrLarge (x : rayAndIntegers) : x.val ≤ 0 ∨ 1 ≤ x.val := by
  rcases x.property with nonpositive | ⟨n, value⟩
  · exact Or.inl (mem_Iic.mp nonpositive)
  · right
    rw [← value]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem p045_l35 :
    Subtype.val '' (ball originInRay 1) = Ioc (-1 : ℝ) 0 := by
  ext y
  constructor
  · rintro ⟨x, near, rfl⟩
    change x.val ∈ ball (0 : ℝ) 1 at near
    rw [Real.ball_zero_eq_Ioo] at near
    exact ⟨near.1, (rayOrLarge x).resolve_right near.2.not_ge⟩
  · rintro ⟨lower, upper⟩
    refine ⟨⟨y, Or.inl (mem_Iic.mpr upper)⟩, ?_, rfl⟩
    change y ∈ ball (0 : ℝ) 1
    rw [Real.ball_zero_eq_Ioo]
    exact ⟨lower, upper.trans_lt zero_lt_one⟩
abbrev RayWithIntegerOutliers := p045_l35

theorem p046_l04 :
    closure (ball originInRay 1) = Subtype.val ⁻¹' Icc (-1 : ℝ) 0 := by
  ext x
  rw [closure_subtype, p045_l35, closure_Ioc (by norm_num : (-1 : ℝ) ≠ 0)] <;> rfl
abbrev RelativeUnitBallClosure := p046_l04

theorem p046_l05 :
    closedBall originInRay 1 = Subtype.val ⁻¹' (Icc (-1 : ℝ) 0 ∪ {1}) := by
  ext x
  change x.val ∈ closedBall (0 : ℝ) 1 ↔ x.val ∈ Icc (-1 : ℝ) 0 ∪ {1}
  rw [Real.closedBall_zero_eq_Icc, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨lower, upper⟩
    exact (rayOrLarge x).imp (fun nonpos => ⟨lower, nonpos⟩) (fun large => upper.antisymm large)
  · rintro (⟨lower, upper⟩ | same)
    · exact ⟨lower, upper.trans zero_le_one⟩
    · rw [same]
      norm_num
abbrev RelativeClosedUnitBall := p046_l05

theorem p046_l06 : closure (ball originInRay 1) ⊂ closedBall originInRay 1 := by
  refine ⟨closure_ball_subset_closedBall, ?_⟩
  rw [p046_l04, p046_l05]
  let outlier : rayAndIntegers := ⟨1, Or.inr ⟨0, by norm_num⟩⟩
  intro reverse
  have impossible := reverse (show outlier ∈ Subtype.val ⁻¹' (Icc (-1 : ℝ) 0 ∪ {1})
    from Or.inr rfl)
  exact one_pos.not_ge impossible.2
abbrev StrictUnitBallClosure := p046_l06

theorem p046_l31 :
    IsOpen ((Subtype.val : UnitSegment → ℝ) ⁻¹' Ico 0 (1/2)) ∧
      ¬ IsOpen (Ico (0 : ℝ) (1/2)) := by
  constructor
  · have trace : (Subtype.val : UnitSegment → ℝ) ⁻¹' Ico 0 (1/2) =
        Subtype.val ⁻¹' Iio (1/2) := by
      ext x
      exact ⟨fun member => member.2, fun member => ⟨x.property.1, member⟩⟩
    rw [trace]
    exact isOpen_Iio.preimage continuous_subtype_val
  · intro opened
    have endpoint := subset_interior_iff_isOpen.mpr opened
      (show (0 : ℝ) ∈ Ico 0 (1/2) from ⟨le_rfl, by norm_num⟩)
    rw [interior_Ico] at endpoint
    exact (lt_irrefl _) endpoint.1
abbrev OpenOnlyInUnitSegment := p046_l31

theorem p046_l32 :
    IsClosed (univ : Set (Ioc (0 : ℝ) 1)) ∧
      ¬ IsClosed (Subtype.val '' (univ : Set (Ioc (0 : ℝ) 1))) := by
  refine ⟨isClosed_univ, ?_⟩
  rw [image_univ, Subtype.range_coe]
  exact p046_l16.2.2
abbrev ClosedOnlyInSubspace := p046_l32

variable {X : Type*} [MetricSpace X] {S : Set X}

theorem p047_l04 (U : Set S) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val '' U = V ∩ S := by
  constructor
  · intro opened
    obtain ⟨V, openV, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp opened
    exact ⟨V, openV, (Subtype.image_preimage_val S V).trans (inter_comm _ _)⟩
  · rintro ⟨V, openV, trace⟩
    have same : (Subtype.val : S → X) ⁻¹' V = U := by
      rw [← preimage_image_eq U Subtype.val_injective, trace]
      ext x
      exact ⟨fun inside => ⟨inside, x.property⟩, fun both => both.1⟩
    exact same ▸ openV.preimage continuous_subtype_val
abbrev RelativeOpenTrace := @p047_l04

theorem p047_l09 (center : S) {radius : ℝ} (_positive : 0 < radius) :
    Subtype.val '' ball center radius = S ∩ ball center.val radius :=
  Subtype.image_preimage_val S (ball center.val radius)
abbrev SubspaceBallTrace := @p047_l09

theorem p047_l13 {U : Set S} (opened : IsOpen U) :
    ∃ radius : U → ℝ, (∀ x, 0 < radius x) ∧
      U = ⋃ x : U, ball x.val (radius x) ∧
      Subtype.val '' U = S ∩ ⋃ x : U, ball x.val.val (radius x) ∧
      IsOpen (⋃ x : U, ball x.val.val (radius x)) := by
  choose radius positive contained using
    fun x : U => Metric.isOpen_iff.mp opened x.val x.property
  refine ⟨radius, positive, ?_, ?_, isOpen_iUnion fun _ => isOpen_ball⟩
  · exact Subset.antisymm
      (fun x member => mem_iUnion.mpr ⟨⟨x, member⟩, mem_ball_self (positive _)⟩)
      (iUnion_subset contained)
  · apply Subset.antisymm
    · rintro _ ⟨x, member, rfl⟩
      exact ⟨x.property, mem_iUnion.mpr ⟨⟨x, member⟩, mem_ball_self (positive _)⟩⟩
    · rintro y ⟨inSpace, covered⟩
      obtain ⟨x, near⟩ := mem_iUnion.mp covered
      exact ⟨⟨y, inSpace⟩, contained x near, rfl⟩
abbrev OpenTraceByChosenRadii := @p047_l13

theorem p047_l27 (S : Set X) :
    (∀ U : Set S, IsOpen U → IsOpen (Subtype.val '' U)) ↔ IsOpen S := by
  constructor
  · intro transfers
    simpa only [image_univ, Subtype.range_coe] using transfers univ isOpen_univ
  · exact fun opened => opened.isOpenMap_subtype_val
abbrev OpenSubspaceTransfer := @p047_l27

theorem p047_l33 (F : Set S) :
    IsClosed F ↔ ∃ C : Set X, IsClosed C ∧ Subtype.val '' F = C ∩ S := by
  constructor
  · intro closed
    obtain ⟨C, closedC, rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp closed
    exact ⟨C, closedC, (Subtype.image_preimage_val S C).trans (inter_comm _ _)⟩
  · rintro ⟨C, closedC, trace⟩
    have same : (Subtype.val : S → X) ⁻¹' C = F := by
      rw [← preimage_image_eq F Subtype.val_injective, trace]
      ext x
      exact ⟨fun inside => ⟨inside, x.property⟩, fun both => both.1⟩
    exact same ▸ closedC.preimage continuous_subtype_val
abbrev RelativeClosedTrace := @p047_l33

theorem p048_l02 (B U : Set X) (inside : B ⊆ S) :
    Bᶜ ∩ S = U ∩ S ↔ B = Uᶜ ∩ S := by
  constructor
  · intro trace
    ext x
    constructor
    · exact fun member => ⟨fun other => (trace.symm.subset ⟨other, inside member⟩).1 member,
        inside member⟩
    · exact fun both => Classical.byContradiction fun outside =>
        both.1 (trace.subset ⟨outside, both.2⟩).1
  · rintro rfl
    ext x
    simp only [mem_inter_iff, mem_compl_iff]
    tauto
abbrev ComplementTraceConversion := @p048_l02

theorem p048_l13 (S : Set X) :
    (∀ F : Set S, IsClosed F → IsClosed (Subtype.val '' F)) ↔ IsClosed S := by
  constructor
  · intro transfers
    simpa only [image_univ, Subtype.range_coe] using transfers univ isClosed_univ
  · exact fun closed => closed.isClosedMap_subtype_val
abbrev ClosedSubspaceTransfer := @p048_l13

theorem p048_l20 (B : Set S) :
    Subtype.val '' closure B = closure (Subtype.val '' B) ∩ S := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image B,
    Subtype.image_preimage_val, inter_comm]
abbrev SubspaceClosureTrace := @p048_l20

end Copson.MetricSpaces.Chapter03
