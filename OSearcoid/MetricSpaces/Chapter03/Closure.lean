import OSearcoid.MetricSpaces.Chapter03.Families
import OSearcoid.MetricSpaces.Chapter03.Cantor

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric Chapter02
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

theorem definition_3_6_1_closure (S : Set X) : closure S = S ∪ Boundary S :=
  closure_eq_self_union_frontier S
abbrev ClosureByAdjoiningBoundary := @definition_3_6_1_closure

theorem definition_3_6_1_interior (S : Set X) : interior S = S \ Boundary S :=
  (self_sdiff_frontier S).symm
abbrev InteriorByRemovingBoundary := @definition_3_6_1_interior

def definition_3_6_1_exterior (S : Set X) : Set X := (closure S)ᶜ
abbrev Exterior {X : Type*} [MetricSpace X] := @definition_3_6_1_exterior X _

theorem p062_l39 :
    let S := Ioo (0:ℝ) 1
    Subtype.val '' closure (univ : Set S) ≠ closure S ∧
      Subtype.val '' interior (univ : Set ClosedPieces) ≠ interior ClosedPieces := by
  intro S
  constructor
  · intro same
    have endpoint : (0 : ℝ) ∈ closure S := by
      rw [show S = Ioo 0 1 from rfl, closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    rw [← same] at endpoint
    obtain ⟨point, _, value⟩ := endpoint
    exact point.property.1.ne' value
  intro same
  have included : ClosedPieces ⊆ Ici (0:ℝ) := by
    rintro t (first | second)
    · exact first.1
    · exact le_trans (by norm_num : (0:ℝ) ≤ 7) second.1
  have endpoint : (0:ℝ) ∈ interior ClosedPieces := by
    rw [← same, interior_univ]
    exact ⟨⟨0, by simp [ClosedPieces]⟩, mem_univ _, rfl⟩
  have impossible := interior_mono included endpoint
  rw [interior_Ici] at impossible
  exact (lt_irrefl (0:ℝ)) impossible
abbrev ClosureAndInteriorDependOnAmbientSpace := p062_l39

theorem example_3_6_2 (X : Type*) [MetricSpace X] :
    closure (∅ : Set X) = ∅ ∧ interior (∅ : Set X) = ∅ ∧
    closure (univ : Set X) = univ ∧ interior (univ : Set X) = univ :=
  ⟨closure_empty, interior_empty, closure_univ, interior_univ⟩
abbrev TrivialSetsFixedByClosureAndInterior := @example_3_6_2

theorem example_3_6_3 :
    closure rationalLine = univ ∧ closure rationalLineᶜ = univ ∧
    interior rationalLine = ∅ ∧ interior rationalLineᶜ = ∅ := by
  rw [definition_3_6_1_closure, definition_3_6_1_closure, definition_3_6_1_interior,
    definition_3_6_1_interior, example_3_2_4.1, example_3_2_4.2.1]
  simp
abbrev RationalAndIrrationalClosureInterior := example_3_6_3

theorem example_3_6_4 {D : Set ℂ} (inner : ball 0 1 ⊆ D) (outer : D ⊆ closedBall 0 1) :
    Boundary D = sphere 0 1 ∧ closure D = closedBall 0 1 ∧ interior D = ball 0 1 :=
  ⟨example_3_1_4 inner outer,
    Subset.antisymm (closure_minimal outer isClosed_closedBall)
      ((closure_ball (0 : ℂ) one_ne_zero).symm.subset.trans (closure_mono inner)),
    Subset.antisymm ((interior_mono outer).trans_eq (interior_closedBall _ one_ne_zero))
      (interior_maximal inner isOpen_ball)⟩
abbrev DiscClosureAndInterior := @example_3_6_4

theorem example_3_6_5_bounded {a b : ℝ} (order : a < b) :
    ∀ S ∈ ({Ioo a b, Ico a b, Ioc a b, Icc a b} : Set (Set ℝ)),
      closure S = Icc a b ∧ interior S = Ioo a b := by
  intro S member
  simp only [mem_insert_iff, mem_singleton_iff] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨closure_Ioo order.ne, isOpen_Ioo.interior_eq⟩
  · exact ⟨closure_Ico order.ne, interior_Ico⟩
  · exact ⟨closure_Ioc order.ne, interior_Ioc⟩
  · exact ⟨isClosed_Icc.closure_eq, interior_Icc⟩
abbrev BoundedIntervalsShareClosureAndInterior := @example_3_6_5_bounded

theorem example_3_6_5_rays (a b : ℝ) :
    closure (Ioi a) = Ici a ∧ closure (Ici a) = Ici a ∧
    interior (Ioi a) = Ioi a ∧ interior (Ici a) = Ioi a ∧
    closure (Iio b) = Iic b ∧ closure (Iic b) = Iic b ∧
    interior (Iio b) = Iio b ∧ interior (Iic b) = Iio b ∧
    closure (Icc a a) = Icc a a ∧ interior (Icc a a) = ∅ ∧
    closure (univ : Set ℝ) = univ ∧ interior (univ : Set ℝ) = univ :=
  ⟨closure_Ioi a, isClosed_Ici.closure_eq, isOpen_Ioi.interior_eq, interior_Ici,
    closure_Iio b, isClosed_Iic.closure_eq, isOpen_Iio.interior_eq, interior_Iic,
    isClosed_Icc.closure_eq, by rw [interior_Icc]; simp, closure_univ, interior_univ⟩
abbrev RaysPointAndLineClosureInterior := example_3_6_5_rays

theorem example_3_6_6 : closure cantorSet = cantorSet ∧ interior cantorSet = ∅ :=
  ⟨isClosed_cantorSet.closure_eq, by rw [definition_3_6_1_interior, example_3_3_3, sdiff_self]⟩
abbrev ClosedThinCantorSet := example_3_6_6

theorem p063_l32 (S : Set X) : closure (Boundary S) = Boundary S :=
  isClosed_frontier.closure_eq
abbrev BoundaryAlreadyClosed := @p063_l32

theorem question_3_6_7 :
    interior (sphere (0:ℂ) 1) = ∅ ∧ interior (Boundary rationalLine) = univ :=
  ⟨by rw [← frontier_closedBall _ one_ne_zero]; exact interior_frontier isClosed_closedBall,
    by rw [example_3_2_4.1, interior_univ]⟩
abbrev BoundariesCanHaveFullInterior := question_3_6_7

theorem theorem_3_6_8_i (S : Set X) : closure S = S ∪ AccumulationPoints S := by
  rw [accumulation_eq_derivedSet, closure_eq_self_union_derivedSet]
abbrev ClosureByAddingAccumulationPoints := @theorem_3_6_8_i

theorem theorem_3_6_8_ii (S : Set X) : interior S = S \ AccumulationPoints Sᶜ := by
  rw [interior_eq_compl_closure_compl, theorem_3_6_8_i, compl_union, compl_compl, sdiff_eq]
abbrev InteriorExcludesComplementAccumulation := @theorem_3_6_8_ii

theorem theorem_3_6_9_i (S : Set X) : (interior S)ᶜ = closure Sᶜ := closure_compl.symm
abbrev InteriorComplementDuality := @theorem_3_6_9_i

theorem theorem_3_6_9_ii (S : Set X) : Exterior S = interior Sᶜ := interior_compl.symm
abbrev ExteriorIsComplementInterior := @theorem_3_6_9_ii

theorem theorem_3_6_10_i (S : Set X) : closure S = {x | PointDistance x S = 0} :=
  Set.ext fun _ => mem_closure_iff_infEDist_zero
abbrev ClosureByZeroDistance := @theorem_3_6_10_i

theorem theorem_3_6_10_ii (S : Set X) : Exterior S = {x | 0 < PointDistance x S} := by
  rw [Exterior, definition_3_6_1_exterior, theorem_3_6_10_i]
  exact Set.ext fun _ => bot_lt_iff_ne_bot.symm
abbrev ExteriorByPositiveDistance := @theorem_3_6_10_ii

theorem theorem_3_6_10_iii (S : Set X) : interior S = {x | 0 < PointDistance x Sᶜ} := by
  rw [← theorem_3_6_10_ii, theorem_3_6_9_ii, compl_compl]
abbrev InteriorByPositiveComplementDistance := @theorem_3_6_10_iii

theorem corollary_3_6_11_i (A : Set X) : Diameter (closure A) = Diameter A := by
  rcases A.eq_empty_or_nonempty with rfl | inhabited
  · rw [closure_empty]
  rw [diameter_nonempty inhabited.closure, diameter_nonempty inhabited, ediam_closure]
abbrev DiameterIgnoresClosure := @corollary_3_6_11_i

theorem corollary_3_6_11_ii (w : X) (A : Set X) :
    PointDistance w A ≤ PointDistance w (Boundary A) :=
  le_infEDist.mpr fun _ member => pointDistance_le_closure (frontier_subset_closure member)
abbrev BoundaryDistanceDominatesSetDistance := @corollary_3_6_11_ii

theorem corollary_3_6_11_iii (w : X) (A : Set X) : PointDistance w (closure A) = PointDistance w A :=
  infEDist_closure
abbrev PointDistanceIgnoresClosure := @corollary_3_6_11_iii

theorem example_3_6_12_diameter : Diameter (interior rationalLine) = ⊥ ∧ Diameter rationalLine = ⊤ := by
  rw [example_3_6_3.2.2.1, ← corollary_3_6_11_i rationalLine, example_3_6_3.1]
  exact ⟨example_2_1_2_empty _, (example_2_1_5_unbounded 0 0).2.2.2.2⟩
abbrev RationalInteriorChangesDiameter := example_3_6_12_diameter

theorem example_3_6_12_distance (x : ℝ) :
    PointDistance x rationalLine = 0 ∧ PointDistance x (interior rationalLine) = ∞ :=
  ⟨(example_2_2_3 x).1, by rw [example_3_6_3.2.2.1]; exact infEDist_empty⟩
abbrev RationalInteriorChangesEveryPointDistance := example_3_6_12_distance

theorem corollary_3_6_13 (S : Set X) :
    Disjoint (interior S) (Boundary S) ∧ Disjoint (interior S) (Exterior S) ∧
    Disjoint (Boundary S) (Exterior S) ∧ interior S ∪ Boundary S ∪ Exterior S = univ := by
  refine ⟨Set.disjoint_left.mpr (fun _ core edge => edge.2 core),
    Set.disjoint_left.mpr (fun _ core outside => outside (interior_subset_closure core)),
    Set.disjoint_left.mpr (fun _ edge outside => outside edge.1), ?_⟩
  rw [Boundary, ← closure_eq_interior_union_frontier, Exterior, definition_3_6_1_exterior,
    union_compl_self]
abbrev InteriorBoundaryExteriorPartition := @corollary_3_6_13

end OSearcoid.MetricSpaces.Chapter03
