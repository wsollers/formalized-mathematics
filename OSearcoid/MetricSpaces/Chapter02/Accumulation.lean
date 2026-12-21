import OSearcoid.MetricSpaces.Chapter02.DistanceBounds
import Mathlib.Topology.DerivedSet
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Chapter01
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {A B S : Set X} {x : X}

def definition_2_5_1 (S : Set X) : Set X :=
  {x | x ∈ S ∧ PointDistance x (S \ {x}) ≠ 0}
abbrev IsolatedPoints {X : Type*} [MetricSpace X] := @definition_2_5_1 X _

theorem example_2_5_2 (X : Type*) :
    letI := (example_1_1_7 X).toSpace
    IsolatedPoints (univ : Set X) = univ := by
  classical
  letI := (example_1_1_7 X).toSpace
  apply eq_univ_of_forall
  intro x
  refine ⟨mem_univ _, ?_⟩
  have lower : 1 ≤ PointDistance x (univ \ {x}) := by
    apply le_infEDist.mpr
    rintro y ⟨_, different⟩
    have unequal : x ≠ y := (show y ≠ x from different).symm
    rw [edist_dist]
    change 1 ≤ ENNReal.ofReal (discrete x y)
    simp [discrete, unequal]
  exact (zero_lt_one.trans_le lower).ne'
abbrev DiscreteSpaceIsolated := @example_2_5_2

theorem finite_puncture (finite : S.Finite) (x : X) :
    PointDistance x (S \ {x}) ≠ 0 := by
  intro zero
  have member := (mem_iff_infEDist_zero_of_closed (finite.sdiff (t := {x})).isClosed).mpr zero
  exact member.2 rfl

theorem p046_l25 (finite : S.Finite) (large : S.Nontrivial) :
    ∃ r : ℝ, 0 < r ∧ IsLeast {d : ℝ | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ d = dist a b} r ∧
      ∀ x ∈ S, ENNReal.ofReal r ≤ PointDistance x (S \ {x}) := by
  let pairs := {p : X × X | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2}
  have boundedPairs : pairs.Finite :=
    (finite.prod finite).subset fun _ pair => ⟨pair.1, pair.2.1⟩
  obtain ⟨a, left, b, right, different⟩ := large
  obtain ⟨p, member, least⟩ := Set.exists_min_image pairs (fun q => dist q.1 q.2)
    boundedPairs ⟨(a, b), left, right, different⟩
  refine ⟨dist p.1 p.2, dist_pos.mpr member.2.2, ⟨⟨p.1, member.1, p.2, member.2.1,
    member.2.2, rfl⟩, ?_⟩, fun x inside => le_infEDist.mpr ?_⟩
  · rintro _ ⟨x, hx, y, hy, unequal, rfl⟩
    exact least (x, y) ⟨hx, hy, unequal⟩
  rintro y ⟨other, distinct⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (least (x, y) ⟨inside, other, (show y ≠ x from distinct).symm⟩)
abbrev UniformMinimumFiniteSeparation := @p046_l25

theorem theorem_2_5_6 (finite : S.Finite) : IsolatedPoints S = S :=
  Subset.antisymm (fun _ isolated => isolated.1)
    (fun x member => ⟨member, finite_puncture finite x⟩)
abbrev FiniteSetsAreIsolated := @theorem_2_5_6

theorem theorem_2_5_7 (included : A ⊆ B) : A ∩ IsolatedPoints B ⊆ IsolatedPoints A := by
  rintro x ⟨member, _, separated⟩
  refine ⟨member, fun zero => separated ?_⟩
  exact nonpos_iff_eq_zero.mp ((infEDist_anti (fun _ h => ⟨included h.1, h.2⟩ :
    A \ {x} ⊆ B \ {x})).trans_eq zero)
abbrev IsolationRestricts := @theorem_2_5_7

def definition_2_6_1 (S : Set X) : Set X :=
  {x | PointDistance x (S \ {x}) = 0}
abbrev AccumulationPoints {X : Type*} [MetricSpace X] := @definition_2_6_1 X _

theorem accumulation_eq_derivedSet (S : Set X) : AccumulationPoints S = derivedSet S := by
  ext x
  change infEDist x (S \ {x}) = 0 ↔ x ∈ derivedSet S
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
    mem_closure_iff_infEDist_zero]

theorem accumulation_iff : x ∈ AccumulationPoints S ↔
    ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ x ∧ dist x y < ε := by
  change infEDist x (S \ {x}) = 0 ↔ _
  rw [← mem_closure_iff_infEDist_zero, Metric.mem_closure_iff]
  simp only [mem_sdiff, mem_singleton_iff, Ne, and_assoc]

theorem theorem_2_6_4_i (outside : x ∉ S) :
    x ∈ AccumulationPoints S ↔ PointDistance x S = 0 := by
  change PointDistance x (S \ {x}) = 0 ↔ _
  rw [show S \ {x} = S by ext y; simp; grind]
abbrev ExternalAccumulationCriterion := @theorem_2_6_4_i

theorem theorem_2_6_4_ii (inside : x ∈ S) :
    x ∈ AccumulationPoints S ↔ x ∉ IsolatedPoints S := by
  simp [IsolatedPoints, definition_2_5_1, AccumulationPoints, definition_2_6_1, inside]
abbrev InternalAccumulationCriterion := @theorem_2_6_4_ii

theorem theorem_2_6_4_iii (x : X) (S : Set X) :
    x ∈ AccumulationPoints S ↔ x ∉ IsolatedPoints S ∧ PointDistance x S = 0 := by
  by_cases inside : x ∈ S
  · rw [theorem_2_6_4_ii inside, p045_l41 inside, and_true]
  simp [theorem_2_6_4_i inside, IsolatedPoints, definition_2_5_1, inside]
abbrev AccumulationByNonisolationAndClosure := @theorem_2_6_4_iii

theorem theorem_2_6_5 (included : A ⊆ B) : AccumulationPoints A ⊆ AccumulationPoints B := by
  rw [accumulation_eq_derivedSet, accumulation_eq_derivedSet]
  exact derivedSet_mono _ _ included
abbrev AccumulationMonotone := @theorem_2_6_5

theorem p048_l10 {Z : Set X} (included : S ⊆ Z) (z : Z) :
    PointDistance z ((Subtype.val ⁻¹' S : Set Z) \ {z}) = PointDistance z.val (S \ {z.val}) := by
  have image : Subtype.val '' ((Subtype.val ⁻¹' S : Set Z) \ {z}) = S \ {z.val} := by
    ext x
    constructor
    · rintro ⟨y, ⟨member, different⟩, rfl⟩
      exact ⟨member, fun equal => different (Subtype.ext equal)⟩
    rintro ⟨member, different⟩
    exact ⟨⟨x, included member⟩, ⟨member, fun equal =>
      different (congrArg Subtype.val (show (⟨x, included member⟩ : Z) = z from equal))⟩, rfl⟩
  rw [← image]
  exact (infEDist_image isometry_subtype_coe).symm
abbrev PuncturedDistanceInSubspace := @p048_l10

theorem theorem_2_6_6 {Z : Set X} (included : S ⊆ Z) :
    Subtype.val '' AccumulationPoints (Subtype.val ⁻¹' S : Set Z) =
      Z ∩ AccumulationPoints S := by
  ext x
  constructor
  · rintro ⟨z, limit, rfl⟩
    exact ⟨z.property, (p048_l10 included z).symm.trans limit⟩
  rintro ⟨member, limit⟩
  exact ⟨⟨x, member⟩, (p048_l10 included ⟨x, member⟩).trans limit, rfl⟩
abbrev AccumulationInSubspace := @theorem_2_6_6

end OSearcoid.MetricSpaces.Chapter02
