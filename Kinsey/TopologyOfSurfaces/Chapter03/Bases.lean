import Kinsey.TopologyOfSurfaces.Chapter02.Neighborhoods
import Mathlib.Topology.Bases

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Metric TopologicalSpace
open scoped Topology
noncomputable section

variable {X : Type*}

abbrev definition_3_1 (X : Type*) := MetricSpace X
abbrev MetricStructure := definition_3_1

def definition_3_2 (X : Type*) [MetricSpace X] : Set (Set X) :=
  {U | ∃ x : X, ∃ r > 0, U = ball x r}
abbrev MetricDiscs := @definition_3_2

theorem p043_l06 (n : ℕ) (x y z : Chapter02.Point n) :
    0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y) ∧ dist x y = dist y x ∧
    dist x z ≤ dist x y + dist y z ∧
    (∀ U : Set (Chapter02.Point n), IsOpen U ↔ ∀ a ∈ U, ∃ r > 0, ball a r ⊆ U) :=
  ⟨dist_nonneg, dist_eq_zero, dist_comm x y, dist_triangle x y z, fun _ => Metric.isOpen_iff⟩
abbrev EuclideanMetricAndTopology := p043_l06

def definition_3_3 (B : Set (Set X)) : Prop :=
  (∀ x, ∃ U ∈ B, x ∈ U) ∧
  ∀ U ∈ B, ∀ V ∈ B, ∀ x ∈ U ∩ V, ∃ W ∈ B, x ∈ W ∧ W ⊆ U ∩ V
abbrev BasisConditions := @definition_3_3

theorem p043_l24 (B : Set (Set X)) :
    definition_3_3 B ↔ @IsTopologicalBasis X (generateFrom B) B := by
  constructor
  · rintro ⟨cover, refineAt⟩
    exact ⟨refineAt, eq_univ_iff_forall.mpr fun x => mem_sUnion.mpr (cover x), rfl⟩
  · intro h
    exact ⟨fun x => mem_sUnion.mp (eq_univ_iff_forall.mp h.sUnion_eq x), h.exists_subset_inter⟩
abbrev BasisGeneratesTopology := @p043_l24

theorem exercise_3_2 (X : Type*) [MetricSpace X] :
    IsTopologicalBasis (definition_3_2 X) ∧ definition_3_3 (definition_3_2 X) := by
  have h : IsTopologicalBasis (definition_3_2 X) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨x, r, hr, rfl⟩
      exact isOpen_ball
    · intro x U hx hU
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨_, ⟨x, r, hr, rfl⟩, mem_ball_self hr, h⟩
  exact ⟨h, fun x => ⟨_, ⟨x, 1, one_pos, rfl⟩, mem_ball_self one_pos⟩, h.exists_subset_inter⟩
abbrev BallsFormBasis := exercise_3_2

section GivenTopology
variable [TopologicalSpace X] {B : Set (Set X)}

theorem definition_3_4 (h : IsTopologicalBasis B) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ⊆ U := h.isOpen_iff
abbrev OpenByBasis := @definition_3_4

theorem p043_l28 (h : IsTopologicalBasis B) :
    (∀ U ∈ B, IsOpen U) ∧ IsTopologicalBasis {U : Set X | IsOpen U} :=
  ⟨fun _ => h.isOpen, isTopologicalBasis_opens⟩
abbrev BasicSetsAndAllOpens := @p043_l28

theorem theorem_3_5_1 (X : Type*) [TopologicalSpace X] :
    IsOpen (univ : Set X) ∧ IsOpen (∅ : Set X) := ⟨isOpen_univ, isOpen_empty⟩
abbrev TrivialOpens := theorem_3_5_1

theorem theorem_3_5_2 {ι : Type*} {U : ι → Set X} (h : ∀ i, IsOpen (U i)) :
    IsOpen (⋃ i, U i) := isOpen_iUnion h
abbrev ArbitraryOpenUnion := @theorem_3_5_2

theorem theorem_3_5_3 {ι : Type*} [Finite ι] {U : ι → Set X} (h : ∀ i, IsOpen (U i)) :
    IsOpen (⋂ i, U i) := isOpen_iInter_of_finite h
abbrev FiniteOpenIntersection := @theorem_3_5_3

theorem theorem_3_6 (h : IsTopologicalBasis B) (U : Set X) :
    IsOpen U ↔ ∃ C ⊆ B, U = ⋃₀ C := h.open_iff_eq_sUnion
abbrev OpenAsUnion := @theorem_3_6

theorem exercise_3_1 (h : IsTopologicalBasis B) (U : Set X) :
    IsOpen U ↔ ∃ C ⊆ B, U = ⋃₀ C := theorem_3_6 h U
abbrev BasisUnionCriterion := @exercise_3_1

theorem definition_3_7 (C : Set X) : IsClosed C ↔ IsOpen Cᶜ := isOpen_compl_iff.symm
abbrev ClosedByComplement := @definition_3_7

theorem theorem_3_8_1 (X : Type*) [TopologicalSpace X] :
    IsClosed (univ : Set X) ∧ IsClosed (∅ : Set X) := ⟨isClosed_univ, isClosed_empty⟩
abbrev TrivialCloseds := theorem_3_8_1

theorem theorem_3_8_2 {ι : Type*} {C : ι → Set X} (h : ∀ i, IsClosed (C i)) :
    IsClosed (⋂ i, C i) := isClosed_iInter h
abbrev ArbitraryClosedIntersection := @theorem_3_8_2

theorem theorem_3_8_3 {ι : Type*} [Finite ι] {C : ι → Set X} (h : ∀ i, IsClosed (C i)) :
    IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite h
abbrev FiniteClosedUnion := @theorem_3_8_3

theorem exercise_3_4 (X : Type*) [TopologicalSpace X] :
    (IsClosed (univ : Set X) ∧ IsClosed (∅ : Set X)) ∧
    (∀ {ι : Type*} {C : ι → Set X}, (∀ i, IsClosed (C i)) → IsClosed (⋂ i, C i)) ∧
    (∀ {ι : Type*} [Finite ι] {C : ι → Set X}, (∀ i, IsClosed (C i)) → IsClosed (⋃ i, C i)) :=
  ⟨theorem_3_8_1 X, fun h => theorem_3_8_2 h, fun h => theorem_3_8_3 h⟩
abbrev ClosedSetLaws := exercise_3_4

theorem definition_3_11 (A : Set X) (h : IsTopologicalBasis B) :
    IsTopologicalBasis (preimage (Subtype.val : A → X) '' B) := isTopologicalBasis_subtype h A
abbrev RelativeNeighborhoods := @definition_3_11

theorem theorem_3_12_open (A : Set X) (S : Set A) :
    IsOpen S ↔ ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = S :=
  isOpen_induced_iff (f := (Subtype.val : A → X))
abbrev RelativeOpenTrace := @theorem_3_12_open

theorem theorem_3_12_closed (A : Set X) (S : Set A) :
    IsClosed S ↔ ∃ C : Set X, IsClosed C ∧ Subtype.val ⁻¹' C = S :=
  isClosed_induced_iff (f := (Subtype.val : A → X))
abbrev RelativeClosedTrace := @theorem_3_12_closed

theorem exercise_3_7 (A : Set X) (S : Set A) :
    IsClosed S ↔ ∃ C : Set X, IsClosed C ∧ Subtype.val ⁻¹' C = S :=
  theorem_3_12_closed A S
abbrev ClosedSetsOfSubspaces := @exercise_3_7
end GivenTopology

def definition_3_9 (B C : Set (Set X)) := generateFrom B = generateFrom C
abbrev EquivalentBases := @definition_3_9

def RefinesAtPoints (C B : Set (Set X)) :=
  ∀ U ∈ B, ∀ x ∈ U, ∃ V ∈ C, x ∈ V ∧ V ⊆ U

theorem theorem_3_10 {B C : Set (Set X)} (hb : definition_3_3 B) (hc : definition_3_3 C) :
    definition_3_9 B C ↔ RefinesAtPoints C B ∧ RefinesAtPoints B C := by
  have b := (p043_l24 B).mp hb
  have c := (p043_l24 C).mp hc
  constructor
  · intro e
    unfold definition_3_9 at e
    exact ⟨fun U hu => c.isOpen_iff.mp (e ▸ b.isOpen hu),
      fun U hu => b.isOpen_iff.mp (e.symm ▸ c.isOpen hu)⟩
  · rintro ⟨h, k⟩
    apply TopologicalSpace.ext_iff.mpr
    intro U
    rw [b.isOpen_iff, c.isOpen_iff]
    constructor
    · intro hu x hx
      obtain ⟨V,hV,hxV,hVU⟩ := hu x hx
      obtain ⟨W,hW,hxW,hWV⟩ := h V hV x hxV
      exact ⟨W,hW,hxW,hWV.trans hVU⟩
    · intro hu x hx
      obtain ⟨V,hV,hxV,hVU⟩ := hu x hx
      obtain ⟨W,hW,hxW,hWV⟩ := k V hV x hxV
      exact ⟨W,hW,hxW,hWV.trans hVU⟩
abbrev MutualRefinement := @theorem_3_10

theorem exercise_3_5 {B C : Set (Set X)} (hb : definition_3_3 B) (hc : definition_3_3 C) :
    definition_3_9 B C ↔ RefinesAtPoints C B ∧ RefinesAtPoints B C := theorem_3_10 hb hc
abbrev ComparingTwoBases := @exercise_3_5

theorem p046_l19 {B C : Set (Set X)} (h : definition_3_9 B C)
    (P : TopologicalSpace X → Prop) : P (generateFrom B) ↔ P (generateFrom C) :=
  iff_of_eq (congrArg P h)
abbrev TransportTopologicalProperties := @p046_l19

end
end Kinsey.TopologyOfSurfaces.Chapter03
