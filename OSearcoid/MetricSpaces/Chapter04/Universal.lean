import OSearcoid.MetricSpaces.Chapter04.OpenClosed
import OSearcoid.MetricSpaces.Chapter02.RealNearest
import Mathlib.Topology.MetricSpace.Completion

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02 Chapter03
universe u
variable {X : Type u} [MetricSpace X]

abbrev Ray := Ioi (0 : ℝ)

def baseAt (z : X) : X ⊕ Ray → X := Sum.elim id (fun _ => z)
def elevation : X ⊕ Ray → ℝ := Sum.elim (fun _ => 0) Subtype.val
def attachedDistance (z : X) (x y : X ⊕ Ray) :=
  dist (baseAt z x) (baseAt z y) + dist (elevation x) (elevation y)

theorem example_4_6_1_metric (z : X) :
    IsMetric (attachedDistance z) ∧
    (∀ a b : X, attachedDistance z (.inl a) (.inl b) = dist a b) ∧
    (∀ a b : Ray, attachedDistance z (.inr a) (.inr b) = |a.val - b.val|) ∧
    ∀ (a : X) (b : Ray), attachedDistance z (.inl a) (.inr b) = dist a z + b.val := by
  refine ⟨⟨fun _ _ => add_nonneg dist_nonneg dist_nonneg, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b
    rw [attachedDistance, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero,
      dist_eq_zero]
    cases a <;> cases b
    · simp [baseAt, elevation]
    · rename_i a b
      simp [baseAt, elevation, (show 0 < b.val from b.property).ne]
    · rename_i a b
      simp [baseAt, elevation, (show 0 < a.val from a.property).ne']
    · simp [baseAt, elevation, Subtype.ext_iff]
  · intro a b
    unfold attachedDistance
    rw [dist_comm (baseAt z a), dist_comm (elevation a)]
  · intro a b c
    unfold attachedDistance
    linarith [dist_triangle (baseAt z a) (baseAt z b) (baseAt z c),
      dist_triangle (elevation a) (elevation b) (elevation c)]
  · intro a b; simp [attachedDistance, baseAt, elevation]
  · intro a b; simp [attachedDistance, baseAt, elevation, Real.dist_eq]
  intro a b
  simp [attachedDistance, baseAt, elevation, Real.dist_eq, abs_of_pos (show 0 < b.val from b.property)]
abbrev MetricAttachingAPositiveRayAtChosenPoint := @example_4_6_1_metric

theorem p082_l44 (X : Type*) :
    Disjoint (range (Sum.inl : X → X ⊕ Ray)) (range (Sum.inr : Ray → X ⊕ Ray)) ∧
      Function.Injective (Sum.inr : Ray → X ⊕ Ray) ∧
      (∀ a b : Ray, elevation (X := X) (.inr a) ≤ elevation (X := X) (.inr b) ↔ a ≤ b) := by
  refine ⟨disjoint_left.mpr ?_, fun _ _ equal => Sum.inr.inj equal, fun _ _ => Iff.rfl⟩
  rintro _ ⟨_, rfl⟩ ⟨_, equal⟩
  cases equal
abbrev TaggedRayIsADisjointCopy := @p082_l44

theorem example_4_6_1 (z : X) :
    letI attachedSpace := (example_4_6_1_metric z).1.toSpace
    letI := attachedSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let original := range (Sum.inl : X → X ⊕ Ray)
    Isometry (Sum.inl : X → X ⊕ Ray) ∧
    PointDistance (Sum.inl z) (range (Sum.inr : Ray → X ⊕ Ray)) = 0 ∧
      Sum.inl z ∈ original ∩ Boundary original ∧ ¬ IsOpen original := by
  letI attachedSpace := (example_4_6_1_metric z).1.toSpace
  letI := attachedSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let original := range (Sum.inl : X → X ⊕ Ray)
  let ray := range (Sum.inr : Ray → X ⊕ Ray)
  have near : Sum.inl z ∈ closure ray := by
    apply (Metric.mem_closure_iff (s := ray) (a := Sum.inl z)).mpr
    intro r positive
    let t : Ray := ⟨r/2, mem_Ioi.mpr (half_pos positive)⟩
    refine ⟨Sum.inr t, ⟨t, rfl⟩, ?_⟩
    change attachedDistance z (.inl z) (.inr t) < r
    rw [(example_4_6_1_metric z).2.2.2, dist_self, zero_add]
    exact half_lt_self positive
  have outside : ray ⊆ originalᶜ := fun _ member inside => disjoint_left.mp (p082_l44 X).1 inside member
  have edge : Sum.inl z ∈ original ∩ Boundary original :=
    ⟨mem_range_self _, (definition_3_1_1 _ _).mpr ⟨p045_l41 (mem_range_self _),
      mem_closure_iff_infEDist_zero.mp (closure_mono outside near)⟩⟩
  exact ⟨isometry_iff_dist_eq.mpr (example_4_6_1_metric z).2.1,
    mem_closure_iff_infEDist_zero.mp near, edge,
    fun opened => (show (original ∩ Boundary original).Nonempty from ⟨_, edge⟩).ne_empty
      ((definition_4_1_3_open _).mp opened)⟩
abbrev NoInhabitedMetricSpaceIsUniversallyOpen := @example_4_6_1

theorem theorem_4_6_2 {line : ℝ → X} (copy : Isometry line) : IsClosed (range line) := by
  apply closure_subset_iff_isClosed.mp
  intro z limit
  obtain ⟨point, member, attained⟩ := theorem_2_8_4 copy z
  have same : z = point := edist_eq_zero.mp
    (attained.trans (mem_closure_iff_infEDist_zero.mp limit))
  exact same.symm ▸ member
abbrev RealLineClosedInAnyMetricExtension := @theorem_4_6_2

def definition_4_6_3 (X : Type u) [MetricSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (f : X → Y), Isometry f → IsClosed (range f)
abbrev UniversallyClosed {X : Type u} [MetricSpace X] := definition_4_6_3 X

theorem universalIffComplete : UniversallyClosed (X := X) ↔ CompleteSpace X := by
  constructor
  · intro universal
    have copy : Isometry ((↑) : X → UniformSpace.Completion X) :=
      UniformSpace.Completion.coe_isometry
    exact (completeSpace_iff_isComplete_range copy.isUniformEmbedding.isUniformInducing).mpr
      (universal _ _ copy).isComplete
  intro complete Y metric f copy
  letI := complete
  exact copy.isClosedEmbedding.isClosed_range

theorem p083_l14 : UniversallyClosed (X := ℝ) := fun _ _ _ copy => theorem_4_6_2 copy
abbrev RealLineCompleteByUniversalClosedness := p083_l14

end OSearcoid.MetricSpaces.Chapter04
