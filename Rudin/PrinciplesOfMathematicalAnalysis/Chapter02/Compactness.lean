import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Closure
import Mathlib.Topology.Compactness.Compact

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology
universe u

def definition_2_29 {X : Type*} [MetricSpace X] (Y E : Set X) : Prop :=
  ∀ p ∈ E, ∃ r > 0, ∀ q ∈ Y, dist p q < r → q ∈ E
abbrev OpenRelativeToSubspace := @definition_2_29

theorem helper_relative_open_iff {X : Type*} [MetricSpace X] (Y E : Set X) (hEY : E ⊆ Y) :
    definition_2_29 Y E ↔ IsOpen ((Subtype.val : Y → X) ⁻¹' E) := by
  rw [Metric.isOpen_iff]
  constructor
  · intro h p hp
    obtain ⟨r,hr,hsub⟩ := h p.val hp
    refine ⟨r,hr,?_⟩
    intro q hq
    exact hsub q.val q.property (by
      change dist q.val p.val < r at hq
      rwa [dist_comm] at hq)
  · intro h p hp
    obtain ⟨r,hr,hsub⟩ := h ⟨p,hEY hp⟩ hp
    refine ⟨r,hr,?_⟩
    intro q hq hd
    exact hsub (show (⟨q,hq⟩ : Y) ∈ Metric.ball ⟨p,hEY hp⟩ r by
      change dist q p < r
      rwa [dist_comm])
abbrev RelativeOpennessIsSubtypeOpenness := @helper_relative_open_iff

theorem theorem_2_30 {X : Type*} [MetricSpace X] (Y E : Set X) (hEY : E ⊆ Y) :
    definition_2_29 Y E ↔ ∃ G : Set X, IsOpen G ∧ E = Y ∩ G := by
  rw [helper_relative_open_iff Y E hEY,isOpen_induced_iff]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    ext x
    constructor
    · intro hx
      refine ⟨hEY hx,?_⟩
      have hm : (⟨x,hEY hx⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' E := hx
      rw [← he] at hm; exact hm
    · rintro ⟨hy,hg⟩
      have hm : (⟨x,hy⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' G := hg
      rw [he] at hm; exact hm
  · rintro ⟨G,hG,rfl⟩
    refine ⟨G,hG,?_⟩
    ext x; simp only [Set.mem_preimage,Set.mem_inter_iff,x.property,true_and]
abbrev RelativelyOpenSetsAreIntersectionsWithAmbientOpenSets := @theorem_2_30

def definition_2_31 {X I : Type*} [MetricSpace X] (E : Set X) (G : I → Set X) : Prop :=
  (∀ i, IsOpen (G i)) ∧ E ⊆ ⋃ i, G i
abbrev OpenCover := @definition_2_31

def definition_2_32 {X : Type u} [MetricSpace X] (K : Set X) : Prop :=
  ∀ (I : Type u) (G : I → Set X), definition_2_31 K G →
    ∃ t : Finset I, K ⊆ ⋃ i ∈ t, G i
abbrev CompactByFiniteSubcovers := @definition_2_32

theorem helper_compact_iff {X : Type u} [MetricSpace X] (K : Set X) :
    definition_2_32 K ↔ IsCompact K := by
  rw [isCompact_iff_finite_subcover]
  constructor
  · intro h I G hG hcover; exact h I G ⟨hG,hcover⟩
  · intro h I G hG; exact h G hG.1 hG.2
abbrev SourceCompactnessAgreesWithMathlib := @helper_compact_iff

theorem finite_sets_compact {X : Type*} [MetricSpace X] (K : Set X) (hK : K.Finite) :
    definition_2_32 K := (helper_compact_iff K).mpr hK.isCompact
abbrev EveryFiniteSetIsCompact := @finite_sets_compact

theorem theorem_2_33 {X : Type*} [MetricSpace X] (Y K : Set X) (hKY : K ⊆ Y) :
    definition_2_32 K ↔ definition_2_32 ((Subtype.val : Y → X) ⁻¹' K) := by
  rw [helper_compact_iff,helper_compact_iff,
    Topology.IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe]
  rw [Set.inter_eq_right.mpr hKY]
abbrev CompactnessIndependentOfAmbientSubspace := @theorem_2_33

theorem metric_space_open_and_closed_in_itself (X : Type*) [MetricSpace X] :
    definition_2_18f (Set.univ : Set X) ∧ definition_2_18d (Set.univ : Set X) :=
  ⟨(helper_open_iff _).mpr isOpen_univ,(helper_closed_iff _).mpr isClosed_univ⟩
abbrev WholeMetricSpaceIsOpenAndClosedInItself := @metric_space_open_and_closed_in_itself

theorem theorem_2_34 {X : Type*} [MetricSpace X] (K : Set X) (hK : definition_2_32 K) :
    definition_2_18d K := (helper_closed_iff K).mpr ((helper_compact_iff K).mp hK).isClosed
abbrev CompactMetricSubsetsAreClosed := @theorem_2_34

theorem theorem_2_34_separating_balls {X : Type*} [MetricSpace X] (p q : X) (hpq : p ≠ q) :
    0 < dist p q/3 ∧ Disjoint (Metric.ball p (dist p q/3)) (Metric.ball q (dist p q/3)) := by
  have hp : 0 < dist p q := dist_pos.mpr hpq
  refine ⟨by positivity,?_⟩
  rw [Set.disjoint_left]
  intro z hz hq
  have h1 : dist p z < dist p q/3 := by simpa [Metric.mem_ball,dist_comm] using hz
  have h2 : dist z q < dist p q/3 := hq
  have ht := dist_triangle p z q
  linarith
abbrev DisjointSmallBallsSeparateDistinctPoints := @theorem_2_34_separating_balls

theorem theorem_2_35 {X : Type*} [MetricSpace X] (F K : Set X) (hFK : F ⊆ K)
    (hF : definition_2_18d F) (hK : definition_2_32 K) : definition_2_32 F :=
  (helper_compact_iff F).mpr (((helper_compact_iff K).mp hK).of_isClosed_subset
    ((helper_closed_iff F).mp hF) hFK)
abbrev ClosedSubsetOfCompactSetIsCompact := @theorem_2_35

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
