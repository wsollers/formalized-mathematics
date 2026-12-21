import Wilansky.TopologyForAnalysis.Chapter13.Equicontinuity
import Wilansky.TopologyForAnalysis.Chapter03.Fan
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter07.Subsequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter
open scoped Uniformity
variable {X Y Z : Type*}
abbrev definition_13_4_1_a := @Chapter03.ClosureSequential
abbrev ClosureBySequences := @definition_13_4_1_a -- 312:18-21 | Closure points may be reached by sequences from the set. | =ClosureSequential
def definition_13_4_1_b (Z : Type*) [TopologicalSpace Z] :=
  ∀ A : Set Z, ∀ x ∈ closure A, ∃ B ⊆ A, B.Countable ∧ x ∈ closure B
abbrev CountableTightness := definition_13_4_1_b -- 312:18-21 | Every closure point is supported by a countable subset.
theorem p312_l22_a [TopologicalSpace Z] [FirstCountableTopology Z] :
    FrechetUrysohnSpace Z := inferInstance
abbrev FirstCountableImpliesClosureBySequences := @p312_l22_a -- 312:22-23 | First countability gives sequential witnesses to closure. | =FirstCountableClosureSequential
theorem p312_l22_b [TopologicalSpace Z] [FrechetUrysohnSpace Z] : CountableTightness Z := by
  intro A x adherent
  obtain ⟨u,member,limit⟩ := mem_closure_iff_seq_limit.mp adherent
  exact ⟨range u,range_subset_iff.mpr member,countable_range _,
    mem_closure_of_tendsto limit (Eventually.of_forall fun n => mem_range_self _)⟩
abbrev SequenceClosureGivesCountableTightness := @p312_l22_b -- 312:22-23 | The range of the witnessing sequence gives a countable support.
abbrev p312_l23_a := Chapter03.problem_3_1_203_b
abbrev CountableFanSeparatesFirstCountability := p312_l23_a -- 312:23-25 | The countable fan separates closure by sequences from first countability. | =CountableFrechetFan

variable [TopologicalSpace X]
def definition_13_4_2 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  {f : X → Y | Continuous f}
abbrev PointwiseMaps := definition_13_4_2 -- 312:26-32 | Continuous functions are a subset of the ordinary product, carrying its subspace topology.

variable [MetricSpace Y]
def definition_13_4_3 (f : X → Y) (x : X) (ε : ℝ) :=
  {g ∈ PointwiseMaps X Y | dist (g x) (f x) < ε}
abbrev CoordinateBall := @definition_13_4_3 -- 312:39-41 | A single evaluation specifies an open neighborhood at a positive radius.

lemma finiteSupport {f : X → Y} {U : Set (X → Y)} (near : U ∈ 𝓝 f) :
    ∃ K : Set X, K.Finite ∧ ∃ ε > 0, ∀ g, (∀ x ∈ K, dist (g x) (f x) < ε) → g ∈ U := by
  obtain ⟨V,entourage,inside⟩ := UniformSpace.mem_nhds_iff.mp near
  have basis := p303_l47 (id : (X → Y) → X → Y) {S | S.Finite}
    ⟨∅,finite_empty⟩ (directedOn_of_sup_mem fun _ _ => Finite.union)
  rw [finiteConvergence,uniformSpace_comap_id] at basis
  obtain ⟨⟨K,W⟩,⟨finite,member⟩,small⟩ := basis.mem_iff.mp entourage
  obtain ⟨ε,positive,ball⟩ := Metric.uniformity_basis_dist.mem_iff.mp member
  exact ⟨K,finite,ε,positive,fun g bound =>
    inside (small (show (f,g) ∈ TestRelation id K W from
      fun x hx => ball (by change dist (f x) (g x) < ε; rw [dist_comm]; exact bound x hx)))⟩

lemma finiteApproximation {A : Set (X → Y)} {f : X → Y} (adherent : f ∈ closure A)
    {K : Set X} (finite : K.Finite) {ε : ℝ} (positive : 0 < ε) :
    ∃ g ∈ A, ∀ x ∈ K, dist (g x) (f x) < ε := by
  have near : ∀ᶠ g in 𝓝 f, ∀ x ∈ K, dist (g x) (f x) < ε :=
    (eventually_all_finite finite).mpr fun x _ => (continuous_apply x).continuousAt
      (Metric.ball_mem_nhds _ positive)
  obtain ⟨g,close,member⟩ := mem_closure_iff_nhds.mp adherent _ near
  exact ⟨g,member,close⟩

variable [CompactSpace X] {A : Set (X → Y)} {f : X → Y}
theorem lemma_13_4_1 (members : A ⊆ PointwiseMaps X Y) (regular : Continuous f)
    (adherent : f ∈ closure A) (n : ℕ) {ε : ℝ} (positive : 0 < ε) :
    ∃ B ⊆ A, B.Finite ∧ ∀ z : Fin n → X, ∃ g ∈ B, ∀ i, g ∈ CoordinateBall f (z i) ε := by
  let covers (g : A) := {z : Fin n → X | ∀ i, dist (g.val (z i)) (f (z i)) < ε}
  have opened (g : A) : IsOpen (covers g) := by
    simp only [covers,setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (((show Continuous g.val from members g.property).comp (continuous_apply i)).dist
        (regular.comp (continuous_apply i))) continuous_const
  have full : (univ : Set (Fin n → X)) ⊆ ⋃ g, covers g := by
    intro z _
    obtain ⟨g,member,near⟩ := finiteApproximation adherent (finite_range z) positive
    exact mem_iUnion.mpr ⟨⟨g,member⟩,fun i => near _ (mem_range_self i)⟩
  obtain ⟨indices,cover⟩ := isCompact_univ.elim_finite_subcover covers opened full
  refine ⟨Subtype.val '' (indices : Set A),image_subset_iff.mpr (fun g _ => g.property),
    indices.finite_toSet.image _,fun z => ?_⟩
  obtain ⟨g,member,near⟩ := mem_iUnion₂.mp (cover (mem_univ z))
  exact ⟨g.val,mem_image_of_mem _ member,fun i => ⟨members g.property,near i⟩⟩
abbrev FiniteSimultaneousApproximation := @lemma_13_4_1 -- 312:42-313:15 | Compact finite powers give a finite family approximating at every tuple of the prescribed length. | IsCompact.elim_finite_subcover

theorem theorem_13_4_1 : CountableTightness (PointwiseMaps X Y) := by
  classical
  intro S u adherent
  let A := (Subtype.val : PointwiseMaps X Y → X → Y) '' S
  have member : A ⊆ PointwiseMaps X Y := by rintro _ ⟨g,_,rfl⟩; exact g.property
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image] at adherent
  have chooseSets (p : ℕ × ℕ) := lemma_13_4_1 member
    (show Continuous u.val from u.property) adherent p.1
      (show (0 : ℝ) < 1 / (p.2+1 : ℝ) by positivity)
  choose B inside finite approximates using chooseSets
  let T := ⋃ p, B p
  have sub : T ⊆ A := iUnion_subset inside
  let inclusion := (Subtype.val : PointwiseMaps X Y → X → Y)
  refine ⟨inclusion ⁻¹' T,fun g hit => ?_,
    (countable_iUnion fun p => (finite p).countable).preimage Subtype.val_injective,?_⟩
  · obtain ⟨h,member,equal⟩ := sub hit
    exact Subtype.ext equal ▸ member
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨K,small,ε,positive,sufficient⟩ := finiteSupport near
  letI := small.fintype
  let enum := (Fintype.equivFin K).symm
  obtain ⟨m,precision⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds positive)).exists
  let p := (Fintype.card K,m)
  obtain ⟨g,selected,bound⟩ := approximates p fun i => (enum i).val
  have belongs := mem_iUnion.mpr (show ∃ q, g ∈ B q from ⟨p,selected⟩)
  refine ⟨g,sufficient g ?_,⟨⟨g,member (sub belongs)⟩,belongs,rfl⟩⟩
  intro x hx
  obtain ⟨i,equal⟩ := enum.surjective ⟨x,hx⟩
  have close : dist (g (enum i).val) (u.val (enum i).val) < 1 / (m+1 : ℝ) := (bound i).2
  rw [equal] at close
  exact close.trans precision
abbrev CompactSourceCountablePointTightness := @theorem_13_4_1 -- 313:17-25 | Taking countably many finite approximating families witnesses each point of the relative closure.
abbrev problem_13_4_102_a := @lemma_13_4_1
abbrev FiniteApproximationWithoutCompactTarget := @problem_13_4_102_a -- 318:17-18 | The finite tuple argument only uses the metric of the target. | =FiniteSimultaneousApproximation
abbrev problem_13_4_102_b := @theorem_13_4_1
abbrev PointTightnessWithoutCompactTarget := @problem_13_4_102_b -- 318:17-18 | Compactness of the metric range is not needed for countable tightness. | =CompactSourceCountablePointTightness

end Wilansky.TopologyForAnalysis.Chapter13
