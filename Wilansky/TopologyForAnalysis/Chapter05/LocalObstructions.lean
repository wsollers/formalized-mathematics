import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Wilansky.TopologyForAnalysis.Chapter03.DiscreteClosure
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.DiscreteSubset

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology TopologicalSpace Metric Filter Chapter03

-- Every relatively open neighborhood of the added point in the closed
-- disk meets the circle in more than that point.
theorem problem_5_1_201 :
    ¬ Homeomorphic Plane ↥(insert (EuclideanSpace.single 0 1 : Plane) (ball 0 1)) := by
  let tip : Plane := EuclideanSpace.single 0 1
  let D := insert tip (ball 0 1)
  rintro ⟨change⟩
  haveI : LocallyCompactSpace D := change.locallyCompactSpace_iff.mp inferInstance
  obtain ⟨U,F,opened,closed,equal⟩ := problem_5_4_102 (D := D)
  let circle := sphere (0 : Plane) 1
  have rank : 1 < Module.rank ℝ Plane :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Plane,finrank_euclideanSpace_fin])
  haveI : PreconnectedSpace circle :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank _ _)
  let point : circle := ⟨tip,by simp [circle,tip,mem_sphere]⟩
  haveI : Nontrivial circle := ⟨point,-point,ne_neg_of_mem_unit_sphere ℝ point⟩
  have rim : circle ⊆ F := by
    have inside : ball 0 1 ⊆ F :=
      (subset_insert tip _).trans (equal.le.trans inter_subset_right)
    have bound := closure_minimal inside closed
    rw [closure_ball _ one_ne_zero] at bound
    exact sphere_subset_closedBall.trans bound
  have isolated : (Subtype.val ⁻¹' U : Set ↥circle) = {point} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (equal.le (mem_insert _ _)).1)
    intro q member
    have inDisk : q.val ∈ D := equal.ge ⟨member,rim q.property⟩
    exact Subtype.ext (inDisk.resolve_right (disjoint_left.mp sphere_disjoint_ball q.property))
  apply dense_compl_singleton_iff_not_open.mp (problem_5_2_9_a point)
  rw [← isolated]
  exact opened.preimage continuous_subtype_val
abbrev DiskWithOneBoundaryPointNotPlane := problem_5_1_201

private theorem crowdedNeighborhood {F : Set ℝ} (large : ¬ F.Countable) :
    ∃ x ∈ F, ∀ U : Set ℝ, IsOpen U → x ∈ U → ¬ (U ∩ F).Countable := by
  by_contra! sparse
  choose U opened contains small using fun x : F => sparse x x.property
  obtain ⟨J,few,covers⟩ := (HereditarilyLindelofSpace.isLindelof F).elim_countable_subcover
    U opened (fun x member => mem_iUnion.mpr ⟨⟨x,member⟩,contains _⟩)
  apply large
  apply (few.biUnion (fun i _ => small i)).mono
  intro x member
  obtain ⟨i,selected,hit⟩ := mem_iUnion₂.mp (covers member)
  exact mem_iUnion₂.mpr ⟨i,selected,hit,member⟩

theorem problem_5_4_203 : ∃ S : Set ℝ, ¬ LocallyCompactSpace S ∧
    ∃! x, x ∈ S ∧ AccPt x (𝓟 S) := by
  obtain ⟨D,discrete,large⟩ := problem_3_2_202
  have isolated := discreteTopology_subtype_iff'.mp discrete
  have small : D.Countable := (HereditarilyLindelofSpace.isLindelof D).countable_of_isDiscrete
    (isDiscrete_iff_discreteTopology.mpr discrete)
  obtain ⟨x,adherent,crowded⟩ := crowdedNeighborhood large
  have absent : x ∉ D := by
    intro member
    obtain ⟨U,opened,only⟩ := isolated x member
    have inside : x ∈ U ∩ D := only.ge rfl
    apply crowded U opened inside.1
    apply (countable_singleton x).mono
    rintro y ⟨inU,limit⟩
    by_contra different
    obtain ⟨z,⟨hit,away⟩,sample⟩ := mem_closure_iff.mp limit _
      (opened.inter isOpen_compl_singleton) ⟨inU,different⟩
    exact away (only.le ⟨hit,sample⟩)
  let S := insert x D
  refine ⟨S,fun localSpace => ?_,x,⟨.inl rfl,?_⟩,?_⟩
  · obtain ⟨U,F,opened,closed,equal⟩ := problem_5_4_102 (D := S)
    have bound : closure D ⊆ F :=
      closure_minimal ((subset_insert x D).trans (equal.le.trans inter_subset_right)) closed
    exact crowded U opened (equal.le (.inl rfl)).1
      ((small.insert x).mono fun _ member => equal.ge ⟨member.1,bound member.2⟩)
  · apply accPt_iff_nhds.mpr
    intro N near
    obtain ⟨y,inside,member⟩ := mem_closure_iff_nhds.mp adherent N near
    exact ⟨y,⟨inside,.inr member⟩,fun equal => absent (equal ▸ member)⟩
  · rintro y ⟨same | sample,cluster⟩
    · exact same
    obtain ⟨U,opened,only⟩ := isolated y sample
    have inside : y ∈ U ∩ D := only.ge rfl
    have different : y ≠ x := fun equal => absent (equal ▸ sample)
    obtain ⟨z,⟨⟨hit,away⟩,member⟩,distinct⟩ := accPt_iff_nhds.mp cluster _
      ((opened.inter isOpen_compl_singleton).mem_nhds ⟨inside.1,different⟩)
    exact (distinct (only.le ⟨hit,member.resolve_left away⟩)).elim
abbrev NonlocallyCompactSubspaceWithOneRelativeLimit := problem_5_4_203

end Wilansky.TopologyForAnalysis.Chapter05
