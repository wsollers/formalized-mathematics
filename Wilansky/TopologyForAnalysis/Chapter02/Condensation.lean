import Wilansky.TopologyForAnalysis.Chapter02.SeparationExamples
import Mathlib.Topology.Perfect
import Mathlib.Topology.Order.IsLUB
import Mathlib.Data.Nat.Pairing

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology Filter
variable {X : Type*}

section
variable [TopologicalSpace X]

def problem_2_5_201_condensation (S : Set X) := {x | ∀ N ∈ 𝓝 x, ¬ (N ∩ S).Countable}
abbrev CondensationPoints := @problem_2_5_201_condensation
abbrev problem_2_5_201_self (S : Set X) := Preperfect S
abbrev SelfDense := @problem_2_5_201_self
theorem problem_2_5_201_perfect (S : Set X) : Perfect S ↔ IsClosed S ∧ SelfDense S := perfect_def
abbrev PerfectSetCriterion := @problem_2_5_201_perfect

private theorem condensationClosed (S : Set X) : IsClosed (CondensationPoints S) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x outside
  change ¬ ∀ N ∈ 𝓝 x, ¬ (N ∩ S).Countable at outside
  push Not at outside
  obtain ⟨N,near,small⟩ := outside
  obtain ⟨U,included,opened,inside⟩ := mem_nhds_iff.1 near
  exact mem_of_superset (opened.mem_nhds inside) fun y member condenses =>
    condenses N (mem_of_superset (opened.mem_nhds member) included) small

private theorem countableExceptions [TopologicalSpace.SecondCountableTopology X] (S : Set X) :
    (S \ CondensationPoints S).Countable := by
  obtain ⟨basis,countable,_,generates⟩ := TopologicalSpace.exists_countable_basis X
  let sparse := {U ∈ basis | (U ∩ S).Countable}
  have few : sparse.Countable := countable.mono (sep_subset _ _)
  have small : (⋃ U ∈ sparse, U ∩ S).Countable := few.biUnion fun _ member => member.2
  apply small.mono
  rintro x ⟨inside,outside⟩
  change ¬ ∀ N ∈ 𝓝 x, ¬ (N ∩ S).Countable at outside
  push Not at outside
  obtain ⟨N,near,thin⟩ := outside
  obtain ⟨U,member,contains,included⟩ := generates.mem_nhds_iff.1 near
  have smaller : U ∩ S ⊆ N ∩ S := fun _ both => ⟨included both.1,both.2⟩
  exact mem_biUnion (show U ∈ sparse from ⟨member,thin.mono smaller⟩) ⟨contains,inside⟩

theorem problem_2_5_201_a (S : Set ℝ) : Perfect (CondensationPoints S) := by
  refine ⟨condensationClosed _,preperfect_iff_nhds.2 fun x condenses N near => ?_⟩
  by_contra! only
  apply condenses N near
  apply ((countableExceptions S).union (countable_singleton x)).mono
  rintro y ⟨inside,member⟩
  by_cases limit : y ∈ CondensationPoints S
  · exact .inr (only y ⟨inside,limit⟩)
  · exact .inl ⟨member,limit⟩
abbrev PerfectCondensationKernel := problem_2_5_201_a

theorem problem_2_5_201_b {F : Set ℝ} (closed : IsClosed F) :
    ∃ P C : Set ℝ, Perfect P ∧ C.Countable ∧ F = P ∪ C := by
  obtain ⟨C,P,small,perfect,equal⟩ := exists_countable_union_perfect_of_isClosed closed
  exact ⟨P,C,perfect,small,equal.trans (union_comm _ _)⟩
abbrev PerfectCountableDecomposition := @problem_2_5_201_b

theorem problem_2_5_202_corrected [Nonempty X] :
    ¬ ∀ S : Set X, (interior S).Nonempty ↔ S.Infinite := by
  intro criterion
  have large := (criterion univ).1 (by rw [interior_univ]; exact univ_nonempty)
  letI : Infinite X := infinite_univ_iff.1 large
  let encode := Nat.pairEquiv.toEmbedding.trans (_root_.Infinite.natEmbedding X)
  let column (n : ℕ) := range (fun k => encode (n,k))
  have many (n : ℕ) : (column n).Infinite := infinite_range_of_injective
    (fun i j equal => congrArg Prod.snd (encode.injective equal))
  choose choosePoint inside using fun n => (criterion _).2 (many n)
  have unique (i j : ℕ) (member : choosePoint j ∈ column i) : i = j := by
    obtain ⟨k,first⟩ := member
    obtain ⟨l,second⟩ := interior_subset (inside j)
    exact congrArg Prod.fst (encode.injective (first.trans second.symm))
  have injection : Function.Injective choosePoint := by
    intro i j equal
    exact unique i j (equal ▸ interior_subset (inside i))
  obtain ⟨x,interiorPoint⟩ := (criterion _).2 (infinite_range_of_injective injection)
  obtain ⟨i,rfl⟩ := interior_subset interiorPoint
  have singleton : interior (range choosePoint) ∩ interior (column i) ⊆ {choosePoint i} := by
    rintro y ⟨chosen,member⟩
    obtain ⟨j,rfl⟩ := interior_subset chosen
    rw [unique i j (interior_subset member)]
    rfl
  exact (criterion _).1 ⟨_,interior_maximal singleton (isOpen_interior.inter isOpen_interior)
    ⟨interiorPoint,inside i⟩⟩ (finite_singleton _)
abbrev InfiniteSetsCannotCharacterizeInterior := @problem_2_5_202_corrected

theorem problem_2_5_202_counterexample [IsEmpty X] (S : Set X) :
    (interior S).Nonempty ↔ S.Infinite :=
  ⟨fun ⟨x,_⟩ => isEmptyElim x, fun large => (large (toFinite S)).elim⟩
abbrev EmptySpaceInteriorException := @problem_2_5_202_counterexample
end

theorem problem_2_5_203 [MetricSpace X] [ExtremallyDisconnected X] : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.2
  intro x
  by_contra notOpen
  have near (ε : ℝ) (positive : 0 < ε) : ∃ y, dist y x < ε ∧ y ≠ x := by
    by_contra! separated
    exact notOpen (Metric.isOpen_singleton_iff.2 ⟨ε,positive,separated⟩)
  let distances := {r : ℝ | 0 < r ∧ ∃ y, dist y x = r}
  have bound : IsGLB distances 0 := by
    refine ⟨fun _ member => member.1.le, fun r lower => le_of_not_gt fun positive => ?_⟩
    obtain ⟨y,small,different⟩ := near r positive
    exact small.not_ge (lower (show dist y x ∈ distances from ⟨dist_pos.mpr different,y,rfl⟩))
  obtain ⟨y,_,different⟩ := near 1 one_pos
  obtain ⟨r,decreases,_,vanishes,attained⟩ :=
    bound.exists_seq_strictAnti_tendsto_of_notMem (fun member => lt_irrefl _ member.1)
      ⟨dist y x,dist_pos.mpr different,y,rfl⟩
  let shells (offset : ℕ) := ⋃ n : ℕ, (fun z => dist z x) ⁻¹'
    Ioo (r (4*n+offset+2)) (r (4*n+offset))
  have opened (offset) : IsOpen (shells offset) :=
    isOpen_iUnion fun _ => isOpen_Ioo.preimage (continuous_id.dist continuous_const)
  have limit (offset) : x ∈ closure (shells offset) := by
    apply Metric.mem_closure_iff.2
    intro ε positive
    obtain ⟨n,eventuallySmall⟩ := eventually_atTop.1 (vanishes.eventually (gt_mem_nhds positive))
    obtain ⟨point,distance⟩ := (attained (4*n+offset+1)).2
    refine ⟨point,mem_iUnion.2 ⟨n,?_⟩,?_⟩
    · change dist point x ∈ Ioo _ _
      rw [distance]
      exact ⟨decreases (by omega),decreases (by omega)⟩
    · rw [dist_comm,distance]
      exact eventuallySmall _ (by omega)
  have apart : Disjoint (shells 0) (shells 2) := by
    apply disjoint_left.2
    intro z first second
    obtain ⟨i,left⟩ := mem_iUnion.1 first
    obtain ⟨j,right⟩ := mem_iUnion.1 second
    by_cases order : i ≤ j
    · exact (lt_trans left.1 right.2).not_ge (decreases.antitone (by omega))
    · exact (lt_trans right.1 left.2).not_ge (decreases.antitone (by omega))
  exact disjoint_left.1 (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen apart
    (opened 0) (opened 2)) (limit 0) (limit 2)
abbrev ExtremallyDisconnectedMetricDiscrete := @problem_2_5_203

theorem problem_2_5_204 :
    ∃ first second : TopologicalSpace (Fin 3),
      (∀ U, IsOpen[second] U → U.Nonempty → (@interior _ first U).Nonempty) ∧ ¬ first ≤ second := by
  obtain ⟨first,firstOpens⟩ := (p029_l20 _).1 (problem_2_1_2 ({0} : Set (Fin 3)))
  obtain ⟨second,secondOpens⟩ := (p029_l20 _).1 (problem_2_1_2 ({0,1} : Set (Fin 3)))
  letI := first
  have singleton : IsOpen ({0} : Set (Fin 3)) := (firstOpens _).1 (.inr (.inl rfl))
  refine ⟨first,second,?_,?_⟩
  · intro U opened inhabited
    have contains : (0 : Fin 3) ∈ U := by
      rcases (secondOpens U).2 opened with rfl | rfl | rfl
      · exact (inhabited.ne_empty rfl).elim
      · simp
      · trivial
    exact ⟨0,interior_maximal (singleton_subset_iff.2 contains) singleton rfl⟩
  · intro finer
    have impossible := (firstOpens _).2 (finer _ ((secondOpens {0,1}).1 (.inr (.inl rfl))))
    rcases impossible with empty | single | full
    · simpa using Set.ext_iff.mp empty 0
    · simpa using Set.ext_iff.mp single 1
    · simpa using Set.ext_iff.mp full 2
abbrev InteriorTestDoesNotImplyRefinement := problem_2_5_204

theorem problem_2_5_205 :
    ∃ first second : TopologicalSpace (Fin 3),
      (∀ S, @Dense _ first S → @Dense _ second S) ∧ ¬ first ≤ second := by
  obtain ⟨first,second,thick,notFiner⟩ := problem_2_5_204
  refine ⟨first,second,fun S dense => ?_,notFiner⟩
  letI := second
  apply dense_iff_inter_open.2
  intro U opened inhabited
  have large := thick U opened inhabited
  letI := first
  obtain ⟨x,inside,member⟩ := dense_iff_inter_open.1 dense _ isOpen_interior large
  exact ⟨x,interior_subset inside,member⟩
abbrev DensityTestDoesNotImplyRefinement := problem_2_5_205

end Wilansky.TopologyForAnalysis.Chapter02
