import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter02.OpenFamilies
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter TopologicalSpace Chapter02 Chapter05
variable {X : Type*} [TopologicalSpace X]

def example_8_1_4_def (P : Set X → Prop) (S : Set X) :=
  ∃ family : Set (Set X), family.Countable ∧ (∀ U ∈ family, P U) ∧ ⋃₀ family = S
abbrev SigmaProperty := @example_8_1_4_def

theorem example_8_1_4_real : SigmaCompactSpace ℝ ∧
    ⋃ n : ℕ, Icc (-(n:ℝ)) (n:ℝ) = univ := by
  refine ⟨inferInstance,eq_univ_of_forall fun x => ?_⟩
  obtain ⟨n,bound⟩ := exists_nat_ge |x|
  exact mem_iUnion.mpr ⟨n,abs_le.mp bound⟩
abbrev CompactIntervalExhaustionOfLine := example_8_1_4_real

theorem example_8_1_4_discrete [Uncountable X] [DiscreteTopology X] :
    ¬ SigmaCompactSpace X := fun _ => problem_5_3_5 (X := X) inferInstance
abbrev UncountableDiscreteNotSigmaCompact := @example_8_1_4_discrete

theorem example_8_1_4_finite (S : Set X) : SigmaProperty Set.Finite S ↔ S.Countable := by
  constructor
  · rintro ⟨family,small,finite,rfl⟩
    exact small.sUnion fun U member => (finite U member).countable
  · intro small
    refine ⟨_,small.image (fun x => ({x} : Set X)),?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩; exact finite_singleton _
    · ext; simp
abbrev SigmaFiniteSetsExactlyCountable := @example_8_1_4_finite

theorem example_8_1_4_single {P : Set X → Prop} {S : Set X} (property : P S) :
    SigmaProperty P S :=
  ⟨{S},countable_singleton _,by simpa using property,sUnion_singleton _⟩
abbrev SinglePieceSigmaProperty := @example_8_1_4_single

abbrev p160_l53 (S : Set X) := SigmaProperty IsClosed S
abbrev FSigmaSet := @p160_l53

theorem p160_l55 : FSigmaSet (Ioc (0 : ℝ) 1) := by
  let segment (n : ℕ) := Icc (reciprocal n) 1
  refine ⟨_,countable_range segment,?_,?_⟩
  · rintro _ ⟨n,rfl⟩; exact isClosed_Icc
  · rw [sUnion_range]
    refine Subset.antisymm (iUnion_subset fun n x member =>
      ⟨lt_of_lt_of_le (reciprocalPositive n) member.1,member.2⟩) ?_
    intro x member
    obtain ⟨n,smaller⟩ := smallReciprocal member.1
    exact mem_iUnion.mpr ⟨n,smaller.le,member.2⟩
abbrev HalfOpenUnitSegmentIsFSigma := p160_l55

theorem problem_8_1_2 [Uncountable X] [DiscreteTopology X] :
    SigmaCompactSpace (OnePoint X) ∧ IsEmbedding ((↑) : X → OnePoint X) ∧
      ¬ SigmaCompactSpace X :=
  ⟨inferInstance,OnePoint.isOpenEmbedding_coe.isEmbedding,example_8_1_4_discrete⟩
abbrev SigmaCompactnessNotHereditary := @problem_8_1_2

theorem problem_8_1_8 [T1Space X] {S : Set X} (small : S.Countable) : FSigmaSet S := by
  obtain ⟨family,countable,finite,equality⟩ := (example_8_1_4_finite S).mpr small
  exact ⟨family,countable,fun U member => (finite U member).isClosed,equality⟩
abbrev CountableSetsAreFSigma := @problem_8_1_8

theorem problem_8_1_9_a (S : Set X) : @FSigmaSet X .cofinite S ↔ S = univ ∨ S.Countable := by
  constructor
  · rintro ⟨family,small,closed,rfl⟩
    by_cases full : univ ∈ family
    · exact .inl (eq_univ_of_univ_subset (subset_sUnion_of_mem full))
    · exact .inr (small.sUnion fun U member =>
        (((example_2_1_9 U).mp (closed U member)).resolve_left
          (fun same => full (same ▸ member))).countable)
  · letI : TopologicalSpace X := .cofinite
    haveI := Chapter04.p067_l08 X
    rintro (rfl | small)
    · exact example_8_1_4_single isClosed_univ
    · exact problem_8_1_8 small
abbrev CofiniteFSigmaClassification := @problem_8_1_9_a

theorem problem_8_1_9_b (S : Set X) : @FSigmaSet X ⊤ S ↔ S = ∅ ∨ S = univ := by
  letI : TopologicalSpace X := ⊤
  constructor
  · rintro ⟨family,_,closed,rfl⟩
    by_cases full : univ ∈ family
    · exact .inr (eq_univ_of_univ_subset (subset_sUnion_of_mem full))
    · left
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨U,member,hit⟩
      rcases (isOpen_top_iff _).mp (closed U member).isOpen_compl with empty | whole
      · have whole : U = univ := by rw [← compl_compl U,empty,compl_empty]
        exact full (whole ▸ member)
      · exact (show x ∈ Uᶜ by rw [whole]; trivial) hit
  · rintro (rfl | rfl)
    · exact example_8_1_4_single isClosed_empty
    · exact example_8_1_4_single isClosed_univ
abbrev IndiscreteFSigmaClassification := @problem_8_1_9_b

theorem problem_8_1_10 [SigmaCompactSpace X] : LindelofSpace X := inferInstance
abbrev SigmaCompactImpliesLindelof := @problem_8_1_10

theorem problem_8_1_124 [LocallyCompactSpace X] [LindelofSpace X] :
    SigmaCompactSpace X := by
  choose K compact near using fun x : X => exists_compact_mem_nhds x
  obtain ⟨centers,countable,covers⟩ := LindelofSpace.elim_nhds_subcover K near
  apply SigmaCompactSpace.of_countable _ (countable.image K)
  · rintro _ ⟨x,_,rfl⟩; exact compact x
  · rwa [sUnion_image]
abbrev LindelofLocallyCompactIsSigmaCompact := @problem_8_1_124

end Wilansky.TopologyForAnalysis.Chapter08
