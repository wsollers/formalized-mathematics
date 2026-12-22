import Wilansky.TopologyForAnalysis.Chapter02.OpenFamilies
import Mathlib.Data.Set.Countable
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Tauto

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology
variable {X : Type*}

theorem problem_2_1_1_a : ¬ IsOpen (Ico (0 : ℝ) 1) := by
  intro opened
  have endpoint : (0 : ℝ) ∈ interior (Ico 0 1) := by rw [opened.interior_eq]; simp
  simp [interior_Ico] at endpoint
abbrev HalfOpenNotOpen := problem_2_1_1_a

theorem problem_2_1_1_b : ¬ IsClosed (Ico (0 : ℝ) 1) := by
  intro closed
  have endpoint : (1 : ℝ) ∈ closure (Ico 0 1) := by rw [closure_Ico zero_ne_one]; simp
  rw [closed.closure_eq] at endpoint
  exact lt_irrefl _ endpoint.2
abbrev HalfOpenNotClosed := problem_2_1_1_b

theorem problem_2_1_2 (S : Set X) : IsTopology ({∅, S, univ} : Set (Set X)) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro U (rfl | rfl | rfl) V (rfl | rfl | rfl) <;> simp
  · intro parts included _
    by_cases whole : univ ∈ parts
    · exact Or.inr (Or.inr (eq_univ_of_univ_subset (subset_sUnion_of_mem whole)))
    by_cases present : S ∈ parts
    · refine Or.inr (.inl (Subset.antisymm (sUnion_subset ?_) (subset_sUnion_of_mem present)))
      intro U member
      rcases included member with rfl | rfl | equal
      · exact empty_subset _
      · exact Subset.rfl
      · exact (whole (equal ▸ member)).elim
    · refine Or.inl (eq_empty_of_subset_empty (sUnion_subset ?_))
      intro U member
      rcases included member with rfl | equal | equal
      · exact Subset.rfl
      · exact (present (equal ▸ member)).elim
      · exact (whole (equal ▸ member)).elim
abbrev OneIntermediateOpen := @problem_2_1_2

theorem problem_2_1_3 (X : Type*) :
    (⊥ : TopologicalSpace X) = ⊤ ↔ Subsingleton X := by
  constructor
  · intro same
    refine ⟨fun x y => ?_⟩
    have opened : IsOpen[⊤] ({y} : Set X) := by rw [← same]; trivial
    have whole := ((TopologicalSpace.isOpen_top_iff _).1 opened).resolve_left (singleton_ne_empty _)
    exact show x ∈ ({y} : Set X) by rw [whole]; trivial
  · intro small
    symm
    apply eq_bot_of_singletons_open
    intro x
    exact (TopologicalSpace.isOpen_top_iff _).2 (.inr (eq_univ_of_forall fun y => small.elim y x))
abbrev ExtremeTopologiesAgree := problem_2_1_3

theorem problem_2_1_4 :
    ¬ IsTopology ({∅, {0}, {1}, univ} : Set (Set (Fin 3))) := by
  intro topology
  have included : ({ {0}, {1} } : Set (Set (Fin 3))) ⊆ {∅, {0}, {1}, univ} := by
    intro U member
    simp only [mem_insert_iff, mem_singleton_iff] at member ⊢
    tauto
  have member := topology.2.2.2 _ included (insert_nonempty _ _)
  simp only [sUnion_insert, sUnion_singleton, mem_insert_iff, mem_singleton_iff] at member
  rcases member with equal | equal | equal | equal
  · simpa using Set.ext_iff.mp equal 0
  · simpa using Set.ext_iff.mp equal 1
  · simpa using Set.ext_iff.mp equal 0
  · simpa using Set.ext_iff.mp equal 2
abbrev TwoIntermediateOpensCanFail := problem_2_1_4

private theorem rayCriterion (U : Set ℝ) :
    U = ∅ ∨ U = univ ∨ (∃ a, U = Ioi a) ↔
      ∀ x ∈ U, ∃ a < x, Ioi a ⊆ U := by
  constructor
  · rintro (rfl | rfl | ⟨a,rfl⟩) x member
    · contradiction
    · obtain ⟨smaller, below⟩ := exists_lt x
      exact ⟨smaller, below, subset_univ _⟩
    · exact ⟨a, member, Subset.rfl⟩
  intro localRay
  rcases U.eq_empty_or_nonempty with empty | inhabited
  · exact .inl empty
  right
  by_cases whole : U = univ
  · exact .inl whole
  obtain ⟨outside, missing⟩ := (Set.ne_univ_iff_exists_notMem U).mp whole
  have lower : BddBelow U := by
    refine ⟨outside, fun x member => le_of_not_gt fun below => ?_⟩
    obtain ⟨a, left, contained⟩ := localRay x member
    exact missing (contained (left.trans below))
  refine .inr ⟨sInf U, Set.ext fun x => ?_⟩
  constructor
  · intro member
    obtain ⟨a, left, contained⟩ := localRay x member
    obtain ⟨b, right, smaller⟩ := exists_between left
    exact csInf_lt_of_lt lower (contained right) smaller
  · intro above
    obtain ⟨y, member, smaller⟩ := exists_lt_of_csInf_lt inhabited above
    obtain ⟨a, left, contained⟩ := localRay y member
    exact contained (left.trans smaller)

theorem problem_2_1_5_a :
    IsTopology {U : Set ℝ | U = ∅ ∨ U = univ ∨ ∃ a, U = Ioi a} := by
  refine ⟨.inl rfl, .inr (.inl rfl), ?_, ?_⟩
  · intro U first V second
    apply (rayCriterion _).2
    rintro x ⟨left, right⟩
    obtain ⟨a, belowA, rayA⟩ := (rayCriterion U).1 first x left
    obtain ⟨b, belowB, rayB⟩ := (rayCriterion V).1 second x right
    exact ⟨max a b, max_lt belowA belowB, subset_inter
      ((Ioi_subset_Ioi (le_max_left a b)).trans rayA)
      ((Ioi_subset_Ioi (le_max_right a b)).trans rayB)⟩
  · intro parts included _
    apply (rayCriterion _).2
    rintro x ⟨U, member, inside⟩
    obtain ⟨a, below, ray⟩ := (rayCriterion U).1 (included member) x inside
    exact ⟨a, below, ray.trans (subset_sUnion_of_mem member)⟩
abbrev OpenUpperRays := problem_2_1_5_a

theorem problem_2_1_5_b :
    ¬ IsTopology {U : Set ℝ | U = ∅ ∨ U = univ ∨ ∃ a, U = Ici a} := by
  intro topology
  let parts := Ici '' Ioi (0 : ℝ)
  have union : ⋃₀ parts = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, positive,rfl⟩, above⟩
      exact mem_Ioi.mpr ((mem_Ioi.mp positive).trans_le (mem_Ici.mp above))
    · exact fun positive => ⟨Ici x, ⟨x,positive,rfl⟩, mem_Ici.mpr le_rfl⟩
  have member := topology.2.2.2 parts (by
    rintro _ ⟨a, _, rfl⟩
    exact .inr (.inr ⟨a,rfl⟩)) ⟨Ici 1, 1, mem_Ioi.mpr one_pos, rfl⟩
  rw [union] at member
  rcases member with empty | whole | ⟨a,equal⟩
  · exact (nonempty_Ioi _).ne_empty empty
  · simpa using Set.ext_iff.mp whole 0
  · have positive : 0 < a := mem_Ioi.mp ((Set.ext_iff.mp equal a).2 (mem_Ici.mpr le_rfl))
    have impossible : a ≤ a/2 :=
      mem_Ici.mp ((Set.ext_iff.mp equal _).1 (mem_Ioi.mpr (half_pos positive)))
    linarith
abbrev ClosedUpperRaysFail := problem_2_1_5_b

theorem problem_2_1_6_a [TopologicalSpace X] : IsClosed (∅ : Set X) ∧ IsClosed (univ : Set X) :=
  ⟨isClosed_empty,isClosed_univ⟩
abbrev EmptyAndWholeClosed := @problem_2_1_6_a

theorem problem_2_1_6_b [TopologicalSpace X] (family : Set (Set X)) (finite : family.Finite)
    (closed : ∀ F ∈ family, IsClosed F) : IsClosed (⋃₀ family) := by
  rw [sUnion_eq_biUnion]
  exact finite.isClosed_biUnion closed
abbrev FiniteClosedUnion := @problem_2_1_6_b

theorem problem_2_1_6_c [TopologicalSpace X] (family : Set (Set X))
    (closed : ∀ F ∈ family, IsClosed F) : IsClosed (⋂₀ family) := isClosed_sInter closed
abbrev ArbitraryClosedIntersection := @problem_2_1_6_c

theorem problem_2_1_101 [Infinite X] :
    ¬ IsTopology {F : Set X | IsClosed[.cofinite] F} := by
  have closedForm (F : Set X) : IsClosed[.cofinite] F ↔ F.Finite ∨ F = univ :=
    (example_2_1_9 F).trans or_comm
  simp only [closedForm]
  exact example_2_1_5 X
abbrev ClosedSetsMayFail := @problem_2_1_101

theorem problem_2_1_102 [Finite X] [TopologicalSpace X] :
    IsTopology {F : Set X | IsClosed F} :=
  ⟨isClosed_empty, isClosed_univ, fun _ first _ second => IsClosed.inter first second,
    fun family included _ => problem_2_1_6_b family (toFinite _)
      (fun _ member => included member)⟩
abbrev FiniteClosedTopology := @problem_2_1_102

def problem_2_1_103 (X : Type*) : TopologicalSpace X where
  IsOpen U := U.Nonempty → Uᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter _ _ first second := by
    rintro ⟨x,left,right⟩
    rw [compl_inter]
    exact (first ⟨x,left⟩).union (second ⟨x,right⟩)
  isOpen_sUnion _ members := by
    rintro ⟨x,U,member,inside⟩
    exact (members U member ⟨x,inside⟩).mono fun _ outside contained =>
      outside (subset_sUnion_of_mem member contained)
abbrev CocountableTopology := problem_2_1_103

theorem problem_2_1_104 (X : Type*) [Countable X] : CocountableTopology X = ⊥ :=
  bot_unique fun _ _ _ => to_countable _
abbrev CountableCocountableDiscrete := problem_2_1_104

end Wilansky.TopologyForAnalysis.Chapter02
