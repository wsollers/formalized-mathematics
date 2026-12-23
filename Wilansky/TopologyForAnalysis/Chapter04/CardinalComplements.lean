import Wilansky.TopologyForAnalysis.Chapter04.Continuity
import Mathlib.SetTheory.Cardinal.Aleph

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Topology Chapter02
open Cardinal hiding univ
open scoped Cardinal
universe u
variable {X : Type u}

def p080_l55 (α : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :=
  ℵ₀ ≤ α ∧ ∀ S : Set X, S ≠ univ → (IsClosed S ↔ #S < α)
abbrev CoCardinal := @p080_l55
theorem problem_4_2_206_a (X : Type u) :
    ∃ α : Cardinal.{u}, @CoCardinal α X ⊥ := by
  refine ⟨Order.succ (max ℵ₀ (#X)),(le_max_left ..).trans (Order.le_succ _),fun S _ => ?_⟩
  exact ⟨fun _ => Order.lt_succ_of_le ((mk_subtype_le _).trans (le_max_right ..)),
    fun _ => (@isOpen_compl_iff X S ⊥).mp trivial⟩
abbrev DiscreteCoCardinal := problem_4_2_206_a
theorem problem_4_2_206_b (X : Type u) : @CoCardinal ℵ₀ X .cofinite := by
  refine ⟨le_rfl,fun S proper => ?_⟩
  rw [example_2_1_9,or_iff_right proper,mk_lt_aleph0_iff]
  exact Set.finite_coe_iff.symm
abbrev CofiniteCoCardinal := problem_4_2_206_b
theorem problem_4_2_206_c (X : Type u) : @CoCardinal ℵ₁ X (CocountableTopology X) := by
  refine ⟨aleph0_lt_aleph_one.le,fun S proper => ?_⟩
  rw [lt_aleph_one_iff,le_aleph0_iff_set_countable]
  obtain ⟨x,outside⟩ := (ne_univ_iff_exists_notMem _).1 proper
  rw [← @isOpen_compl_iff X S (CocountableTopology X)]
  change (Sᶜ.Nonempty → Sᶜᶜ.Countable) ↔ S.Countable
  rw [compl_compl]
  exact ⟨fun small => small ⟨x,outside⟩,fun small _ => small⟩
abbrev CocountableCoCardinal := problem_4_2_206_c
theorem problem_4_2_206_d [TopologicalSpace X] {α : Cardinal.{u}} (small : CoCardinal α X)
    (permutation : Equiv.Perm X) : Continuous permutation := by
  apply continuous_iff_isClosed.2
  intro S closed
  by_cases full : S = univ
  · rw [full,preimage_univ]; exact isClosed_univ
  have proper : permutation ⁻¹' S ≠ univ := by
    intro all
    apply full
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := permutation.surjective y
    exact show x ∈ permutation ⁻¹' S by rw [all]; trivial
  rw [small.2 _ proper,mk_preimage_equiv]
  exact (small.2 _ full).1 closed
abbrev CoCardinalPermutationsContinuous := @problem_4_2_206_d
theorem problem_4_2_206_e_counterexample :
    (∀ e : Equiv.Perm Bool, Continuous[⊤,⊤] e) ∧ ¬ ∃ α, @CoCardinal α Bool ⊤ := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨fun e => problem_4_2_2_b _,?_⟩
  rintro ⟨α,large,small⟩
  have proper : ({true} : Set Bool) ≠ univ := by
    intro full
    have impossible : false ∈ ({true} : Set Bool) := by rw [full]; trivial
    cases impossible
  have closed := (small _ proper).2 (Cardinal.mk_lt_aleph0.trans_le large)
  rcases (TopologicalSpace.isOpen_top_iff _).1 closed.isOpen_compl with empty | full
  · exact proper (compl_empty_iff.1 empty)
  · exact (show true ∈ ({true}ᶜ : Set Bool) by rw [full]; trivial) rfl
abbrev IndiscretePermutationInvariantNotCoCardinal := problem_4_2_206_e_counterexample

end Wilansky.TopologyForAnalysis.Chapter04
