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

section PermutationInvariant
variable [TopologicalSpace X] (allowed : ∀ e : Equiv.Perm X, Continuous e)
include allowed

private theorem closedCopy {S Y : Set X} (closed : IsClosed S)
    (outer : #Y = #(Sᶜ : Set X)) (inner : #(Yᶜ : Set X) = #S) : IsClosed Yᶜ := by
  classical
  obtain ⟨p⟩ := Cardinal.eq.1 outer
  obtain ⟨q⟩ := Cardinal.eq.1 inner
  let e : Equiv.Perm X := (Equiv.Set.sumCompl Y).symm.trans
    ((Equiv.sumCongr p q).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S)))
  have same : Yᶜ = e ⁻¹' S := by
    ext x
    by_cases inside : x ∈ Y
    · have image : e x = p ⟨x,inside⟩ := by
        simp [e,Equiv.Set.sumCompl_symm_apply_of_mem inside]
      have outside : e x ∉ S := image ▸ (p ⟨x,inside⟩).2
      exact ⟨fun missing => (missing inside).elim,fun member => (outside member).elim⟩
    · have image : e x = q ⟨x,inside⟩ := by
        simp [e,Equiv.Set.sumCompl_symm_apply_of_notMem inside]
      simp [inside,image]
  rw [same]
  exact closed.preimage (allowed e)

private theorem closedOfSeparated {S T : Set X} (closed : IsClosed S)
    (separate : ∀ y ∉ T, ∃ e : Equiv.Perm X, (∀ x ∈ T, e x ∈ S) ∧ e y ∉ S) : IsClosed T := by
  choose e into outside using separate
  have same : T = ⋂ (y) (missing : y ∉ T), e y missing ⁻¹' S := by
    ext x
    simp only [mem_iInter,mem_preimage]
    exact ⟨fun inside y missing => into y missing x inside,
      fun every => by_contra fun missing => outside x missing (every x missing)⟩
  rw [same]
  exact isClosed_iInter fun y => isClosed_iInter fun missing =>
    closed.preimage (allowed (e y missing))

private theorem closedOfSmaller {S T : Set X} (closed : IsClosed S) (proper : S ≠ univ)
    (smaller : #T ≤ #S) : IsClosed T := by
  classical
  obtain ⟨z,missed⟩ := (ne_univ_iff_exists_notMem _).1 proper
  have partialCase (extend : ∀ (A : Set X) (f : A ↪ X), #A ≤ #T + 1 →
      ∃ g : X ≃ X, ∀ x : A, g x = f x) : IsClosed T := by
    refine closedOfSeparated allowed closed fun y missing => ?_
    obtain ⟨i⟩ := smaller
    let f : ((insert y T : Set X) : Type u) → X := fun x => if inside : x.1 ∈ T then i ⟨x,inside⟩ else z
    have injective : Function.Injective f := by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ same
      by_cases insideA : a ∈ T <;> by_cases insideB : b ∈ T <;>
        simp only [f,insideA,insideB,dite_true,dite_false] at same
      · have := i.injective (Subtype.ext same)
        exact Subtype.ext (Subtype.mk.inj this)
      · exact (missed (same ▸ (i _).2)).elim
      · exact (missed (same.symm ▸ (i _).2)).elim
      · exact Subtype.ext ((ha.resolve_right insideA).trans (hb.resolve_right insideB).symm)
    obtain ⟨g,agrees⟩ := extend _ ⟨f,injective⟩ (mk_insert_le)
    refine ⟨g,fun x inside => ?_,?_⟩
    · rw [agrees ⟨x,Or.inr inside⟩]
      simp [f,inside]
    · rw [agrees ⟨y,Or.inl rfl⟩]
      simpa [f,missing] using missed
  rcases finite_or_infinite X with finite | infinite
  · exact partialCase fun A f _ => extend_function_finite f ⟨Equiv.refl X⟩
  rcases (mk_set_le T).lt_or_eq with less | equal
  · refine partialCase fun A f bound => extend_function_of_lt f (bound.trans_lt ?_)
      ⟨Equiv.refl X⟩
    exact add_lt_of_lt (aleph0_le_mk X) less (one_lt_aleph0.trans_le (aleph0_le_mk X))
  have whole : #S = #X := le_antisymm (mk_set_le S) (equal ▸ smaller)
  rcases le_total (#(Sᶜ : Set X)) (#(Tᶜ : Set X)) with fewer | more
  · obtain ⟨i⟩ := fewer
    have same : T = ⋂ y : (Tᶜ : Set X),
        (range fun x => ((Equiv.swap (i ⟨z,missed⟩) y) (i x) : X))ᶜ := by
      ext x
      simp only [mem_iInter,mem_compl_iff,mem_range,not_exists]
      refine ⟨fun inside y w same => (Equiv.swap (i ⟨z,missed⟩) y (i w)).2 (same ▸ inside),
        fun every => by_contra fun missing => every ⟨x,missing⟩ ⟨z,missed⟩ ?_⟩
      rw [Equiv.swap_apply_left]
    rw [same]
    refine isClosed_iInter fun y => closedCopy allowed closed
      (mk_range_eq _ (Subtype.val_injective.comp ((Equiv.injective _).comp i.injective))) ?_
    refine le_antisymm (whole ▸ mk_set_le _) (whole ▸ equal ▸ mk_le_mk_of_subset ?_)
    rintro _ inside ⟨w,rfl⟩
    exact (Equiv.swap (i ⟨z,missed⟩) y (i w)).2 inside
  · obtain ⟨k⟩ := more
    have triple : #(X × ULift.{u} (Fin 3)) = #T := by
      rw [equal,mk_prod,lift_id,lift_id]
      exact mul_eq_left (aleph0_le_mk X) ((mk_lt_aleph0.le).trans (aleph0_le_mk X)) (by simp)
    obtain ⟨φ⟩ := Cardinal.eq.1 triple
    let spare (n : Fin 3) : ((range k)ᶜ : Set _) → X := fun r => φ (r.1.1,⟨n⟩)
    have injective (n) : Function.Injective (spare n) := by
      intro a b same
      have := φ.injective (Subtype.ext same)
      exact Subtype.ext (Subtype.ext (congrArg Prod.fst this))
    let Y (n : Fin 3) : Set X := Tᶜ ∪ range (spare n)
    have piece (n) (n_ne : n ≠ 2) : IsClosed (Y n)ᶜ := by
      refine closedCopy allowed closed ?_ ?_
      · rw [mk_union_of_disjoint,mk_range_eq _ (injective n),← mk_range_eq k k.injective,
          mk_sum_compl]
        refine disjoint_left.2 ?_
        rintro _ outside ⟨r,rfl⟩
        exact outside (φ _).2
      · refine le_antisymm (whole ▸ mk_set_le _) ?_
        rw [whole]
        refine mk_le_of_injective (f := fun x : X => (⟨φ (x,⟨2⟩),?_⟩ : ((Y n)ᶜ : Set X))) ?_
        · rintro (outside | ⟨r,same⟩)
          · exact outside (φ _).2
          · have := φ.injective (Subtype.ext same)
            exact n_ne (congrArg (fun p => p.2.down) this)
        · intro a b same
          have := φ.injective (Subtype.ext (Subtype.mk.inj same))
          exact congrArg Prod.fst this
    have same : T = (Y 0)ᶜ ∪ (Y 1)ᶜ := by
      ext x
      constructor
      · intro inside
        by_contra neither
        simp only [mem_union,mem_compl_iff,not_or,not_not] at neither
        obtain ⟨r,first⟩ := neither.1.resolve_left (not_not.2 inside)
        obtain ⟨s,second⟩ := neither.2.resolve_left (not_not.2 inside)
        have := φ.injective (Subtype.ext (first.trans second.symm))
        exact absurd (congrArg (fun p => p.2.down) this) (by simp)
      · rintro (outside | outside) <;> exact by_contra fun missing => outside (Or.inl missing)
    rw [same]
    exact (piece 0 (by decide)).union (piece 1 (by decide))

-- The indiscrete topology is allowed as well: added because of Errata Wilansky-019.
theorem problem_4_2_206_e_corrected :
    ‹TopologicalSpace X› = ⊤ ∨ ∃ α : Cardinal.{u}, CoCardinal α X := by
  by_cases trivial_ : ∀ S : Set X, IsClosed S → S ≠ univ → S = ∅
  · left
    refine top_unique (fun U (opened : IsOpen U) => ?_)
    by_cases full : Uᶜ = univ
    · rw [compl_univ_iff.1 full]; exact @isOpen_empty X ⊤
    · rw [compl_empty_iff.1 (trivial_ _ opened.isClosed_compl full)]; exact @isOpen_univ X ⊤
  right
  push Not at trivial_
  obtain ⟨S₀,closed₀,proper₀,inhabited₀⟩ := trivial_
  let bounds : Set Cardinal.{u} := {c | ∀ S : Set X, IsClosed S → S ≠ univ → #S < c}
  have bounded : bounds.Nonempty :=
    ⟨Order.succ #X,fun S _ _ => Order.lt_succ_of_le (mk_set_le S)⟩
  refine ⟨max ℵ₀ (sInf bounds),le_max_left ..,fun S proper => ⟨fun closed =>
    (csInf_mem bounded S closed proper).trans_le (le_max_right ..),fun small => ?_⟩⟩
  rcases lt_max_iff.1 small with finite | below
  · rw [← biUnion_of_singleton S]
    refine (lt_aleph0_iff_set_finite.1 finite).isClosed_biUnion fun x _ => ?_
    refine closedOfSmaller allowed closed₀ proper₀ ?_
    rw [mk_singleton,Cardinal.one_le_iff_ne_zero]
    exact mk_ne_zero_iff.2 inhabited₀.to_subtype
  · have beaten : sInf bounds ∉ {c | c ≤ #S} := not_le.2 below
    have : #S ∉ bounds := fun member => beaten (csInf_le' member)
    simp only [bounds,mem_setOf_eq,not_forall,not_lt] at this
    obtain ⟨S',closed,proper',larger⟩ := this
    exact closedOfSmaller allowed closed proper' larger
end PermutationInvariant
abbrev PermutationInvariantIndiscreteOrCoCardinal := @problem_4_2_206_e_corrected

end Wilansky.TopologyForAnalysis.Chapter04
