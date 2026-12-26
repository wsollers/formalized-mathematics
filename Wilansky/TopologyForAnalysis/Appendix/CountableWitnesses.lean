import Wilansky.TopologyForAnalysis.Chapter03.Fan
import Wilansky.TopologyForAnalysis.Chapter05.CountableCovers
import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter02 Chapter03 Chapter05 Chapter12

theorem p362_l52 : ∃ t : TopologicalSpace (Option ℕ+),
    @T2Space _ t ∧ @FrechetUrysohnSpace _ t ∧ ¬ @FirstCountableTopology _ t := by
  obtain ⟨blocks,_,_,_,away,failure⟩ := problem_3_1_208_c
  letI := BlockFan none blocks
  refine ⟨_,⟨?_⟩,problem_3_1_203_a none blocks,
    fun countable => failure (countable.nhds_generated_countable _)⟩
  have closed (x : Option ℕ+) : IsOpen ({x}ᶜ : Set (Option ℕ+)) := by
    intro _ k
    exact (finite_singleton x).subset fun _ hit => not_not.mp hit.2
  intro x y different
  by_cases special : x = none
  · exact ⟨{y}ᶜ,{y},closed _,away _ (special ▸ different),different,rfl,disjoint_compl_left⟩
  · exact ⟨{x},{x}ᶜ,away _ (Ne.symm special),closed _,rfl,different.symm,disjoint_compl_right⟩
abbrev HausdorffCountableFrechetFanNotFirstCountable := p362_l52

private theorem rightDenseSample (S : Set ℝ) :
    ∃ D : Set S, D.Countable ∧ ∀ x : S, ∀ b > x.val, ∃ y ∈ D, y.val ∈ Ico x.val b := by
  obtain ⟨ordinary,few,dense⟩ := exists_countable_dense S
  let isolated : Set S := {x | ∃ b > x.val, ∀ y : S, y.val ∉ Ioo x.val b}
  choose upper bigger gap using fun x : isolated => x.property
  choose tag left right using fun x => exists_rat_btwn (bigger x)
  have ordered (x y : isolated) (same : tag x = tag y) : y.val.val ≤ x.val.val := by
    by_contra! less
    exact gap x y.val ⟨less,(left y).trans (same ▸ right x)⟩
  haveI : Countable isolated := Function.Injective.countable (f := tag) fun x y same =>
    Subtype.ext (Subtype.ext (le_antisymm (ordered y x same.symm) (ordered x y same)))
  refine ⟨ordinary ∪ isolated,few.union (Set.to_countable isolated),fun x b greater => ?_⟩
  by_cases alone : x ∈ isolated
  · exact ⟨x,.inr alone,le_rfl,greater⟩
  obtain ⟨y,hit⟩ : ∃ y : S, y.val ∈ Ioo x.val b := by
    by_contra! empty
    exact alone ⟨b,greater,empty⟩
  obtain ⟨z,inside,member⟩ := mem_closure_iff.mp (dense y) _
    (isOpen_Ioo.preimage (continuous_subtype_val (p := (· ∈ S)))) hit
  exact ⟨z,.inl member,inside.1.le,inside.2⟩

theorem p377_l48 :
    letI := RightHalfOpenTopology
    FirstCountableTopology ℝ ∧ (∀ S : Set ℝ, SeparableSpace S) ∧
      HereditarilyLindelofSpace ℝ ∧ ¬ SecondCountableTopology ℝ := by
  letI := RightHalfOpenTopology
  refine ⟨example_5_3_1_a,fun S => ?_,problem_5_3_101,example_5_3_1_c⟩
  obtain ⟨D,small,meets⟩ := rightDenseSample S
  refine ⟨⟨D,small,fun x => ?_⟩⟩
  rw [closure_subtype]
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨b,greater,inside⟩ := (rightNeighborhood _ _).mp near
  obtain ⟨y,member,hit⟩ := meets x b greater
  exact ⟨y.val,inside hit,y,member,rfl⟩
abbrev LowerLimitHereditaryCountabilityWithoutCountableBasis := p377_l48

def countableSupport : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | {x | f x ≠ 0}.Countable}
  zero_mem' := by simp
  add_mem' := by
    intro f g smallF smallG
    change {x | f x ≠ 0}.Countable at smallF
    change {x | g x ≠ 0}.Countable at smallG
    apply (smallF.union smallG).mono
    intro x changed
    by_contra absent
    simp only [mem_union,mem_setOf_eq,not_or,not_not] at absent
    exact changed (by simp [absent.1,absent.2])
  smul_mem' := by
    intro scalar f small
    change {x | f x ≠ 0}.Countable at small
    apply small.mono
    intro x changed
    change f x ≠ 0
    intro vanish
    exact changed (by simp [vanish])

theorem p379_l81 : SeparableSpace (ℝ → ℝ) ∧ IsTopologicalAddGroup (ℝ → ℝ) ∧
    ¬ SeparableSpace countableSupport.toAddSubgroup := by
  classical
  refine ⟨problem_12_1_122.2.2.1,inferInstance,fun separable => ?_⟩
  obtain ⟨sample,few,dense⟩ := exists_countable_dense countableSupport.toAddSubgroup
  have small : (⋃ f ∈ sample, {x | f.val x ≠ 0}).Countable :=
    few.biUnion fun f _ => f.property
  obtain ⟨x,_,absent⟩ := not_subset.mp
    (show ¬ (univ : Set ℝ) ⊆ ⋃ f ∈ sample, {x | f.val x ≠ 0}
      from fun full => not_countable_univ (small.mono full))
  have test : Continuous (fun f : countableSupport.toAddSubgroup => f.val x) :=
    (continuous_apply _).comp continuous_subtype_val
  have zero : sample ⊆ {f : countableSupport.toAddSubgroup | f.val x = 0} :=
    fun f member => Classical.byContradiction fun nonzero =>
      absent (mem_iUnion₂.mpr ⟨f,member,nonzero⟩)
  let spike : countableSupport.toAddSubgroup :=
    ⟨fun y => if y = x then 1 else 0,
      (countable_singleton x).mono fun y hit => Classical.byContradiction fun different =>
        hit (if_neg different)⟩
  have vanishes : spike.val x = 0 :=
    closure_minimal zero (isClosed_eq test continuous_const) (dense spike)
  simp [spike] at vanishes
abbrev SeparableRealPowerHasNonseparableAdditiveSubgroup := p379_l81

end Wilansky.TopologyForAnalysis.Appendix
