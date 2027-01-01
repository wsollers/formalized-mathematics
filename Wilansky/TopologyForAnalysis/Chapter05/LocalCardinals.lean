import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology Filter Cardinal Chapter02
open scoped Cardinal
universe u
variable {X : Type u} [TopologicalSpace X]

def p108_l34 (x : X) : Cardinal.{u} :=
  sInf {size | ∃ B : Set (Set X), LocalBase x B ∧ #B = size}
abbrev PointCharacter := @p108_l34
def p108_l35 (x : X) : Cardinal.{u} :=
  sInf {size | ∃ U : Set (Set X), (∀ V ∈ U, IsOpen V) ∧ ⋂₀ U = {x} ∧ #U = size}
abbrev PointWeight := @p108_l35

private theorem characterLower {x : X} {size : Cardinal.{u}}
    (bound : ∀ B : Set (Set X), LocalBase x B → size ≤ #B) : size ≤ PointCharacter x := by
  apply le_csInf
  · exact ⟨_,(𝓝 x).sets,⟨fun _ member => member,fun U near => ⟨U,near,Subset.rfl⟩⟩,rfl⟩
  · rintro _ ⟨B,basis,rfl⟩; exact bound B basis

private theorem weightWitness [T1Space X] {x : X} {B : Set (Set X)} (basis : LocalBase x B) :
    ∃ U : Set (Set X), (∀ V ∈ U, IsOpen V) ∧ ⋂₀ U = {x} ∧ #U ≤ #B := by
  let shrink (V : B) := interior V.val
  refine ⟨range shrink,?_,?_,mk_range_le⟩
  · rintro _ ⟨V,rfl⟩; exact isOpen_interior
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_sInter.mpr ?_))
    · intro y inside
      by_contra distinct
      obtain ⟨V,member,small⟩ := basis.2 _ (isOpen_compl_singleton.mem_nhds
        (show x ∈ ({y}ᶜ : Set X) from Ne.symm distinct))
      exact small (interior_subset (mem_sInter.mp inside _ (mem_range_self (f := shrink) ⟨V,member⟩))) rfl
    · rintro _ ⟨V,rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (basis.1 V.val V.property)

theorem problem_5_4_208_a [T1Space X] (x : X) : PointWeight x ≤ PointCharacter x := by
  apply characterLower
  intro B basis
  obtain ⟨U,opened,pin,small⟩ := weightWitness basis
  have weightBound : PointWeight x ≤ #U :=
    csInf_le (OrderBot.bddBelow _) ⟨U,opened,pin,rfl⟩
  exact weightBound.trans small
abbrev PointWeightAtMostCharacter := @problem_5_4_208_a

-- `[Nontrivial X]` added because of Errata Wilansky-026.
theorem problem_5_4_208_b_corrected [T1Space X] [RegularSpace X] [Nontrivial X] (x : X)
    {K : Set X} (near : K ∈ 𝓝 x) (compact : IsCompact K) : PointCharacter x = PointWeight x := by
  refine le_antisymm ?_ (problem_5_4_208_a x)
  apply le_csInf
  · obtain ⟨U,opened,pin,_⟩ := weightWitness (x := x) (B := (𝓝 x).sets)
      ⟨fun _ hit => hit,fun V hit => ⟨V,hit,Subset.rfl⟩⟩
    exact ⟨_,U,opened,pin,rfl⟩
  rintro _ ⟨U,opened,pin,rfl⟩
  have contains : x ∈ ⋂₀ U := by rw [pin]; exact rfl
  rcases U.finite_or_infinite with finite | infinite
  · have isolated : IsOpen ({x} : Set X) := pin ▸ finite.isOpen_sInter opened
    obtain ⟨y,different⟩ := exists_ne x
    have many : U.Nonempty := by
      by_contra! empty
      exact different (show y ∈ ({x} : Set X) by rw [← pin,empty]; simp)
    have base : LocalBase x {{x}} := by
      refine ⟨?_,fun _ around => ⟨_,rfl,singleton_subset_iff.mpr (mem_of_mem_nhds around)⟩⟩
      rintro _ rfl; exact isolated.mem_nhds rfl
    have bound : PointCharacter x ≤ #({{x}} : Set (Set X)) :=
      csInf_le (OrderBot.bddBelow _) ⟨_,base,rfl⟩
    haveI := many.to_subtype
    exact bound.trans (by rw [mk_singleton]; exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero U))
  · letI := infinite.to_subtype
    choose F around closed inside using fun V : U => exists_mem_nhds_isClosed_subset
      ((opened _ V.property).mem_nhds (mem_sInter.mp contains _ V.property))
    have fixed : (⋂ V, F V) ⊆ {x} := by
      intro y member
      rw [← pin]
      exact mem_sInter.mpr fun V basic => inside ⟨V,basic⟩ (mem_iInter.mp member _)
    let base (J : Finset U) := K ∩ ⋂ V ∈ J, F V
    have basis : LocalBase x (range base) := by
      constructor
      · rintro _ ⟨J,rfl⟩
        exact inter_mem near ((biInter_finset_mem J).mpr fun V _ => around V)
      · intro N neighborhood
        obtain ⟨J,small⟩ := closedFamilyRefines compact closed fixed neighborhood
        exact ⟨_,mem_range_self J,small⟩
    have bound : PointCharacter x ≤ #(range base) := csInf_le (OrderBot.bddBelow _) ⟨_,basis,rfl⟩
    exact bound.trans (mk_range_le.trans_eq (mk_finset_of_infinite U))
abbrev CompactNeighborhoodPointWeightEqualsCharacter := @problem_5_4_208_b_corrected

theorem problem_5_4_208_b_counterexample :
    PointWeight () = 0 ∧ 0 < PointCharacter () := by
  constructor
  · apply le_antisymm _ bot_le
    apply csInf_le (OrderBot.bddBelow _)
    exact ⟨∅,by simp,by ext; simp,by simp⟩
  · apply zero_lt_one.trans_le
    apply characterLower
    intro B basis
    obtain ⟨U,member,_⟩ := basis.2 univ univ_mem
    haveI : Nonempty B := ⟨⟨U,member⟩⟩
    exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero B)
abbrev EmptyPinFamilyOnSingleton := problem_5_4_208_b_counterexample

end Wilansky.TopologyForAnalysis.Chapter05
