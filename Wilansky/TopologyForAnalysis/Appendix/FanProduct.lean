import Wilansky.TopologyForAnalysis.Chapter03.Fan
import Wilansky.TopologyForAnalysis.Chapter06.Products
import Wilansky.TopologyForAnalysis.Chapter08.CompactTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter03 Chapter06

def RowFan := Option (ℕ × ℕ)
private def apex : RowFan := none
private def leaf (n m : ℕ) : RowFan := some (n,m)
private def row (n : ℕ) := range (leaf n)

instance rowFanTopology : TopologicalSpace RowFan := BlockFan apex row

private theorem isolatedLeaf {p : RowFan} (ordinary : p ≠ apex) : IsOpen ({p} : Set RowFan) :=
  fun hit => (ordinary (Eq.symm hit)).elim

private theorem separatedFan : T2Space RowFan := by
  have closed (x : RowFan) : IsOpen ({x}ᶜ : Set RowFan) := by
    intro _ n
    exact (finite_singleton x).subset fun _ hit => not_not.mp hit.2
  constructor
  intro x y different
  by_cases special : x = apex
  · exact ⟨{y}ᶜ,{y},closed _,isolatedLeaf (fun eq => different (special.trans eq.symm)),different,rfl,
      disjoint_compl_left⟩
  exact ⟨{x},{x}ᶜ,isolatedLeaf special,closed _,rfl,different.symm,disjoint_compl_right⟩

-- The section at f omits just one point of each row. On a compact
-- family of functions we can omit all their choices simultaneously.
private def avoidsChoices : Set ((ℕ → ℕ) × RowFan) :=
  {p | ∀ n, p.2 ≠ leaf n (p.1 n)}

private theorem openOnCompact (K : Set ((ℕ → ℕ) × RowFan)) (compact : IsCompact K) :
    IsOpen ((Subtype.val : K → _) ⁻¹' avoidsChoices) := by
  let values (n : ℕ) := (fun p : (ℕ → ℕ) × RowFan => p.1 n) '' K
  have few (n : ℕ) : (values n).Finite :=
    (compact.image ((continuous_apply n).comp continuous_fst)).finite_of_discrete
  let V := (⋃ n, leaf n '' values n)ᶜ
  have opened : IsOpen V := by
    intro _ n
    apply ((few n).image (leaf n)).subset
    rintro _ ⟨⟨m,rfl⟩,missing⟩
    obtain ⟨k,a,member,same⟩ := mem_iUnion.mp (not_not.mp missing)
    have eq : (k,a) = (n,m) := Option.some.inj same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact mem_image_of_mem _ member
  have second : Continuous (fun p : K => p.val.2) := continuous_snd.comp continuous_subtype_val
  apply isOpen_iff_mem_nhds.mpr
  intro p good
  by_cases special : p.val.2 = apex
  · have hit : p.val.2 ∈ V := by
      rw [special]
      intro member
      obtain ⟨n,m,_,impossible⟩ := mem_iUnion.mp member
      cases impossible
    refine Filter.mem_of_superset ((opened.preimage second).mem_nhds (x := p) hit) ?_
    intro q inside n same
    exact inside (mem_iUnion.mpr ⟨n,q.val.1 n,mem_image_of_mem _ q.property,same.symm⟩)
  obtain ⟨i,m,equal⟩ : ∃ i m, p.val.2 = leaf i m := by
    generalize p.val.2 = z at special ⊢
    change Option (ℕ × ℕ) at z
    rcases z with _ | ⟨i,m⟩
    · exact (special rfl).elim
    exact ⟨i,m,rfl⟩
  have coord : Continuous (fun q : K => q.val.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
  have around := ((isolatedLeaf special).preimage second).mem_nhds (x := p) rfl
  have fixed := ((isOpen_discrete {p.val.1 i}).preimage coord).mem_nhds (x := p) rfl
  refine Filter.mem_of_superset (Filter.inter_mem around fixed) ?_
  intro q both n same
  have leafEq : leaf i m = leaf n (q.val.1 n) :=
    equal.symm.trans ((show q.val.2 = p.val.2 from both.1).symm.trans same)
  have rowEq : i = n := congrArg Prod.fst (show (i,m) = (n,q.val.1 n) from Option.some.inj leafEq)
  subst n
  apply good i
  rw [← show q.val.1 i = p.val.1 i from both.2]
  exact equal.trans leafEq

theorem p365_l44 : MetrizableSpace (ℕ → ℕ) ∧ CompactlyCoherentSpace (ℕ → ℕ) ∧
    T2Space RowFan ∧ CompactlyCoherentSpace RowFan ∧
    ¬ CompactlyCoherentSpace ((ℕ → ℕ) × RowFan) := by
  haveI := separatedFan
  haveI : FrechetUrysohnSpace RowFan := problem_3_1_203_a apex row
  refine ⟨inferInstance,inferInstance,separatedFan,inferInstance,fun coherent => ?_⟩
  have opened : IsOpen avoidsChoices := CompactlyCoherentSpace.isOpen_iff.mpr openOnCompact
  have hit : ((0 : ℕ → ℕ),apex) ∈ avoidsChoices := by intro n eq; cases eq
  obtain ⟨U,left,V,right,inside⟩ := mem_nhds_prod_iff.mp (opened.mem_nhds hit)
  obtain ⟨S,few,controls⟩ := p119_l36 left
  obtain ⟨n,fresh⟩ := few.exists_notMem
  have finite := ((p051_l05 apex row V).mp right).2 n
  have many : (row n).Infinite :=
    infinite_range_of_injective (f := leaf n)
      (fun i j eq => congrArg Prod.snd (show (n,i) = (n,j) from Option.some.inj eq))
  apply many
  apply finite.subset
  rintro _ ⟨m,rfl⟩
  refine ⟨mem_range_self m,fun member => ?_⟩
  let f := fun k : ℕ => if k = n then m else 0
  have inU : f ∈ U := by
    apply controls
    intro k used
    have other : k ≠ n := fun eq => fresh (eq ▸ used)
    exact if_neg other
  have avoids : (f,leaf n m) ∈ avoidsChoices := inside ⟨inU,member⟩
  exact avoids n (by simp [f])
abbrev MetrizableTimesHausdorffKSpaceCanFailCompactTests := p365_l44

end Wilansky.TopologyForAnalysis.Appendix
