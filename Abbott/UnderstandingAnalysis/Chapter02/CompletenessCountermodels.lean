import Abbott.UnderstandingAnalysis.Chapter02.HyperrealSaturation
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology
noncomputable section

@[reducible] def HyperrealOrderUniformity : UniformSpace Hyperreal := by
  letI : TopologicalSpace Hyperreal := Preorder.topology Hyperreal
  letI : OrderTopology Hyperreal := ⟨rfl⟩
  exact IsTopologicalAddGroup.rightUniformSpace Hyperreal

local instance : UniformSpace Hyperreal := HyperrealOrderUniformity
local instance : OrderTopology Hyperreal := ⟨rfl⟩
local instance : IsUniformAddGroup Hyperreal := isUniformAddGroup_of_addCommGroup

theorem HyperrealCauchyEpsilon (a : ℕ → Hyperreal) (h : CauchySeq a) :
    ∀ ε : Hyperreal,0<ε→∃ N : ℕ,∀ m≥N,∀ n≥N,|a m-a n|<ε := by
  intro ε hε
  have ht := (IsUniformAddGroup.cauchy_map_iff_tendsto atTop a).1 h
  have he := ht.2.eventually (Ioo_mem_nhds (show -ε< (0:Hyperreal) by linarith) hε)
  rw [prod_atTop_atTop_eq] at he
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.1 he
  exact ⟨N,fun m hm n hn => abs_lt.mpr (hN m n hm hn)⟩

theorem HyperrealCauchyEventuallyConstant (a : ℕ → Hyperreal) (h : CauchySeq a) :
    ∃ L,∀ᶠ n in atTop,a n=L := by
  classical
  by_contra hbad
  have hpairs (N : ℕ) : ∃ m≥N,∃ n≥N,a m≠a n := by
    by_contra hp
    push Not at hp
    apply hbad
    exact ⟨a N,eventually_atTop.2 ⟨N,fun n hn => hp n hn N le_rfl⟩⟩
  choose m hm n hn hne using hpairs
  obtain ⟨ε,hε,hbound⟩ := HyperrealCountablePositiveLowerBound (fun N => |a (m N)-a (n N)|)
    (fun N => abs_pos.mpr (sub_ne_zero.mpr (hne N)))
  obtain ⟨N,hN⟩ := HyperrealCauchyEpsilon a h ε hε
  exact (lt_asymm (hN (m N) (hm N) (n N) (hn N)) (hbound N))

theorem theorem_P081L030 : (¬ Archimedean Hyperreal) ∧
    ∀ a b : ℕ → Hyperreal,Monotone a→Antitone b→(∀ n,a n≤b n)→
      (⋂ n,Set.Icc (a n) (b n)).Nonempty := by
  refine ⟨HyperrealNotArchimedean,fun a b ha hb hab => ?_⟩
  obtain ⟨x,hx⟩ := HyperrealNestedIntervals a b ha hb hab
  exact ⟨x,Set.mem_iInter.mpr hx⟩
abbrev NestedIntervalsDoNotForceAnArchimedeanField := theorem_P081L030

theorem theorem_P081L050 : (¬ Archimedean Hyperreal) ∧
    ∀ a : ℕ → Hyperreal,CauchySeq a→∃ L,Tendsto a atTop (𝓝 L) := by
  refine ⟨HyperrealNotArchimedean,fun a ha => ?_⟩
  obtain ⟨L,hL⟩ := HyperrealCauchyEventuallyConstant a ha
  exact ⟨L,tendsto_const_nhds.congr' (hL.mono fun _ hn => hn.symm)⟩
abbrev CauchyCompletenessDoesNotForceAnArchimedeanField := theorem_P081L050

end
end Abbott.UnderstandingAnalysis.Chapter02
