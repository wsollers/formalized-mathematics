import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Perfect
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_3
open Set Metric TopologicalSpace

theorem cantorSetProperties : IsClosed cantorSet ∧ cantorSet ⊆ Icc (0 : ℝ) 1 ∧
    Cardinal.mk cantorSet = Cardinal.continuum ∧
    IsNowhereDense {x : Icc (0 : ℝ) 1 | (x : ℝ) ∈ cantorSet} := by
  refine ⟨isClosed_cantorSet,cantorSet_subset_unitInterval,?_,?_⟩
  · rw [Cardinal.mk_congr cantorSetEquivNatToBool, Cardinal.mk_arrow,
      Cardinal.mk_bool, Cardinal.mk_nat]
    simp only [Cardinal.lift_id, Cardinal.two_power_aleph0]
  · let S : Set (Icc (0 : ℝ) 1) := {x | (x : ℝ) ∈ cantorSet}
    have hc : IsClosed S := isClosed_cantorSet.preimage continuous_subtype_val
    rw [hc.isNowhereDense_iff]
    by_contra hn
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hey : ∃ y ∈ ball x r, y ≠ x := by
      by_contra h
      have he : ball x r = {x} := by
        apply subset_antisymm
        · intro y hy
          exact mem_singleton_iff.mpr (by
            by_contra hne
            exact h ⟨y,hy,hne⟩)
        · exact singleton_subset_iff.mpr (mem_ball_self hr)
      exact not_isOpen_singleton x (he ▸ isOpen_ball)
    obtain ⟨y,hy,hne⟩ := hey
    have hsub : uIcc (x : ℝ) (y : ℝ) ⊆ ball (x : ℝ) r ∩ Icc (0 : ℝ) 1 := by
      apply ((convex_ball (x : ℝ) r).inter (convex_Icc (0 : ℝ) 1)).ordConnected.uIcc_subset
      · exact ⟨mem_ball_self hr,x.property⟩
      · exact ⟨hy,y.property⟩
    letI : PreconnectedSpace (uIcc (x : ℝ) (y : ℝ)) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let g : uIcc (x : ℝ) (y : ℝ) → cantorSet := fun z =>
      ⟨z.val, by
        have hm : (⟨z.val,(hsub z.property).2⟩ : Icc (0 : ℝ) 1) ∈ S :=
          interior_subset (hball (show (⟨z.val,(hsub z.property).2⟩ : Icc (0 : ℝ) 1) ∈ ball x r
            from (hsub z.property).1))
        exact hm⟩
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    have he := TotallyDisconnectedSpace.eq_of_continuous
      (fun z => cantorSetHomeomorphNatToBool (g z))
      (cantorSetHomeomorphNatToBool.continuous.comp hg)
      ⟨x.val,left_mem_uIcc⟩ ⟨y.val,right_mem_uIcc⟩
    have hxy : x = y := Subtype.ext (congrArg (fun z : cantorSet => (z : ℝ)) (cantorSetHomeomorphNatToBool.injective he))
    exact hne hxy.symm
abbrev CantorSetProperties := cantorSetProperties
end Kaplansky.SetTheoryAndMetricSpaces.Section6_3
