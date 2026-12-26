import Wilansky.TopologyForAnalysis.Chapter05.GeometricTests
import Wilansky.TopologyForAnalysis.Chapter12.OpenImages
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Instances.ZMod

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace

theorem problem_12_2_206_algebra : Nonempty (ℝ ≃+ ℝ × ℝ) := by
  have equal : Module.rank ℚ ℝ = Module.rank ℚ (ℝ × ℝ) := by
    rw [rank_prod', Real.rank_rat_real, Cardinal.continuum_add_self]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq equal
  exact ⟨e.toAddEquiv⟩
abbrev AdditiveLineAndPlaneAreIsomorphic := problem_12_2_206_algebra -- 281:37-38 Real.rank_rat_real

theorem problem_12_2_206_topology : ¬ Nonempty (ℝ ≃ₜ ℝ × ℝ) := by
  rintro ⟨change⟩
  let planeChart := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
  exact Chapter05.problem_5_2_8 ⟨change.trans planeChart.symm⟩
abbrev NoTopologicalIsomorphismBetweenLineAndPlane := problem_12_2_206_topology -- 281:37-38

private def residues : ℤ →+ (∀ n : ℕ, ZMod (n+1)) where
  toFun x n := (x : ZMod (n+1))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private def congruences : TopologicalSpace ℤ := induced residues inferInstance

private theorem closedIntegerSubgroups (S : AddSubgroup ℤ) :
    @IsClosed ℤ congruences (S : Set ℤ) := by
  letI := congruences
  have regular : Continuous residues := continuous_induced_dom
  have coordinate (n : ℕ) : Continuous (fun x : ℤ => (x : ZMod (n+1))) :=
    (continuous_apply n).comp regular
  by_cases trivial : S = ⊥
  · have identity : (S : Set ℤ) = ⋂ n : ℕ, {x : ℤ | (x : ZMod (n+1)) = 0} := by
      ext x
      simp only [trivial, SetLike.mem_coe, AddSubgroup.mem_bot, mem_iInter]
      refine ⟨by rintro rfl; simp, fun allZero => ?_⟩
      by_contra nonzero
      have divides := (CharP.intCast_eq_zero_iff (ZMod (x.natAbs+1)) (x.natAbs+1) x).mp
        (allZero x.natAbs)
      have bound := Int.natAbs_le_of_dvd_ne_zero divides nonzero
      rw [Int.natAbs_natCast] at bound
      exact (Nat.not_succ_le_self _) bound
    rw [identity]
    exact isClosed_iInter fun n => isClosed_eq (coordinate n) continuous_const
  obtain ⟨a, member, nonzero⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr trivial)
  have positive : 0 < a.natAbs := Int.natAbs_pos.mpr (by simpa using nonzero)
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  let reduce : ℤ → ZMod (n+1) := fun x => x
  have saturated : (S : Set ℤ) = reduce ⁻¹' (reduce '' (S : Set ℤ)) := by
    refine Subset.antisymm (subset_preimage_image _ _) ?_
    rintro x ⟨y, belongs, same⟩
    have divides : ((n+1 : ℕ) : ℤ) ∣ x-y := by
      apply (CharP.intCast_eq_zero_iff (ZMod (n+1)) (n+1) (x-y)).mp
      rw [Int.cast_sub, sub_eq_zero]
      exact same.symm
    have multiple : x-y ∈ AddSubgroup.zmultiples a := by
      rw [← Int.zmultiples_natAbs, size, Int.mem_zmultiples_iff]
      exact divides
    have difference := AddSubgroup.zmultiples_le.mpr member multiple
    simpa using S.add_mem difference belongs
  rw [saturated]
  exact (isClosed_discrete _).preimage (coordinate n)

theorem problem_12_2_207_b :
    ∃ s t : TopologicalSpace (Multiplicative ℤ), s ≠ t ∧
      @IsTopologicalGroup (Multiplicative ℤ) s _ ∧ @IsTopologicalGroup (Multiplicative ℤ) t _ ∧
      ∀ A : Set (Multiplicative ℤ),
        @FundamentalSubset (Multiplicative ℤ) _ s A ↔ @FundamentalSubset (Multiplicative ℤ) _ t A := by
  have groupLaw : @IsTopologicalGroup (Multiplicative ℤ) congruences _ :=
    topologicalGroup_induced residues.toMultiplicative
  have distinct : congruences ≠ ⊥ := by
    letI := congruences
    let terms (k : ℕ) : ℤ := k.factorial
    have limit : Tendsto terms atTop (𝓝 0) := by
      change Tendsto terms atTop (@nhds ℤ (induced residues inferInstance) 0)
      rw [nhds_induced, tendsto_comap_iff]
      apply tendsto_pi_nhds.mpr
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (n+1)] with k large
      change ((0 : ℤ) : ZMod (n+1)) = ((k.factorial : ℤ) : ZMod (n+1))
      rw [Int.cast_zero, Int.cast_natCast]
      exact ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (Nat.succ_pos n) large)).symm
    intro discrete
    haveI : DiscreteTopology ℤ := ⟨discrete⟩
    obtain ⟨k, zero⟩ := (limit.eventually (show ∀ᶠ x : ℤ in 𝓝 0, x = 0 from
      (isOpen_discrete ({0} : Set ℤ)).mem_nhds rfl)).exists
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℤ) ≠ 0) zero
  letI : TopologicalSpace (Multiplicative ℤ) := ⊥
  haveI : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  refine ⟨congruences, ⊥, distinct, groupLaw, inferInstance, fun A => ?_⟩
  exact ⟨fun fundamental K _ contains => fundamental K (closedIntegerSubgroups K.toAddSubgroup)
    contains, fun fundamental K _ contains => fundamental K (isClosed_discrete _) contains⟩
abbrev FundamentalSetsDoNotDetermineGroupTopology := problem_12_2_207_b -- 281:44-46

end Wilansky.TopologyForAnalysis.Chapter12
