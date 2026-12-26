import Wilansky.TopologyForAnalysis.Chapter11.Chains
import Wilansky.TopologyForAnalysis.Chapter12.VectorConstructions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology Chapter11
open scoped Pointwise Uniformity SetRel
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {S : Set E}

theorem problem_12_4_202_forward (bounded : VectorBounded S) :
    @ChainBounded E (LeftStructure (Multiplicative E)) S := by
  intro U near
  obtain ⟨V,around,inside⟩ :=
    (theorem_12_1_1 (G := Multiplicative E)).1.mem_iff.mp near
  obtain ⟨W,⟨valid,balanced⟩,small⟩ := (nhds_basis_balanced ℝ E).mem_iff.mp
    (show (V : Set E) ∈ 𝓝 (0 : E) from around)
  obtain ⟨a,covered⟩ := bounded W valid
  obtain ⟨n,large⟩ := exists_nat_gt ‖a‖
  have scale : ‖a‖ ≤ ‖(n : ℝ)+1‖ := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
    exact large.le.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨{0},finite_singleton _,n,?_⟩
  intro x member
  obtain ⟨y,short,rfl⟩ := balanced.smul_mono scale (covered member)
  have path (k : ℕ) : (k : ℝ) • y ∈ (Expansion U)^[k] {0} := by
    induction k with
    | zero => simp
    | succ k previous =>
      rw [Function.iterate_succ_apply']
      apply expanded.mpr
      refine ⟨_,previous,inside ?_⟩
      change -((k : ℝ) • y) + (k.succ : ℝ) • y ∈ (V : Set E)
      rw [Nat.cast_succ,add_smul,one_smul,neg_add_cancel_left]
      exact small short
  simpa only [Nat.cast_add,Nat.cast_one] using path (n+1)
abbrev VectorBoundedSubsetsAdmitUniformFiniteChains := @problem_12_4_202_forward -- 297:15-17

theorem problem_12_4_202_reverse [LocallyConvexSpace ℝ E]
    (chains : @ChainBounded E (LeftStructure (Multiplicative E)) S) : VectorBounded S := by
  intro U near
  obtain ⟨V,⟨around,convex⟩,inside⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp near
  let relation : SetRel E E := {p | -p.1 + p.2 ∈ V}
  have small : relation ∈ 𝓤[LeftStructure (Multiplicative E)] :=
    (theorem_12_1_1 (G := Multiplicative E)).1.mem_of_mem (i := V) around
  obtain ⟨centers,finite,n,cover⟩ := chains relation small
  obtain ⟨bound,absorbs⟩ := absorbs_iff_norm.mp
    ((show Bornology.IsVonNBounded ℝ centers from finite.isVonNBounded) around)
  let start := |bound|+1
  have positive : 0 < start := by unfold start; positivity
  have first : centers ⊆ start • V := absorbs start (by
    rw [Real.norm_eq_abs,abs_of_pos positive]
    unfold start
    linarith [le_abs_self bound])
  have radii (k : ℕ) : (Expansion relation)^[k] centers ⊆ (start+(k : ℝ)) • V := by
    induction k with
    | zero => simpa using first
    | succ k previous =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,← add_assoc,
        convex.add_smul (by positivity) zero_le_one,one_smul]
      intro x reached
      obtain ⟨y,access,step⟩ := expanded.mp reached
      exact ⟨y,previous access,-y+x,step,add_neg_cancel_left y x⟩
  exact ⟨_,cover.trans ((radii (n+1)).trans (Set.smul_set_mono inside))⟩
abbrev LocallyConvexChainBoundedSetsAreVectorBounded := @problem_12_4_202_reverse -- 297:15-17 Convex.add_smul

end Wilansky.TopologyForAnalysis.Chapter12
