import Wilansky.TopologyForAnalysis.Chapter11.Gauges

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel NNReal
variable {X : Type*}

-- Index the positive levels by their predecessors; level zero is unrestricted.
theorem p248_l41 [UniformSpace X] [IsCountablyGenerated (𝓤 X)] :
    ∃ levels : ℕ → SetRel X X, (𝓤 X).HasAntitoneBasis levels ∧
      (∀ n, (levels n).IsSymm) ∧
      ∀ n, levels (n+1) ○ (levels (n+1) ○ levels (n+1)) ⊆ levels n := by
  obtain ⟨sets,basis,symmetric⟩ := UniformSpace.has_seq_basis X
  obtain ⟨index,_,shrink,selected⟩ := basis.subbasis_with_rel fun n =>
    basis.tendsto_smallSets.eventually (eventually_uniformity_iterate_comp_subset (basis.mem n) 2)
  exact ⟨sets ∘ index,selected,fun n => symmetric _,fun n => shrink (Nat.lt_succ_self n)⟩
abbrev SymmetricTripleRefinementSequence := @p248_l41 -- 248:40-52 UniformSpace.has_seq_basis

variable (levels : ℕ → SetRel X X)

open Classical in
def p248_l53 (x y : X) : ℝ≥0 :=
  if apart : ∃ n, (x,y) ∉ levels n then (1/2) ^ Nat.find apart else 0
abbrev DyadicCost := @p248_l53 -- 248:53-57

theorem p248_l58 [UniformSpace X] (basis : (𝓤 X).HasAntitoneBasis levels)
    (symmetric : ∀ n, (levels n).IsSymm) (x y : X) :
    DyadicCost levels x x = 0 ∧ DyadicCost levels x y = DyadicCost levels y x := by
  classical
  have centered : ¬ ∃ n, (x,x) ∉ levels n :=
    fun ⟨n,miss⟩ => miss (refl_mem_uniformity (basis.mem n))
  refine ⟨dif_neg centered,?_⟩
  haveI : ∀ n, (levels n).IsSymm := symmetric
  simp only [DyadicCost,p248_l53,(levels _).comm]
abbrev DyadicCostSymmetryAndDiagonal := @p248_l58 -- 248:58-61

theorem equation_11_5_2 (nested : Antitone levels) (x y : X) (n : ℕ) :
    DyadicCost levels x y ≤ (1/2)^n ↔ (x,y) ∈ (if n = 0 then univ else levels (n-1)) := by
  classical
  unfold DyadicCost p248_l53
  by_cases apart : ∃ m, (x,y) ∉ levels m
  · rw [dif_pos apart]
    by_cases boundary : n = 0
    · subst n
      rw [if_pos rfl,pow_zero]
      exact iff_of_true (pow_le_one₀ (by positivity) (by norm_num)) (mem_univ _)
    rw [if_neg boundary,(pow_right_strictAnti₀ (by norm_num : (0:ℝ≥0) < 1/2) (by norm_num)).le_iff_ge]
    constructor
    · intro before
      exact of_not_not (Nat.find_min apart (show n-1 < Nat.find apart by omega))
    · intro hit
      by_contra! early
      exact Nat.find_spec apart (nested (show Nat.find apart ≤ n-1 by omega) hit)
  · rw [dif_neg apart]
    split_ifs
    · exact iff_of_true zero_le (mem_univ _)
    · exact iff_of_true zero_le (Classical.byContradiction fun miss => apart ⟨n-1,miss⟩)
abbrev DyadicCostSublevel := @equation_11_5_2 -- 248:61-65

theorem equation_11_5_3 (nested : Antitone levels)
    (refines : ∀ n, levels (n+1) ○ (levels (n+1) ○ levels (n+1)) ⊆ levels n)
    (a b c d : X) : DyadicCost levels a d ≤
      2 * max (DyadicCost levels a b) (max (DyadicCost levels b c) (DyadicCost levels c d)) := by
  classical
  by_cases apart : ∃ n, (a,d) ∉ levels n
  · let index := Nat.find apart
    have hit {x y : X} (short : DyadicCost levels x y < (1/2)^(index+1)) :
        (x,y) ∈ levels (index+1) := by
      by_contra miss
      have witness : ∃ n, (x,y) ∉ levels n := ⟨index+1,miss⟩
      unfold DyadicCost p248_l53 at short
      rw [dif_pos witness] at short
      exact (not_lt_of_ge (Nat.find_min' witness miss))
        ((pow_right_strictAnti₀ (by norm_num : (0:ℝ≥0) < 1/2) (by norm_num)).lt_iff_gt.mp short)
    change (if h : ∃ n, (a,d) ∉ levels n then (1/2 : ℝ≥0)^Nat.find h else 0) ≤ _
    rw [dif_pos apart,← div_le_iff₀' zero_lt_two,← mul_one_div (_ ^ _),← pow_succ]
    by_contra! short
    obtain ⟨first,rest⟩ := max_lt_iff.mp short
    obtain ⟨middle,last⟩ := max_lt_iff.mp rest
    exact Nat.find_spec apart (refines index ⟨b,hit first,c,hit middle,hit last⟩)
  · unfold DyadicCost p248_l53
    rw [dif_neg apart]
    exact zero_le
abbrev ThreeStepDyadicEstimate := @equation_11_5_3 -- 249:6-14

theorem equation_11_5_5 (costs : List ℝ) (positive : 0 < costs.sum) :
    ∃ m < costs.length, IsGreatest {k | (costs.take k).sum ≤ costs.sum / 2} m := by
  let before := {k | (costs.take k).sum ≤ costs.sum / 2}
  have initial : 0 ∈ before := by simpa [before] using (half_pos positive).le
  have bounded : ∀ k ∈ before, k < costs.length := by
    intro k small
    by_contra! past
    change (costs.take k).sum ≤ costs.sum / 2 at small
    rw [List.take_of_length_le past] at small
    linarith
  have upper : BddAbove before := ⟨costs.length,fun k hit => (bounded k hit).le⟩
  have last := Nat.sSup_mem (show before.Nonempty from ⟨0,initial⟩) upper
  exact ⟨sSup before,bounded _ last,last,fun _ hit => le_csSup upper hit⟩
abbrev LastPrefixBelowHalf := equation_11_5_5 -- 249:24-32

theorem equation_11_5_6 (costs : List ℝ) {m : ℕ}
    (last : IsGreatest {k | (costs.take k).sum ≤ costs.sum / 2} m) :
    (costs.drop (m+1)).sum < costs.sum / 2 := by
  have past : costs.sum / 2 < (costs.take (m+1)).sum :=
    lt_of_not_ge fun small => (Nat.not_succ_le_self m) (last.2 small)
  linarith [List.sum_take_add_sum_drop costs (m+1)]
abbrev SuffixAfterMedianEdge := equation_11_5_6 -- 249:32-42

theorem p250_l09 [u : UniformSpace X] (basis : (𝓤 X).HasAntitoneBasis levels)
    (symmetric : ∀ n, (levels n).IsSymm)
    (refines : ∀ n, levels (n+1) ○ (levels (n+1) ○ levels (n+1)) ⊆ levels n) :
    ∃ d : PseudoMetricSpace X, d.toUniformSpace = u ∧
      ∀ x y, @dist X d.toDist x y = ChainDistance (DyadicCost levels) x y := by
  have zero := fun x => (p248_l58 levels basis symmetric x x).1
  have reverse := fun x y => (p248_l58 levels basis symmetric x y).2
  have compare := equation_11_5_7 _ zero reverse
    (equation_11_5_3 levels basis.antitone refines)
  have cut (x y : X) (n : ℕ) :
      (DyadicCost levels x y : ℝ) ≤ (1/2 : ℝ)^(n+1) ↔ (x,y) ∈ levels n := by
    simpa using (show ((DyadicCost levels x y : ℝ) ≤ ↑((1/2 : ℝ≥0)^(n+1))) ↔
      (x,y) ∈ (if n+1 = 0 then univ else levels (n+1-1)) from
        NNReal.coe_le_coe.trans (equation_11_5_2 levels basis.antitone x y (n+1)))
  obtain ⟨d,distance⟩ := p249_l52 _ zero reverse
  refine ⟨d,UniformSpace.ext ?_,distance⟩
  apply (@Metric.uniformity_basis_dist_pow X d (1/2) (by norm_num) (by norm_num)).ext
    basis.toHasBasis
  · intro n _
    refine ⟨n,trivial,?_⟩
    rintro ⟨x,y⟩ near
    change @dist X d.toDist x y < _
    rw [distance]
    exact ((compare x y).1.trans ((cut x y n).mpr near)).trans_lt
      (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) (Nat.lt_succ_self n))
  · intro n _
    refine ⟨n+2,trivial,?_⟩
    rintro ⟨x,y⟩ close
    change @dist X d.toDist x y < (1/2 : ℝ)^(n+2) at close
    rw [distance,pow_succ] at close
    apply (cut x y n).mp
    linarith [(compare x y).2]
abbrev DyadicChainInducesOriginalUniformity := @p250_l09 -- 250:9-16 Metric.uniformity_basis_dist_pow

end Wilansky.TopologyForAnalysis.Chapter11
