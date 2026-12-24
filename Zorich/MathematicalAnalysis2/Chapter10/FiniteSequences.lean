import Zorich.MathematicalAnalysis2.Chapter10.SequenceComparison

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

variable {K : Type} [RCLike K] {p : ℝ}

-- PDF 65:20–21. The eventually zero sequences of Example 2 form a
-- subspace of each ℓᵖ with the restriction of its norm.
theorem finiteSubspace (K : Type) [RCLike K] (hp : 1 ≤ p) :
    p058_l26 K ≤ powerSequences K hp := by
  intro x member
  obtain ⟨n,tail⟩ := (p058_l27 K x).mp member
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [tail i (not_lt.mp hi), Real.zero_rpow (zero_lt_one.trans_le hp).ne']

theorem finiteSequenceNorm (K : Type) [RCLike K] (hp : 1 ≤ p) :
    definition_10_1_1 K (fun x : p058_l26 K => formula_10_10 p x.val) := by
  have laws := example_10_1_7 K hp
  let includeSeq := Submodule.inclusion (finiteSubspace K hp)
  have inject : Function.Injective includeSeq := Submodule.inclusion_injective _
  exact ⟨fun x => (laws.zero (includeSeq x)).trans (map_eq_zero_iff _ inject),
    fun c x => laws.homogeneous c (includeSeq x), fun x y => laws.triangle (includeSeq x) (includeSeq y)⟩

-- Truncate the geometric sequence 1, 1/2, 1/4, ... after n terms.
-- Its ℓ¹ error is precisely the tail of the geometric series.
private def geometric (K : Type) [RCLike K] (i : ℕ) := (((1/2 : ℝ)^i : ℝ) : K)

private def truncate (K : Type) [RCLike K] (n : ℕ) : p058_l26 K :=
  ⟨fun i => if i < n then geometric K i else 0,
    (p058_l27 _ _).mpr ⟨n,fun _ late => if_neg (not_lt.mpr late)⟩⟩

private theorem geometricMember (K : Type) [RCLike K] : p061_l15 1 (geometric K) := by
  have pos (i : ℕ) : 0 ≤ (1/2 : ℝ)^i := by positivity
  simpa only [p061_l15,geometric,RCLike.norm_ofReal,abs_of_nonneg (pos _),Real.rpow_one]
    using (show Summable (fun i => (1/2 : ℝ)^i) from summable_geometric_two)

private theorem tailLimit (K : Type) [RCLike K] :
    Tendsto (fun n => formula_10_10 1 (geometric K - (truncate K n).val)) atTop (𝓝 0) := by
  apply (tendsto_sum_nat_add (fun i => ‖geometric K i‖^(1:ℝ))).congr'
  refine Eventually.of_forall fun n => ?_
  have finite : p061_l15 1 (geometric K - (truncate K n).val) :=
    (powerSequences K le_rfl).sub_mem (geometricMember K)
      (finiteSubspace K le_rfl (truncate K n).property)
  unfold p061_l15 at finite
  unfold formula_10_10
  dsimp only
  rw [div_one, Real.rpow_one (∑' i, ‖(geometric K - (truncate K n).val) i‖^(1:ℝ)),
    ← finite.sum_add_tsum_nat_add n,
    Finset.sum_eq_zero (fun i hi => by simp [truncate,Finset.mem_range.mp hi]), zero_add]
  apply tsum_congr
  intro i
  simp [truncate]

theorem exercise_10_1_3_b (K : Type) [RCLike K] (hp : 1 ≤ p) :
    ¬ definition_10_1_4 (finiteSequenceNorm K hp) := by
  intro complete
  let all := powerSequences K hp
  let u := fun n => (⟨(truncate K n).val,finiteSubspace K hp (truncate K n).property⟩ : all)
  let g : all := ⟨geometric K,((p061_l30 le_rfl (geometricMember K)).2.2 p hp).1⟩
  let N := fun x : all => formula_10_10 p x.val
  have laws : definition_10_1_1 K N := example_10_1_7 K hp
  have limit : Tendsto (fun n => N (g - u n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sequenceNormNonnegative _ _) (fun n => ?_) (tailLimit K)
    apply (p061_l30 hp (g - u n).property).2.1
    exact (powerSequences K le_rfl).sub_mem (geometricMember K)
      (finiteSubspace K le_rfl (truncate K n).property)
  -- The same distances make the truncations Cauchy in the subspace.
  have cauchy : ∀ ε > 0, ∃ k, ∀ m > k, ∀ n > k, N (u m - u n) < ε := by
    intro ε pos
    obtain ⟨k,small⟩ := eventually_atTop.mp (limit.eventually (gt_mem_nhds (half_pos pos)))
    refine ⟨k,fun m hm n hn => ?_⟩
    have triangle := (p060_l12 laws).triangle (u m) g (u n)
    rw [(p060_l12 laws).symmetry (u m) g] at triangle
    unfold formula_10_3 at triangle
    exact triangle.trans_lt (by linarith [small m hm.le, small n hn.le])
  obtain ⟨x,finiteLimit⟩ := (banachCriterion _).mp complete (truncate K) cauchy
  let y := (⟨x.val,finiteSubspace K hp x.property⟩ : all)
  have zero : N (g-y) ≤ 0 := by
    have sum := limit.add (show Tendsto (fun n => N (y - u n)) atTop (𝓝 0) from finiteLimit)
    rw [zero_add] at sum
    apply ge_of_tendsto' sum
    intro n
    have triangle := (p060_l12 laws).triangle g (u n) y
    rw [(p060_l12 laws).symmetry (u n) y] at triangle
    exact triangle
  have same := sub_eq_zero.mp ((laws.zero (g-y)).mp
    (le_antisymm zero (sequenceNormNonnegative _ _)))
  obtain ⟨n,tail⟩ := (p058_l27 K x.val).mp x.property
  have impossible : geometric K n = 0 := (congrFun (congrArg Subtype.val same) n).trans
    (tail n le_rfl)
  rw [geometric, RCLike.ofReal_eq_zero] at impossible
  exact (by positivity : (0:ℝ) < (1/2 : ℝ)^n).ne' impossible

abbrev IncompleteFiniteSequences := @exercise_10_1_3_b

end
end Zorich.MathematicalAnalysis2.Chapter10
