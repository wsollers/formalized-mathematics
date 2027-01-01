import Wilansky.TopologyForAnalysis.Chapter12.Category
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Order.Lattice.Nat

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace

theorem problem_12_3_102 :
    ∃ S : AddSubgroup ℝ, S ≠ ⊤ ∧ ¬ IsMeagre (S : Set ℝ) := by
  obtain ⟨f,_,unit⟩ := (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℚ).exists_extend_of_notMem
    (v := (1 : ℝ)) (by simp) 1
  let S := f.ker.toAddSubgroup
  have value (q : ℚ) : f (q : ℝ) = q := by
    simpa [unit] using map_smul f q (1 : ℝ)
  refine ⟨S,fun full => one_ne_zero (unit.symm.trans (show (1 : ℝ) ∈ S by rw [full]; trivial)),?_⟩
  intro small
  let coset (q : ℚ) := Homeomorph.addLeft (q : ℝ) '' (S : Set ℝ)
  have tiny (q : ℚ) : IsMeagre (coset q) :=
    (Homeomorph.addLeft (q : ℝ)).isInducing.isMeagre_image small
  apply not_isMeagre_of_isOpen isOpen_univ (univ_nonempty (α := ℝ))
  apply (isMeagre_iUnion tiny).mono
  intro x _
  exact mem_iUnion.mpr ⟨f x,x - (f x : ℝ),show f (x - (f x : ℝ)) = 0 by
    rw [map_sub,value,sub_self],add_sub_cancel _ _⟩
abbrev NonmeagreProperAdditiveSubgroup := problem_12_3_102 -- 286:12-17

theorem problem_12_3_103_baire (S : AddSubgroup ℝ) (large : ¬ IsMeagre (S : Set ℝ)) :
    BaireSpace S := by
  apply problem_12_1_115 (G := Multiplicative S) |>.mpr
  intro small
  apply large
  simpa using IsInducing.subtypeVal.isMeagre_image (show IsMeagre (univ : Set S) from small)
abbrev NonmeagreSubgroupHasBaireTopology := problem_12_3_103_baire -- 286:18-19

theorem problem_12_3_103_incomplete (S : AddSubgroup ℝ) (proper : S ≠ ⊤)
    (large : ¬ IsMeagre (S : Set ℝ)) : ¬ Chapter09.TopologicallyComplete S := by
  intro complete
  have delta : IsGδ (S : Set ℝ) := by
    simpa using Chapter09.problem_9_1_206 (IsEmbedding.subtypeVal (p := fun x => x ∈ S))
  have closed : IsClosed (S : Set ℝ) :=
    problem_12_1_117 (G := Multiplicative ℝ) S.toSubgroup delta
  have inside : (interior (S : Set ℝ)).Nonempty := by
    by_contra empty
    apply large
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense,closed.closure_eq,not_nonempty_iff_eq_empty.mp empty]
  have clopen : IsClopen (S : Set ℝ) :=
    problem_12_1_113 (G := Multiplicative ℝ) S.toSubgroup inside
  have whole := clopen.eq_univ ⟨0,S.zero_mem⟩
  exact proper (top_unique fun x _ => show x ∈ (S : Set ℝ) by rw [whole]; trivial)
abbrev NonmeagreProperSubgroupNotCompletelyMetrizable := problem_12_3_103_incomplete -- 286:18-21

abbrev problem_12_3_108_def {G : Type*} [Group G] (x : G) : ℕ∞ :=
  if orderOf x = 0 then ⊤ else ↑(orderOf x)
abbrev ExtendedElementOrder := @problem_12_3_108_def -- 286:44-45

theorem problem_12_3_108_counterexample :
    letI : TopologicalSpace (AddCircle (1 : ℚ)) := ⊤
    IsTopologicalAddGroup (AddCircle (1 : ℚ)) ∧ CompactSpace (AddCircle (1 : ℚ)) ∧
    (∀ x : AddCircle (1 : ℚ), IsOfFinAddOrder x) ∧
    ∀ x : AddCircle (1 : ℚ), ∃ y : AddCircle (1 : ℚ), addOrderOf x < addOrderOf y := by
  letI : TopologicalSpace (AddCircle (1 : ℚ)) := ⊤
  letI : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  refine ⟨inferInstance,inferInstance,?_,fun x => ?_⟩
  · intro x
    obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨q,by simp⟩
  let n := addOrderOf x + 1
  refine ⟨((1 / n : ℚ) : AddCircle (1 : ℚ)),?_⟩
  rw [AddCircle.addOrderOf_period_div (show 0 < n from Nat.succ_pos _)]
  exact Nat.lt_succ_self _
abbrev IndiscreteRationalCircleHasUnboundedTorsion := problem_12_3_108_counterexample -- 286:45-51 AddCircle.addOrderOf_period_div

-- `[T2Space G]` added because of Errata Wilansky-076.
theorem problem_12_3_108_corrected {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (torsion : ∀ x : G, IsOfFinOrder x) :
    ∃ x : G, ∀ y : G, orderOf y ≤ orderOf x := by
  classical
  let roots (n : ℕ) := {x : G | x ^ (n+1) = 1}
  have closed (n : ℕ) : IsClosed (roots n) :=
    isClosed_eq (continuous_id.pow _) continuous_const
  have cover : ⋃ n, roots n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,positive,root⟩ := (torsion x).exists_pow_eq_one
    exact mem_iUnion.mpr ⟨n-1,by simpa [roots,Nat.sub_add_cancel positive] using root⟩
  obtain ⟨n,y,inside⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  let patch (a : G) := (fun z => a⁻¹*z) ⁻¹' interior (roots n)
  have opened (a : G) : IsOpen (patch a) :=
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have covers : (univ : Set G) ⊆ ⋃ a, patch a := by
    intro z _
    exact mem_iUnion.mpr ⟨z*y⁻¹,by simpa [patch,mul_assoc] using inside⟩
  obtain ⟨centers,finiteCover⟩ := isCompact_univ.elim_finite_subcover patch opened covers
  let bound (a : G) := orderOf a * (n+1)
  have bounded : BddAbove (range (orderOf : G → ℕ)) := by
    refine ⟨centers.sup bound,?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨a,chosen,hit⟩ := mem_iUnion₂.mp (finiteCover (mem_univ z))
    have short : a⁻¹*z ∈ roots n := interior_subset (show a⁻¹*z ∈ interior (roots n) from hit)
    change (a⁻¹*z)^(n+1) = 1 at short
    have power : z^(n+1) = a^(n+1) := by
      rw [mul_pow,inv_pow,inv_mul_eq_one] at short
      exact short.symm
    apply le_trans _ (Finset.le_sup (f := bound) chosen)
    apply orderOf_le_of_pow_eq_one (Nat.mul_pos (torsion a).orderOf_pos (Nat.succ_pos _))
    rw [Nat.mul_comm,pow_mul,power,← pow_mul,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  obtain ⟨x,maximal⟩ := Nat.sSup_mem (range_nonempty (orderOf : G → ℕ)) bounded
  exact ⟨x,fun y => maximal.symm ▸ le_csSup bounded (mem_range_self y)⟩
abbrev CompactHausdorffCommutativeTorsionHasMaximumOrder := @problem_12_3_108_corrected -- 286:45-51

end Wilansky.TopologyForAnalysis.Chapter12
