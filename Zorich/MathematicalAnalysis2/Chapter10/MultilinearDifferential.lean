import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation
import Mathlib.Analysis.Normed.Lp.PiLp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology Finset
open scoped ENNReal

variable {K : Type*} [RCLike K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (A : p074_l22 K X Y) (x : PiLp p X)

-- The terms containing precisely one increment. Each term is linear
-- in that coordinate and continuous by substitution into A.
def singleIncrementSum : continuousLinearSubspace K (PiLp p X) Y := by
  let L : PiLp p X →ₗ[K] Y :=
    { toFun := fun h => ∑ i, A.val (Function.update x.ofLp i (h i))
      map_add' := by
        intro h k
        simp only [PiLp.add_apply, A.val.map_update_add, sum_add_distrib]
      map_smul' := by
        intro c h
        simp only [PiLp.smul_apply, A.val.map_update_smul, RingHom.id_apply, smul_sum] }
  refine ⟨L, ?_⟩
  change Continuous (fun h : PiLp p X => ∑ i, A.val (Function.update x.ofLp i (h i)))
  apply continuous_finsetSum _ (fun i _ => ?_)
  exact (show Continuous A.val from A.property).comp
    (continuous_const.update i (PiLp.continuous_apply p X i))

-- In every remaining product take one increment out of (10.27).
-- A second one remains, so the coefficient of ‖h‖ tends to zero.
private theorem mixedTermSmall (s : Finset (Fin n)) (mixed : 1 < s.card) :
    (fun h : PiLp p X => A.val (s.piecewise h.ofLp x.ofLp)) =o[𝓝 0] (fun h => h) := by
  obtain ⟨i, j, hi, hj, different⟩ := one_lt_card_iff.mp mixed
  let coefficient := fun h : PiLp p X => continuousTransformationNorm A *
    ∏ k ∈ univ.erase i, ‖s.piecewise h.ofLp x.ofLp k‖
  have continuous : Continuous coefficient := by
    apply continuous_const.mul
    apply continuous_finsetProd _ (fun k _ => ?_)
    by_cases member : k ∈ s
    · simp only [piecewise, if_pos member]
      exact (PiLp.continuous_apply p X k).norm
    simp only [piecewise, if_neg member]
    exact continuous_const
  have zero : coefficient 0 = 0 := by
    have remains : j ∈ univ.erase i := mem_erase.mpr ⟨different.symm, mem_univ _⟩
    unfold coefficient
    rw [prod_eq_zero remains (by simp [piecewise, hj]), mul_zero]
  apply IsLittleO.of_bound
  intro ε pos
  have small : ∀ᶠ h in 𝓝 0, coefficient h < ε :=
    continuous.continuousAt.eventually (gt_mem_nhds (zero.trans_lt pos))
  filter_upwards [small] with h bound
  apply (formula_10_27 A.val (continuousNormFinite A) (s.piecewise h.ofLp x.ofLp)).trans
  rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc]
  apply mul_le_mul bound.le _ (norm_nonneg _) pos.le
  simp only [piecewise, if_pos hi]
  exact PiLp.norm_apply_le h i

-- PDF 82:19–83:27. The set of changed coordinates indexes the terms
-- of the multilinear expansion. The empty set contributes A(x).
theorem example_10_3_5 :
    ∃ d : definition_10_3_1 Set.univ (fun u : PiLp p X => A.val u.ofLp) x K,
      ∀ h : PiLp p X, (differentialAt d).val h =
        ∑ i, A.val (Function.update x.ofLp i (h i)) := by
  let singles : Finset (Finset (Fin n)) := univ.image fun i => {i}
  let mixed := (univ.erase ∅) \ singles
  let term := fun (s : Finset (Fin n)) (h : PiLp p X) => A.val (s.piecewise h.ofLp x.ofLp)
  have small : (fun h => ∑ s ∈ mixed, term s h) =o[𝓝 0] (fun h => h) := by
    apply IsLittleO.sum
    intro s member
    obtain ⟨nonempty, many⟩ := mem_sdiff.mp member
    apply mixedTermSmall
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp nonempty).1)
    by_contra! smallCard
    obtain ⟨i, rfl⟩ := card_eq_one.mp (le_antisymm smallCard pos)
    exact many (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have expansion : formula_10_31 Set.univ (fun u : PiLp p X => A.val u.ofLp) x
      (singleIncrementSum A x) (fun h => ∑ s ∈ mixed, term s h) := by
    refine ⟨?_, small.mono nhdsWithin_le_nhds⟩
    intro h _
    have subset : singles ⊆ univ.erase ∅ := by
      intro s member
      obtain ⟨i, _, rfl⟩ := mem_image.mp member
      simp
    have split : A.val (x + h).ofLp =
        (∑ s ∈ mixed, term s h) + (∑ s ∈ singles, term s h) + A.val x.ofLp := by
      change A.val (x.ofLp + h.ofLp) = _
      rw [add_comm, A.val.map_add_univ]
      unfold mixed
      rw [sum_sdiff subset]
      have total := sum_erase_add univ (fun s => term s h) (mem_univ ∅)
      simpa only [term, piecewise_empty] using total.symm
    dsimp only
    rw [split, add_sub_cancel_right, add_comm]
    unfold singles
    rw [sum_image (by intro i _ j _ same; exact singleton_injective same)]
    simp only [term, piecewise_singleton]
    rfl
  obtain ⟨d, formula⟩ := differentialOfExpansion (by simp) expansion
  refine ⟨d, fun h => ?_⟩
  rw [formula]
  rfl

abbrev DifferentialOfMultilinearTransformation := @example_10_3_5

end
end Zorich.MathematicalAnalysis2.Chapter10
