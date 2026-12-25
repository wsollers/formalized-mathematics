import Zorich.MathematicalAnalysis2.Chapter10.OperatorExponential
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open Module Module.End

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [CompleteSpace X]

-- Work modulo the preceding member E of the chain of generalized
-- eigenspaces. If Ax = μx modulo E, then Aⁿx = μⁿx modulo E.
private theorem exponentialModulo (A : X →L[ℂ] X) (μ : ℂ) (k : ℕ) {x : X}
    (step : A x - μ • x ∈ genEigenspace A.toLinearMap μ k) :
    formula_10_37 A x - Complex.exp μ • x ∈ genEigenspace A.toLinearMap μ k := by
  let E := genEigenspace A.toLinearMap μ k
  have powers (n : ℕ) : (A ^ n) x - μ ^ n • x ∈ E := by
    induction n with
    | zero => simp
    | succ n ih =>
      have invariant : A ((A ^ n) x - μ ^ n • x) ∈ E :=
        mapsTo_genEigenspace_of_comm (Commute.refl (A.toLinearMap : End ℂ X)) μ k ih
      rw [map_sub, map_smul] at invariant
      have correction : μ ^ n • A x - μ ^ n • μ • x ∈ E := by
        rw [← smul_sub]
        exact E.smul_mem _ step
      rw [pow_succ' A, pow_succ μ, mul_smul]
      have combined := E.add_mem invariant correction
      rw [sub_add_sub_cancel] at combined
      exact combined
  -- Subtract the two series term by term and use closedness of E.
  have operators := (ContinuousLinearMap.apply ℂ X x).hasSum (example_10_3_7 A).2
  have scalars := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const x
  rw [Complex.exp_eq_exp_ℂ]
  apply E.closed_of_finiteDimensional.mem_of_tendsto (operators.sub scalars)
  refine Filter.Eventually.of_forall fun s => E.sum_mem fun n _ => ?_
  change (n.factorial : ℂ)⁻¹ • (A ^ n) x - ((n.factorial : ℂ)⁻¹ • μ ^ n) • x ∈ E
  rw [smul_eq_mul, mul_smul, ← smul_sub]
  exact E.smul_mem _ (powers n)

-- Applying exp A − exp μ lowers the same chain by one step.
theorem generalizedEigenvectorsOfExponential (A : X →L[ℂ] X) (μ : ℂ) :
    maxGenEigenspace A.toLinearMap μ ≤
      maxGenEigenspace (formula_10_37 A).toLinearMap (Complex.exp μ) := by
  intro x member
  rw [mem_maxGenEigenspace] at member ⊢
  obtain ⟨k, killed⟩ := member
  use k
  induction k generalizing x with
  | zero => simpa using killed
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at killed ⊢
    apply ih
    rw [← LinearMap.mem_ker, ← mem_genEigenspace_nat]
    exact exponentialModulo A μ k (mem_genEigenspace_nat.mpr killed)

-- Generalized eigenspaces for distinct eigenvalues are independent.
-- Count all the roots over one value of the scalar exponential.
omit [CompleteSpace X] in
private theorem dimensionOfRootSpaces (T : End ℂ X) (s : Finset ℂ) :
    finrank ℂ ↥(⨆ μ ∈ s, T.maxGenEigenspace μ) =
      ∑ μ ∈ s, T.charpoly.roots.count μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert μ s fresh ih =>
    have disjoint : Disjoint (T.maxGenEigenspace μ) (⨆ ν ∈ s, T.maxGenEigenspace ν) :=
      T.independent_maxGenEigenspace.disjoint_biSup (y := (s : Set ℂ)) fresh
    have dimensions := Submodule.finrank_sup_add_finrank_inf_eq
      (T.maxGenEigenspace μ) (⨆ ν ∈ s, T.maxGenEigenspace ν)
    rw [disjoint.eq_bot, finrank_bot, add_zero, ih, LinearMap.finrank_maxGenEigenspace_eq]
      at dimensions
    rw [Finset.iSup_insert, Finset.sum_insert fresh, Polynomial.count_roots]
    exact dimensions

-- PDF 89:3–5. Use multisets so eigenvalues are counted with their
-- algebraic multiplicities, even when several have the same exponential.
theorem exercise_10_3_4_a (A : X →L[ℂ] X) :
    (formula_10_37 A).toLinearMap.charpoly.roots =
      A.toLinearMap.charpoly.roots.map Complex.exp := by
  classical
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro z
    rw [Multiset.count_map, Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
    let fiber := A.toLinearMap.charpoly.roots.filter (fun μ => z = Complex.exp μ)
    have subset : (⨆ μ ∈ fiber.toFinset, maxGenEigenspace A.toLinearMap μ) ≤
        maxGenEigenspace (formula_10_37 A).toLinearMap z := by
      refine iSup₂_le fun μ member => ?_
      rw [(Multiset.mem_filter.mp (Multiset.mem_toFinset.mp member)).2]
      exact generalizedEigenvectorsOfExponential A μ
    change fiber.card ≤ _
    rw [← fiber.toFinset_sum_count_eq]
    refine le_trans ?_ (Submodule.finrank_mono subset)
    rw [dimensionOfRootSpaces]
    apply le_of_eq
    refine Finset.sum_congr rfl fun μ member => ?_
    exact Multiset.count_filter_of_pos (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp member)).2
  · rw [Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      LinearMap.charpoly_natDegree]

abbrev EigenvaluesOfOperatorExponential := @exercise_10_3_4_a

end
end Zorich.MathematicalAnalysis2.Chapter10
