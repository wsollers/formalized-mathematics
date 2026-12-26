import Zorich.MathematicalAnalysis2.Chapter10.DifferentialInBasis
import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential
import Mathlib.LinearAlgebra.StdBasis

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X} {k : ℕ}

-- PDF 101:25–32. The tuple of indices chooses the direction in
-- each slot, allowing repetitions and any order of differentiation.
def indexedPartial (U : Set X) (f : X → Y) (basis : Module.Basis (Fin k) ℝ X)
    {n : ℕ} (indices : Fin n → Fin k) (x : X) : Y :=
  successiveDirections U f n (fun j => basis (indices j)) x

-- Substitute (10.67) for the value on each basis tuple.
theorem p101_l25_corrected (basis : Module.Basis (Fin k) ℝ X) (n : ℕ)
    (member : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain) (h : Fin (n + 1) → X) :
    (multilinearDifferential n member).val h =
      ∑ indices : Fin (n + 1) → Fin k,
        (∏ j, basis.equivFun (h j) (indices j)) • indexedPartial U f basis indices x := by
  apply (p101_l18 basis n member h).2.trans
  refine Finset.sum_congr rfl ?_
  intro indices _
  have values := formula_10_67 n (fun j => basis (indices j)) member
  exact congrArg (fun v => (∏ j, basis.equivFun (h j) (indices j)) • v)
    (values.1.trans values.2)

-- The line introducing the notation prints the fixed directions
-- e₁,...,eₙ. Already at order one this would use e₁ for every
-- coefficient. Project the real plane onto the second coordinate.
theorem p101_l25_obstruction :
    let basis := Pi.basisFun ℝ (Fin 2)
    let project := fun z : Fin 2 → ℝ => z 1
    ∃ d : (0 : Fin 2 → ℝ) ∈ (definition_10_5_1 ℝ Set.univ project 1).domain,
      (multilinearDifferential (n := 0) (K := ℝ) (U := Set.univ) (x := 0) (f := project) d).val
        (fun _ => basis 1) = 1 ∧
      (∑ i, basis.equivFun (basis 1) i •
        successiveDirections Set.univ project 1 (fun _ => basis 0) 0) = 0 := by
  let basis := Pi.basisFun ℝ (Fin 2)
  let projection : continuousLinearSubspace ℝ (Fin 2 → ℝ) ℝ :=
    ⟨LinearMap.proj (1 : Fin 2), continuous_apply 1⟩
  obtain ⟨d, derivative⟩ := example_10_3_2 projection 0
  have values (i : Fin 2) :
      (multilinearDifferential 0 (K := ℝ) (U := Set.univ) (f := projection.val) (x := 0) d).val
        (fun _ => basis i) = basis i 1 := by
    rw [(p098_l55 isOpen_univ d (basis i)).1, derivative]
    rfl
  have first : successiveDirections Set.univ projection.val 1 (fun _ => basis 0) 0 = 0 := by
    have identity := formula_10_67 (U := Set.univ) (f := projection.val) (x := 0) 0
      (fun _ => basis 0) d
    rw [← identity.2, ← identity.1, values]
    simp [basis, Pi.basisFun_apply]
  refine ⟨d, ?_, ?_⟩
  · exact (values 1).trans (by simp [basis, Pi.basisFun_apply])
  apply Finset.sum_eq_zero
  intro i _
  exact (congrArg (fun v : ℝ => basis.equivFun (basis 1) i • v) first).trans (smul_zero _)

abbrev IndexedPartialExpansion := @p101_l25_corrected
abbrev FixedDirectionObstruction := p101_l25_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
