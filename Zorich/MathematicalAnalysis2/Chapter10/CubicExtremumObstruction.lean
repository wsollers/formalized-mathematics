import Zorich.MathematicalAnalysis2.Chapter10.InteriorExtrema
import Zorich.MathematicalAnalysis2.Chapter10.SymmetricPowerDerivatives

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget ArgumentSplit Filter Topology Set

-- PDF 104:48–51. Test the unsigned reading on the two-point
-- unit sphere of the real line. Use Exercise 4 to verify each
-- hypothesis and compute the third differential of t ↦ t³.
private def tripleProduct : p074_l22 ℝ (fun _ : Fin 3 => ℝ) ℝ :=
  ⟨MultilinearMap.mkPiAlgebra ℝ (Fin 3) ℝ,
    show Continuous (fun v : Fin 3 → ℝ => ∏ i, v i) from
      continuous_finsetProd _ fun i _ => continuous_apply i⟩

private theorem cubeDerivatives (k r : ℕ) (count : r + k = 3) :
    let F := definition_10_5_1 ℝ univ (fun x : ℝ => x ^ 3) k
    F.domain = univ ∧ ∀ x h, (evaluateTuple ℝ ℝ k h).val (F.representative x) =
        (3 : ℕ).descFactorial k • ∏ i, powerInputs count (fun _ => x) h i := by
  have symmetric (v : Fin 3 → ℝ) (i j : Fin 3) :
      tripleProduct.val (v ∘ Equiv.swap i j) = tripleProduct.val v :=
    Equiv.prod_comp (Equiv.swap i j) v
  have cube : (fun x : ℝ => x ^ 3) = diagonalPower tripleProduct := by
    funext x
    simp [diagonalPower, tripleProduct]
  rw [cube]
  exact (exercise_10_5_4 tripleProduct symmetric).1 k r count

private theorem cubeDomain (j : ℕ) (order : j ≤ 3) :
    (definition_10_5_1 ℝ univ (fun x : ℝ => x ^ 3) j).domain = univ :=
  (cubeDerivatives j (3 - j) (by omega)).1

private theorem cubeTop : (0 : ℝ) ∈ (definition_10_5_1 ℝ univ (fun x : ℝ => x ^ 3) 3).domain := by
  rw [cubeDomain 3 le_rfl]
  exact mem_univ _

private theorem cubeForm (h : ℝ) : formula_10_68 2 cubeTop h = 6 * h ^ 3 := by
  rw [← TaylorShift.diagonal ℝ univ (fun x : ℝ => x ^ 3) 2 cubeTop]
  unfold TaylorShift.power
  rw [(cubeDerivatives 3 0 rfl).2]
  simp [powerInputs]

private theorem cubeCritical :
    InteriorCriticalPoint univ (fun x : ℝ => x ^ 3) 0 2 := by
  refine ⟨isOpen_univ, mem_univ _, by decide, ⟨univ, univ_mem, isOpen_univ, Subset.rfl, ?_⟩,
    cubeTop, ?_, ?_⟩
  · intro j order
    refine ⟨by rw [cubeDomain j (by omega)], fun x _ => ?_⟩
    have d : x ∈ (definition_10_5_1 ℝ univ (fun t : ℝ => t ^ 3) (j + 1)).domain := by
      rw [cubeDomain _ (by omega)]
      exact mem_univ _
    exact (p079_l24 (K := ℝ) (E := (definition_10_5_1 ℝ univ (fun t : ℝ => t ^ 3) j).domain)
      (f := (definition_10_5_1 ℝ univ (fun t : ℝ => t ^ 3) j).representative) d).continuousWithinAt
  · rintro (_ | j) positive order
    · omega
    apply (differentialArguments ℝ ℝ ℝ j).injective
    rw [map_zero]
    apply Subtype.ext
    apply MultilinearMap.ext
    intro v
    rw [evaluateTupleValue, (cubeDerivatives (j + 1) (2 - j) (by omega)).2]
    have first : powerInputs (r := 2 - j) (n := 3) (by omega) (fun _ => 0) v 0 = 0 := by
      rw [powerInputs, dif_pos (show (0 : Fin 3).val < 2 - j by simp; omega)]
    rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) first, smul_zero]
    rfl
  intro zero
  have value := cubeForm 1
  rw [← TaylorShift.diagonal ℝ univ (fun x : ℝ => x ^ 3) 2 cubeTop] at value
  unfold TaylorShift.power at value
  rw [zero, map_zero] at value
  norm_num at value

theorem theorem_10_6_2_obstruction :
    ∃ point : InteriorCriticalPoint univ (fun t : ℝ => t ^ 3) 0 2,
      (∀ h, ‖h‖ = 1 → |point.form h| = 6) ∧
      ¬IsLocalExtr (fun t : ℝ => t ^ 3) 0 := by
  refine ⟨cubeCritical, ?_, ?_⟩
  · intro h unit
    change |formula_10_68 2 cubeTop h| = 6
    rw [Real.norm_eq_abs] at unit
    rw [cubeForm, abs_mul, abs_pow, unit]
    norm_num
  intro extremum
  have even := ((theorem_10_6_2_corrected cubeCritical).1 extremum).1
  exact (by decide : ¬Even (2 + 1 : ℕ)) even

abbrev UnsignedSphereBoundCounterexample := theorem_10_6_2_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
