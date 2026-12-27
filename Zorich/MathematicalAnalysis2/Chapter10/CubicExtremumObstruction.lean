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

-- PDF 105:45–52. A translation changes the point of evaluation
-- but leaves the increment unchanged in every tangent expansion.
private theorem translatedCube (j : ℕ) (order : j ≤ 3) :
    let F := definition_10_5_1 ℝ univ (fun t : ℝ => (t - 2) ^ 3) j
    let G := definition_10_5_1 ℝ univ (fun t : ℝ => t ^ 3) j
    F.domain = univ ∧ F.representative = fun t => G.representative (t - 2) := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j previous =>
    let F := definition_10_5_1 ℝ univ (fun t : ℝ => (t - 2) ^ 3) j
    let G := definition_10_5_1 ℝ univ (fun t : ℝ => t ^ 3) (j + 1)
    obtain ⟨whole, identity⟩ := previous (by omega)
    have tangent (z : ℝ) :
        definition_10_3_2 F.domain F.representative z (G.representative (z - 2)) := by
      have member : z - 2 ∈ G.domain := by
        dsimp only [G]
        rw [cubeDomain _ order]
        exact mem_univ _
      have original := (formula_10_60 ℝ univ (fun t : ℝ => t ^ 3) j member).1
      rw [cubeDomain j (by omega)] at original
      obtain ⟨_, α, equation, small⟩ := original
      dsimp only [F]
      rw [whole, identity]
      refine ⟨by simp, α, ?_, small⟩
      intro h _
      dsimp only
      rw [show z + h - 2 = z - 2 + h by ring]
      exact equation h (mem_univ _)
    have defined (z : ℝ) :
        z ∈ (definition_10_5_1 ℝ univ (fun t : ℝ => (t - 2) ^ 3) (j + 1)).domain :=
      ⟨(tangent z).1, _, (tangent z).2⟩
    refine ⟨Set.eq_univ_of_forall defined, funext fun z => ?_⟩
    exact ((formula_10_60 ℝ univ (fun t : ℝ => (t - 2) ^ 3) j
      (defined z)).2 _ (tangent z)).symm

private theorem translatedCritical :
    InteriorCriticalPoint univ (fun t : ℝ => (t - 2) ^ 3) 2 2 := by
  refine ⟨isOpen_univ, mem_univ _, by decide, ⟨univ, univ_mem, isOpen_univ, Subset.rfl, ?_⟩,
    ?_, ?_, ?_⟩
  · intro j order
    let F := definition_10_5_1 ℝ univ (fun t : ℝ => (t - 2) ^ 3) j
    refine ⟨by rw [(translatedCube j (by omega)).1], fun x _ => ?_⟩
    have d : x ∈ (definition_10_5_1 ℝ univ (fun t : ℝ => (t - 2) ^ 3) (j + 1)).domain := by
      rw [(translatedCube _ (by omega)).1]
      exact mem_univ _
    exact (p079_l24 (K := ℝ) (E := F.domain) (f := F.representative) d).continuousWithinAt
  · rw [(translatedCube 3 le_rfl).1]
    exact mem_univ _
  · intro j positive order
    simp only [(translatedCube j (by omega)).2, sub_self]
    exact cubeCritical.lower j positive order
  simp only [(translatedCube 3 le_rfl).2, sub_self]
  exact cubeCritical.nonzero

-- At center 2 the actual points of S(2,1) are 1 and 3.
-- Substituting them directly gives positive values at both,
-- yet the translated cubic has no extremum at the center.
theorem remark_10_6_1_obstruction :
    ∃ point : InteriorCriticalPoint univ (fun t : ℝ => (t - 2) ^ 3) 2 2,
      (∀ z ∈ Metric.sphere (2 : ℝ) 1, 0 < point.form z) ∧
      ¬IsLocalExtr (fun t : ℝ => (t - 2) ^ 3) 2 := by
  refine ⟨translatedCritical, ?_, ?_⟩
  · intro z member
    have distance := Metric.mem_sphere.mp member
    rw [Real.dist_eq] at distance
    have positive : 0 < z := by linarith [neg_le_abs (z - 2)]
    change 0 < formula_10_68 2 translatedCritical.top z
    unfold formula_10_68 multilinearDifferential
    simp only [(translatedCube 3 le_rfl).2, sub_self]
    change 0 < formula_10_68 2 cubeTop z
    rw [cubeForm]
    positivity
  intro extremum
  have even := ((theorem_10_6_2_corrected translatedCritical).1 extremum).1
  exact (by decide : ¬Even (2 + 1 : ℕ)) even

abbrev SpherePointCounterexample := remark_10_6_1_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
