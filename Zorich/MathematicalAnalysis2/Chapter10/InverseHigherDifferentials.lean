import Zorich.MathematicalAnalysis2.Chapter10.InversePermutedProducts
import Zorich.MathematicalAnalysis2.Chapter10.InverseDomainObstruction

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set DifferentialTarget Asymptotics

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {A : X →L[K] Y}

-- On any open part of the domain, (10.36) gives the coefficients
-- on repeated increments. Recover the mixed values by Problem 2(a).
theorem inverseDifferentialOnOpenSet {U : Set (X →L[K] Y)} (domain : IsOpen U)
    (subset : U ⊆ invertibleOperators K X Y) (point : A ∈ U)
    (n : ℕ) (h : Fin (n + 1) → X →L[K] Y) :
    (evaluateTuple K (Y →L[K] X) (n + 1) h).val
        ((definition_10_5_1 K U operatorInverse (n + 1)).representative A) =
      inversePermutedProducts (operatorInverse A) (n + 1) h := by
  let B := operatorInverse A
  have top := (inverseContinuousOrder domain subset (n + 1)).1 point
  let D := (multilinearDifferential n top).val
  have small : (fun v => operatorInverse (A + v) -
      coefficientPolynomial (inversePermutedProducts B) (n + 1) v) =o[𝓝 0]
        (fun v => ‖v‖ ^ (n + 1)) := by
    simp only [inversePolynomial]
    exact finiteInverseExpansion (interior_mono subset (domain.interior_eq.symm ▸ point)) (n + 1)
  have diagonal (v : X →L[K] Y) :
      (D - inversePermutedProducts B (n + 1)) (fun _ => v) = 0 := by
    have value := repeatedCoefficientsUnique n top (inversePermutedProducts B)
      small (n + 1) le_rfl v
    rw [TaylorShift.diagonal K U operatorInverse n top] at value
    exact sub_eq_zero.mpr value.symm
  have exchange (v : Fin (n + 1) → X →L[K] Y) (i j : Fin (n + 1)) :
      (D - inversePermutedProducts B (n + 1)) (v ∘ Equiv.swap i j) =
        (D - inversePermutedProducts B (n + 1)) v :=
    congrArg₂ (· - ·) (proposition_10_5_1 K n top v i j)
      (inverseProductsSymmetric B (n + 1) v i j)
  rw [← evaluateTupleValue]
  exact sub_eq_zero.mp (exercise_10_6_2_a _ exchange diagonal h)

-- PDF 112:20–28. In the setting of §10.3 Proposition 2, completeness
-- makes the full domain open. The inverse sends Y to X. Every order
-- of the increments appears once with the same sign.
theorem exercise_10_6_2_d_corrected (K : Type*) [RCLike K] (X Y : Type u)
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
    [CompleteSpace X] :
    (∀ n : ℕ, continuousOrder K (invertibleOperators K X Y) operatorInverse n) ∧
    ∀ A ∈ invertibleOperators K X Y, ∀ (n : ℕ) (h : Fin (n + 1) → X →L[K] Y),
      (evaluateTuple K (Y →L[K] X) (n + 1) h).val
          ((definition_10_5_1 K (invertibleOperators K X Y) operatorInverse (n + 1)).representative A) =
        ∑ σ : Equiv.Perm (Fin (n + 1)), (-1 : K) ^ (n + 1) •
          (List.ofFn fun i => (operatorInverse A).comp (h (σ i))).prod.comp (operatorInverse A) := by
  have domain : IsOpen (invertibleOperators K X Y) :=
    isOpen_iff_mem_nhds.mpr fun _ member =>
      mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators member)
  refine ⟨inverseContinuousOrder domain Subset.rfl, ?_⟩
  intro A member n h
  rw [inverseDifferentialOnOpenSet domain Subset.rfl member, inversePermutedProducts_apply]
  rfl

abbrev InverseDifferentialsSumOverPermutations := @exercise_10_6_2_d_corrected

-- Already at the identity on the real line, two identity
-- increments contribute two identical products at order two.
private theorem secondOrderIdentity :
    let I : ℝ →L[ℝ] ℝ := 1
    let U := invertibleOperators ℝ ℝ ℝ
    let F := definition_10_5_1 ℝ U operatorInverse 2
    let h := fun _ : Fin 2 => I
    I ∈ F.domain ∧
      ((evaluateTuple ℝ (ℝ →L[ℝ] ℝ) 2 h).val (F.representative I)) 1 = 2 ∧
      orderedInverseProduct (operatorInverse I) 2 h 1 = 1 := by
  let I : ℝ →L[ℝ] ℝ := 1
  let U := invertibleOperators ℝ ℝ ℝ
  have unit : I ∈ U := ⟨I, fun _ => rfl, fun _ => rfl⟩
  have fixed : operatorInverse I = I := operatorInverse_eq (fun _ => rfl) (fun _ => rfl)
  have domain : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ member =>
    mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators member)
  have product : orderedInverseProduct I 2 (fun _ => I) = I := by
    rw [orderedInverseProduct_apply]
    simp [I]
    rfl
  have term : inverseSeriesTerm I I 2 = I := by
    rw [inverseSeriesTerm_eq]
    simp [I]
    rfl
  refine ⟨((exercise_10_6_2_d_corrected ℝ ℝ ℝ).1 2).1 unit, ?_, ?_⟩
  · change (evaluateTuple ℝ (ℝ →L[ℝ] ℝ) (1 + 1) (fun _ => I)).val
      ((definition_10_5_1 ℝ U operatorInverse (1 + 1)).representative I) 1 = 2
    rw [inverseDifferentialOnOpenSet domain Subset.rfl unit, fixed,
      inverseProductsDiagonal, term]
    norm_num [Nat.factorial, I, two_smul]
  · rw [fixed, product]
    rfl

open Polynomial
attribute [local instance] polynomialNormedGroup polynomialNormedSpace

-- Both qualifications matter. A point of the inversion domain
-- need not be interior, and even on a Banach space one ordered
-- product misses the second copy at order two.
theorem exercise_10_6_2_d_obstruction :
    (let I : ℝ[X] →L[ℝ] ℝ[X] := 1
     let U := invertibleOperators ℝ ℝ[X] ℝ[X]
     I ∈ U ∧ I ∉ interior U) ∧
    (let I : ℝ →L[ℝ] ℝ := 1
     let U := invertibleOperators ℝ ℝ ℝ
     let F := definition_10_5_1 ℝ U operatorInverse 2
     let h := fun _ : Fin 2 => I
     I ∈ F.domain ∧
       ((evaluateTuple ℝ (ℝ →L[ℝ] ℝ) 2 h).val (F.representative I)) 1 = 2 ∧
       orderedInverseProduct (operatorInverse I) 2 h 1 = 1) :=
  ⟨polynomialIdentityNotInterior, secondOrderIdentity⟩

abbrev InverseDomainAndMultiplicityObstructions := exercise_10_6_2_d_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
