import Zorich.MathematicalAnalysis2.Chapter10.BilinearAndTrilinear

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [Field K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [AddCommGroup Y] [Module K Y]

-- PDF 66:29–32. As in the decomposition (10.20) cited by the author,
-- a linear map on the product is determined by its values on the axes.
-- On each axis a different coordinate vanishes, so a multilinear map
-- vanishes there as soon as there are at least two coordinates.
theorem zeroIfBothLinear (atLeastTwo : 2 ≤ n) {A : (∀ i, X i) → Y}
    (joint : definition_10_2_1 K A) (separate : definition_10_2_2 K A)
    (x : ∀ i, X i) : A x = 0 := by
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, by omega⟩
  have different : first ≠ second := by
    intro same
    have := congrArg Fin.val same
    simp [first, second] at this
  change joint.toLinearMap x = 0
  rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,other⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases same : first = i
    · exact ⟨second, same ▸ different.symm⟩
    exact ⟨first, same⟩
  exact separate.toMultilinearMap.map_coord_zero j (Pi.single_eq_of_ne other _)

-- Multiplication is linear in each argument, whereas projection
-- onto the first factor is linear on the whole product.
theorem p066_l29 (K : Type*) [Field K] :
    (∃ A : (Fin 2 → K) → K, definition_10_2_2 K A ∧ ¬definition_10_2_1 K A) ∧
    (∃ B : (Fin 2 → K) → K, definition_10_2_1 K B ∧ ¬definition_10_2_2 K B) := by
  have nonzero (A : (Fin 2 → K) → K) (value : A (fun _ => 1) = 1)
      (joint : definition_10_2_1 K A) (separate : definition_10_2_2 K A) : False := by
    have zero := zeroIfBothLinear le_rfl joint separate (fun _ => 1)
    exact one_ne_zero (value.symm.trans zero)
  constructor
  · let product := fun x : Fin 2 → K => x 0 * x 1
    have separate : definition_10_2_2 K product := by
      intro x i
      fin_cases i
      · constructor <;> intros <;> simp [product, add_mul, mul_assoc]
      · constructor <;> intros <;> simp [product, mul_add, mul_left_comm]
    exact ⟨product, separate, fun joint => nonzero product (one_mul _) joint separate⟩
  let projection := fun x : Fin 2 → K => x 0
  have joint : definition_10_2_1 K projection :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨projection, joint, nonzero projection rfl joint⟩

abbrev SeparateVersusJointLinearity := @p066_l29

end Zorich.MathematicalAnalysis2.Chapter10
