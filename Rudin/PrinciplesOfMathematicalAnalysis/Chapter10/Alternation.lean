import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.FormAlgebra

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

def definition_10_13_term (I : Fin k → Fin n) (a : (R n) → ℝ) (L : Fin k → Fin n) (x : R n) :=
  if L = I then a x else 0
noncomputable abbrev SingleFormTerm := @definition_10_13_term

theorem definition_10_13_permute (I : Fin k → Fin n) (σ : Equiv.Perm (Fin k))
    {u : R k} (p : DifferentiableAt ℝ Φ u) :
    J (I ∘ σ) Φ u = (↑(Equiv.Perm.sign σ) : ℤ) * J I Φ u := by
  rw [definition_10_11_matrix _ p,definition_10_11_matrix _ p]
  exact Matrix.det_permute σ (Matrix.of fun i j => fderiv ℝ Φ u (Pi.single j 1) (I i))
noncomputable abbrev PermuteCoordinates := @definition_10_13_permute

theorem definition_10_13_swap (I : Fin k → Fin n) (a : (R n) → ℝ) {i j : Fin k} (h : i ≠ j) :
    definition_10_13 E (definition_10_13_term (I ∘ Equiv.swap i j) a)
      (-definition_10_13_term I a) := by
  intro D Φ d _ p
  rw [definition_10_13_neg]
  simp [definition_10_11_integral,definition_10_13_term,ite_mul,← integral_neg]
  apply setIntegral_congr_fun (definition_10_10_compact d).measurableSet
  intro u hu
  dsimp only
  rw [definition_10_13_permute I _ ((p u hu).differentiableAt one_ne_zero)]
  simp [Equiv.Perm.sign_swap h]
noncomputable abbrev SwapFormIndices := @definition_10_13_swap

theorem definition_10_13_repeated (I : Fin k → Fin n) (h : ¬Injective I)
    {u : R k} (p : DifferentiableAt ℝ Φ u) : J I Φ u = 0 := by
  rw [definition_10_11_matrix _ p]
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,a,b⟩ := h
  apply Matrix.det_zero_of_row_eq b
  funext r
  simp [a]
noncomputable abbrev RepeatedIndexVanishes := @definition_10_13_repeated

theorem definition_10_13_filter (A : (Fin k → Fin n) → (R n) → ℝ) :
    definition_10_13 E A (fun I => if Injective I then A I else 0) := by
  intro D Φ d _ p
  apply setIntegral_congr_fun (definition_10_10_compact d).measurableSet
  intro u hu
  apply Finset.sum_congr rfl
  intro I _
  by_cases h : Injective I
  · simp [h]
  simp [definition_10_13_repeated I h ((p u hu).differentiableAt one_ne_zero)]
noncomputable abbrev DiscardRepeatedIndices := @definition_10_13_filter

theorem definition_10_13_dimension (h : n < k) (A : (Fin k → Fin n) → (R n) → ℝ) :
    definition_10_13 E A 0 := by
  have z : ∀ I : Fin k → Fin n, ¬Injective I := by
    intro I a
    have e := Fintype.card_le_of_injective I a
    simp at e
    exact h.not_ge e
  simpa [z] using! (definition_10_13_filter (E := E) A)
noncomputable abbrev FormAboveDimension := @definition_10_13_dimension

theorem definition_10_13_anti (i j : Fin n) :
    definition_10_13 E (definition_10_13_term ![i,j] 1) (-definition_10_13_term ![j,i] 1) := by
  have e : ![j,i] ∘ Equiv.swap (0 : Fin 2) 1 = ![i,j] := by
    funext k; fin_cases k <;> rfl
  rw [← e]
  exact definition_10_13_swap _ _ zero_ne_one
noncomputable abbrev AnticommutingDifferentials := @definition_10_13_anti

theorem definition_10_13_square (i : Fin n) :
    definition_10_13 E (definition_10_13_term ![i,i] 1) 0 := by
  rw [definition_10_13_zero]
  intro D Φ d _ p
  simp [definition_10_11_integral,definition_10_13_term,ite_mul]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  exact definition_10_13_repeated ![i,i] (fun h => zero_ne_one (h (show ![i,i] 0 = ![i,i] 1 from rfl)))
    ((p u hu).differentiableAt one_ne_zero)
noncomputable abbrev DifferentialSquareZero := @definition_10_13_square

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
