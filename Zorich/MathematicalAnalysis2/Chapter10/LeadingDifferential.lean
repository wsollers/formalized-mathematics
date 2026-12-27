import Zorich.MathematicalAnalysis2.Chapter10.NonzeroDiagonal
import Zorich.MathematicalAnalysis2.Chapter10.TaylorFormula
import Mathlib.Analysis.Asymptotics.Lemmas

namespace Zorich.MathematicalAnalysis2.Chapter10
open DifferentialTarget Filter Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {f : X → ℝ} {x : X}

-- PDF 105:3–7. Keep the small scalar coefficient of the error
-- explicit for use on both a fixed line and the whole sphere.
structure LeadingDifferential (f : X → ℝ) (x : X) (k : ℕ) (P : X → ℝ) where
  homogeneous : ∀ (t : ℝ) (h : X), P (t • h) = t ^ k * P h
  α : X → ℝ
  small : Tendsto α (𝓝 0) (𝓝 0)
  expansion : ∀ h, f (x + h) - f x = (k.factorial : ℝ)⁻¹ * P h + α h * ‖h‖ ^ k

-- Each of the lower differentials vanishes, leaving just f(x)
-- in the polynomial of order k−1.
private theorem lowerTermsVanish (n : ℕ)
    (lower : ∀ j : ℕ, 0 < j → j ≤ n → (definition_10_5_1 ℝ U f j).representative x = 0)
    (h : X) : taylorPolynomial ℝ U f x n h = f x := by
  induction n with
  | zero => exact taylorPolynomial_zeroOrder ℝ U f x h
  | succ n previous =>
    rw [taylorPolynomial_succ, previous (fun j positive order =>
      lower j positive (Nat.le_succ_of_le order)), TaylorShift.power, lower _ (by omega) le_rfl,
      map_zero, smul_zero, add_zero]

noncomputable def leadingDifferential (n : ℕ)
    (member : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain)
    (lower : ∀ j : ℕ, 0 < j → j ≤ n → (definition_10_5_1 ℝ U f j).representative x = 0) :
    LeadingDifferential f x (n + 1) (formula_10_68 n member) := by
  let R := fun h => f (x + h) - taylorPolynomial ℝ U f x (n + 1) h
  refine ⟨?_, fun h => R h / ‖h‖ ^ (n + 1), (theorem_10_6_1 n member).tendsto_div_nhds_zero, ?_⟩
  · intro t h
    have identity := (multilinearDifferential n member).val.map_smul_univ
      (fun _ => t) (fun _ => h)
    simpa [formula_10_68, smul_eq_mul] using identity
  intro h
  by_cases zero : h = 0
  · subst h
    have vanish : formula_10_68 n member 0 = 0 :=
      MultilinearMap.map_coord_zero _ (0 : Fin (n + 1)) rfl
    simp [vanish]
  have positive := norm_pos_iff.mpr zero
  rw [div_mul_cancel₀ _ (pow_ne_zero _ positive.ne')]
  unfold R
  rw [taylorPolynomial_succ, lowerTermsVanish n lower,
    TaylorShift.diagonal ℝ U f n member, smul_eq_mul]
  ring

namespace LeadingDifferential
variable {k : ℕ} {P : X → ℝ}

def neg (term : LeadingDifferential f x k P) :
    LeadingDifferential (-f) x k (-P) where
  homogeneous t h := by simp [term.homogeneous]
  α h := -term.α h
  small := by simpa using term.small.neg
  expansion h := by
    simp only [Pi.neg_apply]
    linarith only [term.expansion h]

end LeadingDifferential
end Zorich.MathematicalAnalysis2.Chapter10
