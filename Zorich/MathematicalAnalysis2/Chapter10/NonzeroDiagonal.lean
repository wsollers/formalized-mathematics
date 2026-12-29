import Zorich.MathematicalAnalysis2.Chapter10.SymmetricPowerStep
import Zorich.MathematicalAnalysis2.Chapter10.ConstantDifferential
import Zorich.MathematicalAnalysis2.Chapter10.RepeatedDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
open DifferentialTarget ArgumentSplit

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 105:9–11. The text uses that some repeated input detects
-- a nonzero symmetric form. For a supplied proof, differentiate
-- the identically zero diagonal, freeing one input at each step.
theorem symmetricDiagonalDetermines (n : ℕ)
    (A : p074_l22 K (fun _ : Fin n => X) Y)
    (symmetric : ∀ v i j, A.val (v ∘ Equiv.swap i j) = A.val v)
    (zero : ∀ x, A.val (fun _ => x) = 0) : ∀ v, A.val v = 0 := by
  induction n generalizing Y with
  | zero =>
    intro v
    rw [show v = fun _ => (0 : X) from Subsingleton.elim _ _, zero]
  | succ n previous =>
    have derivativeZero (x : X) : (powerStep A).val (fun _ => x) = 0 := by
      have tangent := powerStep_derivative A symmetric x
      obtain ⟨d, constant⟩ := example_10_3_1 K (x := x) (U := Set.univ)
        (f := fun z => A.val (fun _ => z)) (by simp) (fun z _ => zero z)
      exact ((proposition_10_3_1 d).unique tangent (differentialAt_spec d)).trans constant
    have allZero := previous (powerStep A) (powerStep_symmetric A symmetric) derivativeZero
    intro v
    have last := congrArg (fun B : continuousLinearSubspace K X Y => B.val (v (Fin.last n)))
      (allZero (Fin.init v))
    change ((powerStep A).val (Fin.init v)).val (v (Fin.last n)) = 0 at last
    rw [powerStep_apply, Fin.snoc_init_self, ← Nat.cast_smul_eq_nsmul K] at last
    exact (smul_eq_zero.mp last).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem nonzeroDiagonal {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X} (n : ℕ)
    (member : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain)
    (nonzero : (definition_10_5_1 ℝ U f (n + 1)).representative x ≠ 0) :
    ∃ h : X, h ≠ 0 ∧ formula_10_68 n member h ≠ 0 := by
  by_contra! none
  have diagonal (h : X) : (multilinearDifferential n member).val (fun _ => h) = 0 := by
    by_cases vanishes : h = 0
    · exact MultilinearMap.map_coord_zero _ (0 : Fin (n + 1)) vanishes
    exact none h vanishes
  have total := symmetricDiagonalDetermines _ _ (proposition_10_5_1 ℝ n member) diagonal
  apply nonzero
  apply (differentialArguments ℝ X ℝ n).injective
  rw [map_zero]
  apply Subtype.ext
  exact MultilinearMap.ext total

end Zorich.MathematicalAnalysis2.Chapter10
