import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AffineSimplex
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

open Matrix

def helper_augmented (p : Fin (k+1) → R n) (I : Fin k → Fin n) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => (Fin.cons 1 (p j ∘ I) : R (k+1)) i
noncomputable abbrev AugmentedVertices := @helper_augmented

theorem helper_augmented_det (p : Fin (k+1) → R n) (I : Fin k → Fin n) :
    (helper_augmented p I).det = (Matrix.of fun i j : Fin k => p j.succ (I i) - p 0 (I i)).det := by
  let e : Fin 1 ⊕ Fin k ≃ Fin (k+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  let B : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ _ => 1
  let C : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun i _ => p 0 (I i)
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => p j.succ (I i)
  have a (i : Fin 1) : e (.inl i) = 0 := by
    rw [Subsingleton.elim i 0]; rfl
  have b (i : Fin k) : e (.inr i) = i.succ := by
    apply Fin.ext
    simp [e,Nat.add_comm]
  have h : (helper_augmented p I).submatrix e e = Matrix.fromBlocks 1 B C D := by
    ext (i|i) (j|j) <;>
      simp [a,b,helper_augmented,Matrix.one_apply,show ∀ i : Fin 1, i = 0 from fun i => Subsingleton.elim i 0,B,C,D]
  rw [← Matrix.det_submatrix_equiv_self e,h,Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [Matrix.mul_apply,B,C,D]
noncomputable abbrev EdgeDeterminant := @helper_augmented_det

theorem theorem_10_27_minor (p : Fin (k+1) → R n) (I : Fin k → Fin n) (u : R k) :
    J I (S p) u = (helper_augmented p I).det := by
  obtain ⟨A,a,b⟩ := definition_10_26_linear p
  let L := A.toContinuousLinearMap
  have h : HasFDerivAt (S p) L u := by
    rw [show S p = (fun x => p 0 + L x) from funext a]
    exact L.hasFDerivAt.const_add _
  rw [definition_10_11_matrix _ h.differentiableAt,h.fderiv,helper_augmented_det]
  congr 1
  ext i j
  exact congrFun (b j) (I i)
noncomputable abbrev AffineCoordinateMinor := @theorem_10_27_minor

theorem theorem_10_27_reorder (p : Fin (k+1) → R n) (σ : Equiv.Perm (Fin (k+1)))
    (I : Fin k → Fin n) (x y : R k) :
    J I (S (p ∘ σ)) x = (σ.sign : ℤ) * J I (S p) y := by
  rw [theorem_10_27_minor,theorem_10_27_minor]
  exact Matrix.det_permute' σ (helper_augmented p I)
noncomputable abbrev OrientedMinorSign := @theorem_10_27_reorder

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
