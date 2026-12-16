import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Differential
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Wedge

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {p q r : ℕ} {U : Fin p → Fin n} {V : Fin q → Fin n} {W : Fin r → Fin n}
local notation "sig" => definition_10_14_sign
local notation "ap" => Fin.append

def helper_rotate (p q : ℕ) : Equiv.Perm (Fin (p+q+1)) :=
  let H : Fin (p+1) ⊕ Fin q ≃ Fin (p+q+1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  H.permCongr (Equiv.Perm.sumCongr (finRotate (p+1)) 1)
noncomputable abbrev RotateLeadingBlock := @helper_rotate

theorem theorem_10_20_rotate (p q : ℕ) :
    let σ := helper_rotate p q
    (Equiv.Perm.sign σ : ℤ) = (-1:ℤ)^p ∧
    (∀ i : Fin p, σ (Fin.castAdd (q+1) i) = (Fin.castAdd q i).succ) ∧
    σ (Fin.natAdd p (0 : Fin (q+1))) = 0 ∧
    ∀ j : Fin q, σ (Fin.natAdd p j.succ) = (Fin.natAdd p j).succ := by
  intro σ
  let H : Fin (p+1) ⊕ Fin q ≃ Fin (p+q+1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have a (i : Fin (p+1)) : σ (H (.inl i)) = H (.inl (finRotate (p+1) i)) := by
    simp [σ,helper_rotate,H,Equiv.permCongr_apply]
  have b (j : Fin q) : σ (H (.inr j)) = H (.inr j) := by
    simp [σ,helper_rotate,H,Equiv.permCongr_apply]
  refine ⟨by simp [σ,helper_rotate,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr,
    sign_finRotate],?_,?_,?_⟩
  · intro i
    have z := a i.castSucc
    rw [show finRotate (p+1) i.castSucc = i.succ from finRotate_of_lt i.isLt] at z
    exact z
  · have z := a (Fin.last p)
    rw [finRotate_last] at z
    exact z
  intro j
  have r : Fin.natAdd p j.succ = H (.inr j) := by
    apply Fin.ext; simp [H]; omega
  have t : (Fin.natAdd p j).succ = H (.inr j) := by
    apply Fin.ext; simp [H]; omega
  rw [r,t,b]
noncomputable abbrev GradedRotationSign := @theorem_10_20_rotate

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
