import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BasicWedge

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

variable {a a' : (Fin p → Fin n) → (R n) → ℝ} {b b' : (Fin q → Fin n) → (R n) → ℝ}

def definition_10_17 (a : (Fin p → Fin n) → (R n) → ℝ)
    (b : (Fin q → Fin n) → (R n) → ℝ) (L : Fin (p+q) → Fin n) (x : R n) :=
  a (L ∘ Fin.castAdd q) x * b (L ∘ Fin.natAdd p) x
noncomputable abbrev WedgeProduct := @definition_10_17

local notation "wedge" => definition_10_17

theorem definition_10_17_pair (U : Fin p → Fin n) (V : Fin q → Fin n) (x : R n) :
    wedge a b (ap U V) x = a U x * b V x := by
  simp [definition_10_17,Function.comp_def]
noncomputable abbrev ProductCoefficients := @definition_10_17_pair

theorem definition_10_17_continuous (ha : ∀ I, ContinuousOn (a I) E)
    (hb : ∀ L, ContinuousOn (b L) E) (K : Fin (p+q) → Fin n) :
    ContinuousOn (wedge a b K) E := (ha _).mul (hb _)
noncomputable abbrev WedgeContinuity := @definition_10_17_continuous

theorem definition_10_17_distributive :
    wedge (a+a') b = wedge a b + wedge a' b ∧ wedge a (b+b') = wedge a b + wedge a b' := by
  constructor <;> funext L x <;> simp [definition_10_17,add_mul,mul_add]
noncomputable abbrev WedgeDistributivity := @definition_10_17_distributive

theorem definition_10_17_assoc (c : (Fin r → Fin n) → (R n) → ℝ)
    (K : Fin (p+q+r) → Fin n) :
    wedge (wedge a b) c K = wedge a (wedge b c) (K ∘ Fin.cast (Nat.add_assoc p q r).symm) := by
  funext x
  simp only [definition_10_17,mul_assoc]
  have h : K ∘ Fin.natAdd (p + q) =
      ((K ∘ Fin.cast (Nat.add_assoc p q r).symm) ∘ Fin.natAdd p) ∘ Fin.natAdd q := by
    funext i
    apply congrArg K
    apply Fin.ext
    simp [Nat.add_assoc]
  rw [h]
  rfl
noncomputable abbrev WedgeAssociativity := @definition_10_17_assoc

theorem definition_10_17_scalar (f : (R n) → ℝ) (U : Fin p → Fin n) (x : R n) :
    wedge (fun _ : Fin 0 → Fin n => f) a (ap Fin.elim0 U) x = f x * a U x ∧
    wedge a (fun _ : Fin 0 → Fin n => f) (ap U Fin.elim0) x = f x * a U x := by
  rw [definition_10_17_pair,definition_10_17_pair,mul_comm]
  exact ⟨rfl,rfl⟩
noncomputable abbrev WedgeZeroForm := @definition_10_17_scalar

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
