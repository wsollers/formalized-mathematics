import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PullbackDerivative

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {m p q : ℕ} {T : (R n) → R m}
variable {a b : (Fin k → Fin m) → (R m) → ℝ}
local notation "df" => definition_10_18_df
local notation "wedge" => definition_10_17

local notation "d" => definition_10_18
local notation "pb" => definition_10_21
local notation "e" i:max => (Pi.single i (1 : ℝ))
variable {x : R n}

variable {r : ℕ} {S : (R m) → R r}

theorem theorem_10_23_component (s : DifferentiableAt ℝ S (T x)) (t : DifferentiableAt ℝ T x)
    (i : Fin r) (j : Fin n) :
    df (fun y => S (T y) i) (fun _ => j) x =
      ∑ l : Fin m, df (fun z => S z i) (fun _ => l) (T x) *
        df (fun y => T y l) (fun _ => j) x := by
  have c : DifferentiableAt ℝ (fun z => S z i) (T x) := differentiableAt_pi.mp s i
  rw [show (fun y => S (T y) i) = (fun z => S z i) ∘ T from rfl,
    theorem_10_22_df c t]
  unfold definition_10_21
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m))
  intro L
  simp only [Fin.prod_univ_one]
  rfl
noncomputable abbrev PullbackComponentChain := @theorem_10_23_component

theorem theorem_10_23 (s : DifferentiableAt ℝ S (T x)) (t : DifferentiableAt ℝ T x)
    (b : (Fin k → Fin r) → (R r) → ℝ) (L : Fin k → Fin n) :
    pb T (pb S b) L x = pb (S ∘ T) b L x := by
  simp only [definition_10_21,comp_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  simp_rw [theorem_10_23_component s t]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K _
  rw [Finset.prod_mul_distrib,mul_assoc]
noncomputable abbrev PullbackComposition := @theorem_10_23

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
