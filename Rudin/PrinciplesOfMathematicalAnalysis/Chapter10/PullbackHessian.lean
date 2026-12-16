import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Squared
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Pullback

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

def helper_second (T : (R n) → R m) (I : Fin k → Fin m) (L : Fin (k+1) → Fin n)
    (i : Fin k) (x : R n) :=
  (∏ j ∈ Finset.univ.erase i, df (fun y => T y (I j)) (fun _ => L j.succ) x) *
  fderiv ℝ (df (fun y => T y (I i)) (fun _ => L i.succ)) x (e (L 0))
noncomputable abbrev PullbackSecondTerm := @helper_second

theorem helper_second_symmetry (c : ContDiffAt ℝ 2 T x) (I : Fin k → Fin m)
    (L : Fin (k+1) → Fin n) (i : Fin k) :
    helper_second T I (L ∘ Equiv.swap 0 i.succ) i x = helper_second T I L i x := by
  unfold helper_second
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
      (show j.succ ≠ i.succ from fun h => (Finset.mem_erase.mp hj).1 (Fin.succ_injective _ h))]
  simp only [comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,definition_10_18_df]
  exact theorem_10_20_mixed (contDiffAt_pi.mp c (I i)) _ _
noncomputable abbrev PullbackSecondSymmetry := @helper_second_symmetry

theorem helper_second_cancels (c : ContDiffAt ℝ 2 T x) (I : Fin k → Fin m)
    {P : (R (k+1)) → R n} {u : R (k+1)} (h : DifferentiableAt ℝ P u) (i : Fin k) :
    ∑ L : Fin (k+1) → Fin n, helper_second T I L i x * J L P u = 0 := by
  let σ := Equiv.swap 0 i.succ
  let τ : Equiv.Perm (Fin (k+1) → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  let G (L : Fin (k+1) → Fin n) := helper_second T I L i x * J L P u
  have z (L) : G (τ L) = -G L := by
    have b : τ L = L ∘ σ := rfl
    rw [b]
    unfold G
    rw [helper_second_symmetry c,definition_10_13_permute _ _ h]
    simp [σ,Equiv.Perm.sign_swap (Fin.succ_ne_zero i).symm]
  have q := Equiv.sum_comp τ G
  simp_rw [z,Finset.sum_neg_distrib] at q
  change ∑ L, G L = 0
  linarith
noncomputable abbrev CancelPullbackHessians := @helper_second_cancels

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
