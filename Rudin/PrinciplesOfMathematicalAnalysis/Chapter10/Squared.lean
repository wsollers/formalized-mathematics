import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Differential
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Wedge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

local notation "e" i:max => (Pi.single i (1 : ℝ))
variable {f : (R n) → ℝ} {γ : ℝ → R n}

local notation "d" => definition_10_18

theorem theorem_10_20_mixed {x : R n} (c : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i) =
    fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e j) := by
  have h := (c.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have r (a b : Fin n) :
      fderiv ℝ (fun y => fderiv ℝ f y (e b)) x (e a) =
        fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const (e b : R n) x)).fderiv]
    simp
  rw [r,r]
  exact c.isSymmSndFDerivAt (by simp) _ _
noncomputable abbrev MixedCoordinatePartials := @theorem_10_20_mixed

theorem theorem_10_20_pair {x : R n} (c : ∀ I, ContDiffAt ℝ 2 (A I) x)
    (L : Fin (k+2) → Fin n) :
    d (d A) (L ∘ Equiv.swap 0 1) x = d (d A) L x := by
  have h : ((L ∘ Equiv.swap 0 1) ∘ Fin.succ) ∘ Fin.succ = (L ∘ Fin.succ) ∘ Fin.succ := by
    funext i
    simp [Equiv.swap_apply_def,show i.succ.succ ≠ 1 from fun h => Fin.succ_ne_zero i (Fin.succ_injective _ (show i.succ.succ = (0 : Fin (k+1)).succ from h))]
  simp only [definition_10_18,h]
  simp only [comp_apply,Fin.succ_zero_eq_one,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact theorem_10_20_mixed (c _) _ _
noncomputable abbrev SymmetricDerivativePair := @theorem_10_20_pair

theorem theorem_10_20_b (o : IsOpen E) (c : ∀ I, ContDiffOn ℝ 2 (A I) E) :
    definition_10_13 E (d (d A)) 0 := by
  rw [definition_10_13_zero]
  intro D Φ h m p
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  let σ := Equiv.swap (0 : Fin (k+2)) 1
  let τ : Equiv.Perm (Fin (k+2) → Fin n) := Equiv.arrowCongr σ (Equiv.refl _)
  let g (L : Fin (k+2) → Fin n) := d (d A) L (Φ u) * J L Φ u
  have z (L) : g (τ L) = -g L := by
    have a : τ L = L ∘ σ := by funext i; simp [τ,σ]
    rw [a]
    unfold g
    rw [theorem_10_20_pair (fun I => (c I).contDiffAt (o.mem_nhds (m hu))),
      definition_10_13_permute _ _ ((p u hu).differentiableAt one_ne_zero)]
    simp [σ,Equiv.Perm.sign_swap zero_ne_one]
  have q := Equiv.sum_comp τ g
  simp_rw [z,Finset.sum_neg_distrib] at q
  change ∑ L, g L = 0
  linarith
noncomputable abbrev ExteriorDerivativeSquared := @theorem_10_20_b

theorem example_10_19_derivative :
    d (fun (I : Fin 1 → Fin 2) (x : R 2) => if I 0 = 1 then x 0 else 0) =
      definition_10_13_term ![0,1] 1 := by
  funext L x
  have h : L = ![0,1] ↔ L 0 = 0 ∧ L 1 = 1 := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    rintro ⟨a,b⟩
    funext i; fin_cases i <;> assumption
  by_cases b : L 1 = 1
  · have q : fderiv ℝ (fun y : R 2 => y 0) x =
        (ContinuousLinearMap.proj 0 : (R 2) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj 0 : (R 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
    simp [definition_10_18,definition_10_13_term,b,q,h,Pi.single_apply,eq_comm]
  simp [definition_10_18,definition_10_13_term,b,h]
noncomputable abbrev CoordinateFormDerivative := @example_10_19_derivative

theorem example_10_19_nonzero :
    ¬definition_10_13 (Set.univ : Set (R 2)) (definition_10_13_term ![0,1] 1) 0 := by
  intro z
  have h : StrictMono (![0,1] : Fin 2 → Fin 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hij | omega
  have a := theorem_10_15 (A := definition_10_13_term (![0,1] : Fin 2 → Fin 2) 1) isOpen_univ (fun I => by
      unfold definition_10_13_term
      by_cases q : I = ![0,1] <;> simp [q,continuous_const])
    (fun I b => by
      have q : I ≠ ![0,1] := fun g => b (g.symm ▸ h)
      funext x; simp [definition_10_13_term,q]) z h (mem_univ 0)
  simpa [definition_10_13_term] using a
noncomputable abbrev CoordinateAreaNonzero := @example_10_19_nonzero

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
