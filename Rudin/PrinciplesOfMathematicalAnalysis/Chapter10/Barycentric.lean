import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AffineSimplex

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

def helper_weights (x : R k) : R (k+1) := Fin.cons (1 - ∑ i, x i) x
noncomputable abbrev BarycentricWeights := @helper_weights
local notation "B" => helper_weights

theorem helper_weights_sum (x : R k) : ∑ i, B x i = 1 := by
  simp [helper_weights,Fin.sum_univ_succ]
noncomputable abbrev BarycentricSum := @helper_weights_sum

theorem helper_weights_nonneg (x : R k) : x ∈ Q k ↔ ∀ i, 0 ≤ B x i := by
  constructor
  · rintro ⟨a,b⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [helper_weights] using b
    simpa [helper_weights] using (show 0 ≤ x j from a j)
  intro h
  exact ⟨fun i => by simpa [helper_weights] using h i.succ,by simpa [helper_weights] using h 0⟩
noncomputable abbrev BarycentricSimplexCriterion := @helper_weights_nonneg

theorem helper_weights_affine (p : Fin (k+1) → R n) (x : R k) :
    S p x = ∑ i, B x i • p i := by
  rw [Fin.sum_univ_succ]
  simp [helper_weights,definition_10_26_simplex,smul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_smul,sub_smul]
  abel
noncomputable abbrev BarycentricParametrization := @helper_weights_affine

def helper_vertices (k : ℕ) : Fin (k+1) → R k := Fin.cons 0 (fun i => vec i)
noncomputable abbrev StandardVertices := @helper_vertices

theorem definition_10_26_identity (k : ℕ) : S (helper_vertices k) = id := by
  funext u i
  simp [definition_10_26_simplex,helper_vertices,Finset.sum_apply,Pi.single_apply]
noncomputable abbrev IdentitySimplex := @definition_10_26_identity

def helper_reparam (σ : Equiv.Perm (Fin (k+1))) := S (helper_vertices k ∘ σ)
noncomputable abbrev SimplexReparametrization := @helper_reparam
local notation "P" => helper_reparam

theorem helper_reparam_weights (σ : Equiv.Perm (Fin (k+1))) (x : R k) :
    B (P σ x) = B x ∘ σ.symm := by
  have a : P σ x = fun i : Fin k => B x (σ.symm i.succ) := by
    unfold helper_reparam
    rw [helper_weights_affine,← Equiv.sum_comp σ.symm (fun i => B x i • (helper_vertices k ∘ σ) i)]
    funext i
    simp [Fin.sum_univ_succ,helper_vertices,Finset.sum_apply,Pi.single_apply]
  rw [a]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := Equiv.sum_comp σ.symm (B x)
    rw [helper_weights_sum,Fin.sum_univ_succ] at h
    simp only [helper_weights,Fin.cons_zero,comp_apply] at h ⊢
    linarith
  simp [helper_weights]
noncomputable abbrev ReorderedWeights := @helper_reparam_weights

theorem theorem_10_27_reparam (p : Fin (k+1) → R n) (σ : Equiv.Perm (Fin (k+1))) :
    S (p ∘ σ) = S p ∘ P σ := by
  funext x
  rw [comp_apply,helper_weights_affine,helper_weights_affine,helper_reparam_weights]
  exact Fintype.sum_equiv σ _ _ fun i => by simp
noncomputable abbrev ReorderedParametrization := @theorem_10_27_reparam

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
