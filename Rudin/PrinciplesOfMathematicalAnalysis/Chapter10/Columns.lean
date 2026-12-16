import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Pivot

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section
open Function
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ) )
variable {n m : ℕ}
variable {F H : (R n) → R n}

theorem theorem_10_7_expansion (p : theorem_10_7_prefix m F) :
    ∀ᶠ x in 𝓝 0, F x = definition_10_6_projection n m x +
      ∑ j : Fin n with m ≤ j.val, F x j • vec j := by
  filter_upwards [p] with x h
  funext j
  by_cases b : j.val < m
  · simp [definition_10_6_projection,Finset.sum_apply,Pi.single_apply,b,h j b,not_le.mpr b]
  simp [definition_10_6_projection,Finset.sum_apply,Pi.single_apply,b,le_of_not_gt b]
noncomputable abbrev FixedBlockExpansion := @theorem_10_7_expansion

theorem theorem_10_7_column (f : theorem_10_7_regular F) (i : Fin n)
    (p : theorem_10_7_prefix i.val F) :
    fderiv ℝ F 0 (vec i) = ∑ j : Fin n with i.val ≤ j.val,
      lineDeriv ℝ (fun x => F x j) 0 (vec i) • vec j := by
  let proj (j : Fin n) : (R n) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have D := (f.2.1.differentiableAt one_ne_zero).hasFDerivAt
  funext j
  by_cases h : i ≤ j
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [h]
    exact (((proj j).hasFDerivAt.comp 0 D).hasLineDerivAt (vec i)).lineDeriv.symm
  have u : j < i := lt_of_not_ge h
  have eq : (proj j) ∘ F =ᶠ[𝓝 0] (proj j) := p.mono fun _ a => a j u
  have K := congrArg (fun L : (R n) →L[ℝ] ℝ => L (vec i)) (eq.fderiv_eq (𝕜 := ℝ))
  rw [((proj j).hasFDerivAt.comp 0 D).fderiv,(proj j).hasFDerivAt.fderiv] at K
  exact K.trans (by simp [proj,ne_of_lt u,Finset.sum_apply,Pi.single_apply,h])
noncomputable abbrev FixedBlockDifferential := @theorem_10_7_column

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
