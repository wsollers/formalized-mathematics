import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.VectorFields

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
local notation "eqf" => definition_10_13
local notation "valf" => helper_value
variable {E : Set (R 3)} {F G : (R 3) → R 3} {u : (R 3) → ℝ}


local notation "lf" => definition_10_42_line
local notation "ff" => definition_10_42_flux
local notation "grad" => definition_10_42_grad
local notation "curl" => definition_10_42_curl
local notation "divg" => definition_10_42_div
local notation "M" => helper_minor

set_option maxHeartbeats 1200000 in
theorem helper_divergence_eval (F : (R 3) → R 3) (x : R 3) (W : Fin 3 → R 3) :
    valf (d (ff F)) x W = divg F x * M id W := by
  let g (I : Fin 2 → Fin 3) (f : (R 3) → ℝ) :=
    ∑ i : Fin 3, fderiv ℝ f x (vec i) * M (Fin.cons i I) W
  let r (a : Fin 3) := fun y => F y a
  have e (I : Fin 2 → Fin 3) : g I (ff F I) =
      (if I = ![1,2] then g I (r 0) else 0) +
      (if I = ![2,0] then g I (r 1) else 0) +
      (if I = ![0,1] then g I (r 2) else 0) := by
    have q : ff F I = if I = ![1,2] then r 0 else if I = ![2,0] then r 1 else
        if I = ![0,1] then r 2 else 0 := by
      funext y; unfold definition_10_42_flux; split_ifs <;> rfl
    rw [q]
    have z : g I 0 = 0 := by simp [g]
    split_ifs <;> first | subst I; simp_all | simp_all
  have u : valf (d (ff F)) x W = ∑ I, g I (ff F I) := by
    unfold helper_value
    rw [← Equiv.sum_comp (Fin.consEquiv (n := 2) (fun _ => Fin 3)), Fintype.sum_prod_type,Finset.sum_comm]
    simp [g,Fin.consEquiv,definition_10_18,Function.comp_def]
  rw [u]
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have w : (id : Fin 3 → Fin 3) = ![0,1,2] := by funext i; fin_cases i <;> rfl
  rw [w]
  simp [g,definition_10_42_div,Fin.sum_univ_three,helper_minor,Matrix.det_fin_three,r]
  ring
noncomputable abbrev DivergenceEvaluation := @helper_divergence_eval

theorem theorem_10_43_div_form (o : IsOpen E) (c : ContDiffOn ℝ 1 F E) :
    EqOn (divg F) 0 E ↔ eqf E (d (ff F)) 0 := by
  constructor
  · intro h
    apply helper_value_eq
    intro x hx W
    rw [helper_divergence_eval,h hx]
    simp [helper_value]
  intro h x hx
  have b := helper_value_zero o (definition_10_18_continuous o (helper_field_flux c))
    h hx (fun i => vec i)
  rw [helper_divergence_eval] at b
  simpa [helper_minor,Matrix.det_fin_three,Pi.single_apply] using b
noncomputable abbrev DivergenceCriterion := @theorem_10_43_div_form

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
