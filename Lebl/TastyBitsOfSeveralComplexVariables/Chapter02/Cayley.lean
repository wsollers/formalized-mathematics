import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Levi

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Complex Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def p069_l57 (x : E × ℂ) : E × ℂ :=
  ((1 - x.2)⁻¹ • x.1, I * ((1 + x.2) / (1 - x.2)))
abbrev SphereCoordinates := @p069_l57

def inverseChart (y : E × ℂ) : E × ℂ :=
  ((2 * I / (y.2 + I)) • y.1, (y.2 - I) / (y.2 + I))

private lemma forward_nonzero {w : ℂ} (hw : w ≠ 1) :
    I * ((1+w)/(1-w)) + I ≠ 0 := by
  rw [show I * ((1+w)/(1-w)) + I = 2 * I / (1-w) by
    field_simp [sub_ne_zero.mpr (Ne.symm hw)]; ring]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (sub_ne_zero.mpr (Ne.symm hw))

private lemma backward_nonzero {w : ℂ} (hw : w ≠ -I) :
    1 - (w-I)/(w+I) ≠ 0 := by
  have e := mt eq_neg_of_add_eq_zero_left hw
  rw [show 1 - (w-I)/(w+I) = 2 * I / (w+I) by field_simp [e]; ring]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) e

theorem exercise_2_3_11 :
    let A := {x : E × ℂ | x.2 ≠ 1}
    let B := {y : E × ℂ | y.2 ≠ -I}
    IsOpen A ∧ IsOpen B ∧ DifferentiableOn ℂ p069_l57 A ∧
    DifferentiableOn ℂ inverseChart B ∧ MapsTo p069_l57 A B ∧
    MapsTo inverseChart B A ∧ LeftInvOn inverseChart p069_l57 A ∧
    LeftInvOn p069_l57 inverseChart B := by
  dsimp only
  refine ⟨isOpen_ne_fun continuous_snd continuous_const,
    isOpen_ne_fun continuous_snd continuous_const,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have d : 1 - x.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    unfold p069_l57
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · intro x hx
    have d : x.2 + I ≠ 0 := mt eq_neg_of_add_eq_zero_left hx
    unfold inverseChart
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · intro x hx e
    exact forward_nonzero (w := x.2) hx (eq_neg_iff_add_eq_zero.mp e)
  · intro x hx e
    exact backward_nonzero (w := x.2) hx (sub_eq_zero.mpr (Eq.symm e))
  · rintro ⟨x,w⟩ (h : w ≠ 1)
    have a := forward_nonzero h
    have b := sub_ne_zero.mpr (Ne.symm h)
    apply Prod.ext
    · simp only [p069_l57,inverseChart,smul_smul]
      convert one_smul ℂ x using 2
      field_simp [a,b,I_ne_zero]; ring
    · simp only [p069_l57,inverseChart]
      field_simp [a,b,I_ne_zero]; ring
  · rintro ⟨x,w⟩ (h : w ≠ -I)
    have a := backward_nonzero h
    have b : w + I ≠ 0 := mt eq_neg_of_add_eq_zero_left h
    apply Prod.ext
    · simp only [p069_l57,inverseChart,smul_smul]
      convert one_smul ℂ x using 2
      field_simp [a,b,I_ne_zero]; ring
    · simp only [p069_l57,inverseChart]
      field_simp [a,b,I_ne_zero]; ring
abbrev CayleyBiholomorphism := @exercise_2_3_11

theorem example_2_3_7 (x : E) (w : ℂ) (h : w ≠ 1) :
    p069_l57 ((0 : E), -1) = (0,0) ∧
    (‖x‖^2 + ‖w‖^2 = 1 ↔ (p069_l57 (x,w)).2.im = ‖(p069_l57 (x,w)).1‖^2) ∧
    (‖x‖^2 + ‖w‖^2 < 1 ↔ ‖(p069_l57 (x,w)).1‖^2 < (p069_l57 (x,w)).2.im) := by
  have d : 0 < ‖1-w‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)) _
  have e : (p069_l57 (x,w)).2.im = (1 - ‖w‖^2) / ‖1-w‖^2 := by
    simp only [p069_l57,I_mul_im,div_re,normSq_eq_norm_sq,add_re,sub_re,add_im,
      sub_im,one_re,one_im]
    rw [← normSq_eq_norm_sq w,normSq_apply]; ring
  have f : ‖(p069_l57 (x,w)).1‖^2 = ‖x‖^2 / ‖1-w‖^2 := by
    simp only [p069_l57,norm_smul,norm_inv,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]
  rw [e,f,div_lt_div_iff_of_pos_right d,div_left_inj' d.ne']
  exact ⟨by simp [p069_l57],by constructor <;> intro <;> linarith,
    by constructor <;> intro <;> linarith⟩
abbrev LewyHalfSpace := @example_2_3_7

section Heisenberg
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def p070_l18 (x y : G × ℝ) : G × ℝ :=
  (x.1 + y.1,x.2 + y.2 + 2 * (inner ℂ y.1 x.1).im)
abbrev HeisenbergProduct := @p070_l18

theorem p070_l19 (x y z : G × ℝ) :
    p070_l18 (p070_l18 x y) z = p070_l18 x (p070_l18 y z) ∧
      p070_l18 x 0 = x ∧ p070_l18 0 x = x ∧
      p070_l18 x (-x) = 0 ∧ p070_l18 (-x) x = 0 := by
  refine ⟨Prod.ext (add_assoc _ _ _) ?_,?_,?_,?_,?_⟩
  · simp only [p070_l18,inner_add_left,inner_add_right,add_im]; ring
  all_goals simp [p070_l18,inner_self_eq_norm_sq_to_K,sq,Complex.mul_im]
abbrev HeisenbergGroupLaws := @p070_l19
end Heisenberg

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
