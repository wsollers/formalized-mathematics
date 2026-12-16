import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RadialForms

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory Real
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ))
local notation "M" => helper_minor
local notation "V" => helper_value
local notation "d" => definition_10_18
variable {k n : ℕ} {I : Fin (k+1) → Fin n} {x : R n}


local notation "P" => exercise_10_23_square
local notation "E" => exercise_10_23_domain
local notation "C" => helper_radial_contraction
local notation "w" => helper_radial_weight
local notation "ω" => exercise_10_23

theorem helper_cofactor_row (i : Fin n) (I : Fin (k+1) → Fin n) (x : R n)
    (W : Fin (k+1) → R n) :
    (∑ j, (-1:ℝ)^j.val * W j i * M I (Fin.cons x (W ∘ j.succAbove))) =
      x i * M I W - M (Fin.cons i I) (Fin.cons x W) := by
  have a (j : Fin (k+1)) : (Fin.cons x W : Fin (k+2) → R n) ∘ j.succ.succAbove =
      Fin.cons x (W ∘ j.succAbove) := by
    funext l; cases l using Fin.cases <;> simp [Fin.succ_succAbove_succ]
  conv_rhs => rw [helper_minor_first,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,pow_zero,one_mul,pow_succ,
    mul_neg,mul_one,neg_mul,Finset.sum_neg_distrib,a,Fin.succAbove_zero]
  rw [show (Fin.cons x W : Fin (k+2) → R n) ∘ Fin.succ = W by funext j; simp]
  ring
noncomputable abbrev RadialCofactorExpansion := @helper_cofactor_row

theorem helper_contraction_d {f : (R n) → ℝ} (h : DifferentiableAt ℝ f x)
    (I : Fin (k+1) → Fin n) (W : Fin (k+1) → R n) :
    V (d (C I f)) x W = (fderiv ℝ f x x + ((k:ℝ)+1)*f x) * M I W -
      ∑ i, fderiv ℝ f x (vec i) * M (Fin.cons i I) (Fin.cons x W) := by
  have a (y : R n) : fderiv ℝ f x y = ∑ i, fderiv ℝ f x (vec i) * y i := by
    conv_lhs => rw [show y = ∑ i, y i • (vec i : R n) by
      funext j; simp [Finset.sum_apply,Pi.single_apply]]
    simp [mul_comm]
  rw [helper_value_d]
  simp_rw [helper_contraction_diff h,mul_add,Finset.sum_add_distrib]
  have b (j : Fin (k+1)) :
      (-1:ℝ)^j.val * (f x * M I (Fin.cons (W j) (W ∘ j.succAbove))) = f x * M I W := by
    rw [mul_left_comm,helper_minor_replace]
  simp_rw [b]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  simp_rw [fun j => a (W j),Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,a x]
  have g (i : Fin n) :
      (∑ j, (-1:ℝ)^j.val * (fderiv ℝ f x (vec i) * W j i * M I (Fin.cons x (W ∘ j.succAbove)))) =
        fderiv ℝ f x (vec i) * (x i * M I W - M (Fin.cons i I) (Fin.cons x W)) := by
    rw [← helper_cofactor_row,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [g,mul_sub,Finset.sum_sub_distrib]
  simp only [add_mul,Finset.sum_mul,mul_assoc]
  ring
noncomputable abbrev ExteriorDerivativeRadialContraction := @helper_contraction_d

theorem helper_radial_domain_open (I : Fin (k+1) → Fin n) : IsOpen (E I) :=
  isOpen_lt continuous_const (show Continuous (P I) by unfold exercise_10_23_square; fun_prop)
noncomputable abbrev OpenRadialDomain := @helper_radial_domain_open

theorem helper_weight_smooth (I : Fin (k+1) → Fin n) : ContDiffOn ℝ 1 (w I) (E I) := by
  have a : ContDiffOn ℝ 1 (P I) (E I) := by unfold exercise_10_23_square; fun_prop
  exact ((a.sqrt fun x hx => (show 0 < P I x from hx).ne').pow _).inv
    (fun x hx => pow_ne_zero _ (sqrt_pos.mpr hx).ne')
noncomputable abbrev RadialWeightSmooth := @helper_weight_smooth

theorem helper_weight_partial (h : x ∈ E I) (y : R n) :
    fderiv ℝ (w I) x y = -((k:ℝ)+1) * w I x / P I x * (∑ j, x (I j) * y (I j)) := by
  have p : 0 < P I x := h
  have b := sqrt_pos.mpr p
  have c := ((helper_weight_smooth I).contDiffAt ((helper_radial_domain_open I).mem_nhds h)).differentiableAt one_ne_zero
  apply (c.hasFDerivAt.hasLineDerivAt y).unique
  let z := fun t : ℝ => x + t • y
  have a (i : Fin n) : HasDerivAt (fun t => z t i) (y i) 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).mul_const (y i)).const_add (x i)
  have t : z 0 = x := by simp [z]
  have q : HasDerivAt (fun t => P I (z t)) (2 * ∑ j, x (I j)* y (I j)) 0 := by
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro j _
    apply ((a (I j)).pow 2).congr_deriv
    simp [t]; ring
  have e := ((q.sqrt (by rw [t]; exact p.ne')).pow (k+1)).inv
    (by change (√(P I (z 0)))^(k+1) ≠ 0; rw [t]; exact pow_ne_zero _ b.ne')
  simp only [Pi.pow_apply,t,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at e
  unfold HasLineDerivAt
  convert! e using 1
  unfold helper_radial_weight
  rw [pow_succ]
  field_simp
  ring_nf
  try simp only [Real.sq_sqrt p.le]
  try ring
noncomputable abbrev RadialWeightDirectionalDerivative := @helper_weight_partial

theorem helper_contraction_homogeneous {f : (R n) → ℝ} (c : DifferentiableAt ℝ f x)
    (I : Fin (k+1) → Fin n) (W : Fin (k+1) → R n)
    (a : fderiv ℝ f x x = -((k:ℝ)+1) * f x)
    (b : ∀ i, i ∉ Set.range I → fderiv ℝ f x (vec i) = 0) :
    V (d (C I f)) x W = 0 := by
  rw [helper_contraction_d c,a,neg_mul,neg_add_cancel,zero_mul]
  suffices (∑ i, fderiv ℝ f x (vec i) * M (Fin.cons i I) (Fin.cons x W)) = 0 by rw [this,sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : i ∈ Set.range I
  · obtain ⟨j,rfl⟩ := e
    apply mul_eq_zero_of_right
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j)
    funext l; simp
  rw [b i e,zero_mul]
noncomputable abbrev HomogeneousRadialClosed := @helper_contraction_homogeneous

theorem exercise_10_23_a (I : Fin (k+1) → Fin n) :
    definition_10_34_closed (E I) (ω I) := by
  refine ⟨helper_radial_domain_open I,helper_contraction_regular (helper_weight_smooth I) I,?_⟩
  apply helper_value_eq
  intro x hx W
  have h := ((helper_weight_smooth I).contDiffAt ((helper_radial_domain_open I).mem_nhds hx)).differentiableAt one_ne_zero
  rw [show V (0 : (Fin (k+1) → Fin n) → (R n) → ℝ) x W = 0 by simp [helper_value]]
  apply helper_contraction_homogeneous h
  · rw [helper_weight_partial hx,show ∑ j, x (I j) * x (I j) = P I x by
      simp [exercise_10_23_square,sq]]
    exact div_mul_cancel₀ _ (show 0 < P I x from hx).ne'
  intro i hi
  have e : ∀ j, I j ≠ i := fun j a => hi ⟨j,a⟩
  rw [helper_weight_partial hx]
  simp [e]
noncomputable abbrev RadialAngularClosed := @exercise_10_23_a

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
