import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RadialPrimitive
import Mathlib.GroupTheory.Perm.Fin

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

variable {i : Fin n}
local notation "J" => Fin.snoc

local notation "B" => exercise_10_23_factor
local notation "L" => helper_latitude

theorem helper_snoc_minor (I : Fin (k+1) → Fin n) (i : Fin n) (Y : Fin (k+2) → R n) :
    M (J I i) Y = (-1:ℝ)^(k+1) * M (Fin.cons i I) Y := by
  rw [Fin.snoc_eq_cons_rotate]
  unfold helper_minor
  have e := Matrix.det_permute (finRotate (k+2))
    (Matrix.of fun a b => Y b ((Fin.cons i I : Fin (k+2) → Fin n) a))
  rw [sign_finRotate] at e
  simpa [-finRotate_apply] using! e
noncomputable abbrev RotateLastMinor := @helper_snoc_minor

theorem helper_weight_absent (h : x ∈ E I) (a : i ∉ Set.range I) :
    fderiv ℝ (w I) x (vec i) = 0 := by
  have e : ∀ j, I j ≠ i := fun j b => a ⟨j,b⟩
  rw [helper_weight_partial h]
  simp [e]
noncomputable abbrev AbsentWeightPartial := @helper_weight_absent

theorem helper_factor_absent (h : x ∈ E I) (i : Fin n) {j : Fin n}
    (a : j ∉ Set.range I) (b : i ≠ j) :
    fderiv ℝ (B I i) x (vec j) = 0 := by
  have e : ∀ l, I l ≠ j := fun l c => a ⟨l,c⟩
  rw [helper_latitude_deriv h,Fin.sum_univ_castSucc]
  simp [e,b]
noncomputable abbrev AbsentFactorPartial := @helper_factor_absent

theorem exercise_10_23_b (I : Fin (k+1) → Fin n) (i : Fin n) (a : i ∉ Set.range I) :
    definition_10_34 (E I) (ω (J I i)) ∧
    definition_10_13 (E I) (ω (J I i)) (d (fun K x => B I i x * ω I K x)) := by
  let f := fun x => B I i x * w I x
  have o := helper_radial_domain_open I
  have c : ContDiffOn ℝ 1 f (E I) := (helper_factor_regular I i).mul (helper_weight_smooth I)
  have e : (fun K x => B I i x * ω I K x) = C I f := by
    funext K x
    simp only [exercise_10_23,helper_radial_contraction,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [f] <;> ring
  rw [e]
  suffices t : definition_10_13 (E I) (ω (J I i)) (d (C I f)) from
    ⟨⟨o,_,helper_contraction_regular c I,t⟩,t⟩
  apply helper_value_eq
  intro x h W
  have b := ((helper_factor_regular I i).contDiffAt (o.mem_nhds h)).differentiableAt one_ne_zero
  have r := ((helper_weight_smooth I).contDiffAt (o.mem_nhds h)).differentiableAt one_ne_zero
  have g (y : R n) : fderiv ℝ f x y =
      B I i x * fderiv ℝ (w I) x y + w I x * fderiv ℝ (B I i) x y := by
    have t := b.hasFDerivAt.mul r.hasFDerivAt
    change HasFDerivAt f _ x at t
    rw [t.fderiv]; rfl
  have z : fderiv ℝ f x x + ((k:ℝ)+1)*f x = 0 := by
    rw [g,exercise_10_23_euler h,helper_weight_partial h,
      show (∑ j, x (I j)*x (I j)) = P I x by simp [exercise_10_23_square,sq],
      div_mul_cancel₀ _ (show 0 < P I x from h).ne']
    unfold f; ring
  unfold exercise_10_23
  rw [helper_contraction_value,helper_contraction_d ((c.contDiffAt (o.mem_nhds h)).differentiableAt one_ne_zero),
    z,zero_mul,zero_sub,Finset.sum_eq_single i]
  · rw [g,helper_weight_absent h a,mul_zero,zero_add,mul_comm (w I x),exercise_10_23_last h a,
      helper_snoc_minor,pow_succ (-1:ℝ) (k+1)]
    ring
  · intro j _ hj
    by_cases l : j ∈ Set.range I
    · obtain ⟨s,rfl⟩ := l
      apply mul_eq_zero_of_right
      apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero s)
      funext l; simp
    rw [g,helper_weight_absent h l,helper_factor_absent h i l hj.symm]; ring
  simp
noncomputable abbrev RadialAngularPrimitive := @exercise_10_23_b

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
