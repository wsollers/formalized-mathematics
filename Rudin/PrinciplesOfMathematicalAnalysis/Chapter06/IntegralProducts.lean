import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.IntegralAlgebra

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_add_integrators (W : ℝ → ℝ → ℝ) (P : List ℝ) (α β : ℝ → ℝ) (a b : ℝ) :
    CellSum P (fun x y => W x y*((α y+β y)-(α x+β x))) a b =
      CellSum P (fun x y => W x y*(α y-α x)) a b +
      CellSum P (fun x y => W x y*(β y-β x)) a b := by
  rw [← helper_add_sum]
  congr 2
  funext x y
  ring
noncomputable abbrev AddIntegratorSums := @helper_add_integrators

theorem theorem_6_12_e (H : RSIntegrable f α a b) (K : RSIntegrable f β a b) :
    RSIntegrable f (fun t => α t + β t) a b ∧ RSIntegral f (fun t => α t + β t) a b =
      RSIntegral f α a b + RSIntegral f β a b := by
  apply helper_bracket H.1 (fun _ hx _ hy l => add_le_add (H.2.1 hx hy l) (K.2.1 hx hy l)) H.2.2.1
  intro ε he
  obtain ⟨P,⟨u,l⟩,v,k⟩ := helper_pair H K (half_pos he)
  refine ⟨P,?_⟩
  unfold UpperSum LowerSum definition_6_2_lower definition_6_2_upper at *
  rw [helper_add_integrators,helper_add_integrators]
  constructor <;> linarith
noncomputable abbrev AdditionOfIntegrators := @theorem_6_12_e

theorem helper_scale_integrator (W : ℝ → ℝ → ℝ) (P : List ℝ) (α : ℝ → ℝ) (c a b : ℝ) :
    CellSum P (fun x y => W x y*(c*α y-c*α x)) a b =
      c*CellSum P (fun x y => W x y*(α y-α x)) a b := by
  rw [← helper_scale_sum]
  congr 2
  funext x y
  ring
noncomputable abbrev ScaleIntegratorSums := @helper_scale_integrator

theorem theorem_6_12_positive (H : RSIntegrable f α a b) (hc : 0 ≤ c) :
    RSIntegrable f (fun t => c*α t) a b ∧ RSIntegral f (fun t => c*α t) a b =
      c*RSIntegral f α a b := by
  apply helper_bracket H.1 (fun _ hx _ hy l => mul_le_mul_of_nonneg_left (H.2.1 hx hy l) hc) H.2.2.1
  intro ε he
  obtain ⟨η,hη,T⟩ := helper_budget c he
  obtain ⟨P,u,l⟩ := helper_approx H hη
  refine ⟨P,?_⟩
  unfold UpperSum LowerSum definition_6_2_lower definition_6_2_upper at *
  rw [helper_scale_integrator,helper_scale_integrator]
  constructor <;> nlinarith
noncomputable abbrev NonnegativeScalingOfIntegrator := @theorem_6_12_positive

theorem helper_sub_integral (H : RSIntegrable f α a b) (K : RSIntegrable g α a b) :
    RSIntegrable (fun t => f t-g t) α a b ∧
    RSIntegral (fun t => f t-g t) α a b = RSIntegral f α a b-RSIntegral g α a b := by
  have J := theorem_6_12_scale K (-1)
  have A := theorem_6_12 H J.1
  rw [J.2] at A
  simpa [sub_eq_add_neg] using A
noncomputable abbrev SubtractIntegrals := @helper_sub_integral

theorem theorem_6_13 (H : RSIntegrable f α a b) (K : RSIntegrable g α a b) :
    RSIntegrable (fun t => f t*g t) α a b := by
  have C : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
  have U := helper_continuous_transform (theorem_6_12 H K).1 C
  have V := helper_continuous_transform (helper_sub_integral H K).1 C
  have L := (theorem_6_12_scale (helper_sub_integral U V).1 (1/4)).1
  convert! L using 1
  funext t
  simp only [Function.comp_apply]
  ring
noncomputable abbrev IntegrabilityOfProducts := @theorem_6_13

theorem theorem_6_13_abs (H : RSIntegrable f α a b) :
    RSIntegrable (fun t => |f t|) α a b ∧ |RSIntegral f α a b| ≤ RSIntegral (fun t => |f t|) α a b := by
  have K : RSIntegrable (fun t => |f t|) α a b := helper_continuous_transform H continuous_abs
  have L := theorem_6_12_scale H (-1)
  have J := theorem_6_12_b L.1 K (fun t _ => by simpa using neg_le_abs (f t))
  rw [L.2,neg_one_mul] at J
  exact ⟨K,abs_le'.mpr ⟨theorem_6_12_b H K (fun t _ => le_abs_self _),J⟩⟩
noncomputable abbrev AbsoluteIntegralInequality := @theorem_6_13_abs

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
