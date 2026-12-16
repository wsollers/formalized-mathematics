import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Directions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
variable {k n : ℕ} {E : Set (R n)}
variable {A : (Fin k → Fin n) → (R n) → ℝ}


local notation "M" => helper_minor
local notation "valf" => helper_value
local notation "U" => Icc (0:ℝ) 1
variable {a : R n} {f : (R n) → ℝ}


variable {B : (Fin (k+1) → Fin n) → (R n) → ℝ}

def helper_interior_product (a : R n) (B : (Fin (k+1) → Fin n) → (R n) → ℝ)
    (J : Fin k → Fin n) (x : R n) :=
  ∑ I, ∑ i : Fin (k+1), if I ∘ i.succAbove = J then
    (-1:ℝ)^i.val * (x-a) (I i) * B I x else 0
noncomputable abbrev RadialContraction := @helper_interior_product
local notation "ι" => helper_interior_product

theorem helper_contraction_smooth (a : R n) (o : IsOpen E)
    (c : ∀ I, ContDiffOn ℝ 1 (B I) E) (J) :
    ContDiffOn ℝ 1 (ι a B J) E := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  unfold helper_interior_product
  apply ContDiffAt.sum
  intro I _
  apply ContDiffAt.sum
  intro i _
  split
  · exact ContDiffAt.mul (by fun_prop) ((c I).contDiffAt (o.mem_nhds hx))
  exact contDiffAt_const
noncomputable abbrev SmoothContraction := @helper_contraction_smooth

theorem helper_contraction_eval (a x : R n) (W : Fin k → R n) :
    valf (ι a B) x W = valf B x (Fin.cons (x-a) W) := by
  simp only [helper_value,helper_interior_product,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_comm,helper_minor_column,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring
noncomputable abbrev EvaluateContraction := @helper_contraction_eval

def helper_minor_linear (I : Fin (k+1) → Fin n) (W : Fin k → R n) : (R n) →L[ℝ] ℝ :=
  ∑ i, ((-1:ℝ)^i.val * M (I ∘ i.succAbove) W) •
    (ContinuousLinearMap.proj (I i) : (R n) →L[ℝ] ℝ)
noncomputable abbrev FirstColumnFunctional := @helper_minor_linear

theorem helper_minor_linear_apply (I : Fin (k+1) → Fin n) (W : Fin k → R n) (w : R n) :
    helper_minor_linear I W w = M I (Fin.cons w W) := by
  simp only [helper_minor_linear,sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.proj_apply,helper_minor_column]
  exact Finset.sum_congr rfl fun i _ => by ring
noncomputable abbrev FirstColumnLinear := @helper_minor_linear_apply

theorem helper_contraction_derivative (a : R n) (o : IsOpen E)
    (c : ∀ I, ContDiffOn ℝ 1 (B I) E) {x : R n} (hx : x ∈ E)
    (W : Fin k → R n) (w : R n) :
    (∑ I, fderiv ℝ (ι a B I) x w * M I W) =
      (∑ I, fderiv ℝ (B I) x w * M I (Fin.cons (x-a) W)) +
        ∑ I, B I x * M I (Fin.cons w W) := by
  have p (I) := (((helper_contraction_smooth a o c I).contDiffAt (o.mem_nhds hx)).differentiableAt
    one_ne_zero).hasFDerivAt.mul_const (M I W)
  have q (I) := (((c I).contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.mul
    (((helper_minor_linear I W).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const a))
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => p i)).fderiv
  have l := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => q i)).fderiv
  have e : (fun y => ∑ I, ι a B I y * M I W) =
      fun y => ∑ I, B I y * helper_minor_linear I W (y-a) := by
    funext y
    simp only [helper_minor_linear_apply]
    exact helper_contraction_eval a y W
  rw [e] at h
  have u := DFunLike.congr_fun (h.symm.trans l) w
  simpa [helper_minor_linear_apply,Finset.sum_add_distrib,mul_comm,add_comm] using u
noncomputable abbrev DifferentiateContraction := @helper_contraction_derivative

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
