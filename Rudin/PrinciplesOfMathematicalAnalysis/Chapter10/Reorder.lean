import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.OrientedMinor
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Barycentric
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Variables
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BasicForms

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

local notation "P" => helper_reparam
local notation "B" => helper_weights
variable (σ : Equiv.Perm (Fin (k+1)))

theorem helper_reparam_bijective : BijOn (P σ) (Q k) (Q k) := by
  have b (s : Equiv.Perm (Fin (k+1))) : MapsTo (P s) (Q k) (Q k) := by
    intro x h
    rw [helper_weights_nonneg,helper_reparam_weights]
    exact fun i => (helper_weights_nonneg _).mp h _
  have e (s : Equiv.Perm (Fin (k+1))) (x : R k) : P s.symm (P s x) = x := by
    have w : B (P s.symm (P s x)) = B x := by
      rw [helper_reparam_weights,helper_reparam_weights]
      simp [Function.comp_def]
    funext i
    simpa [helper_weights] using congrFun w i.succ
  exact ⟨b σ,(show LeftInverse (P σ.symm) (P σ) from e σ).injective.injOn,
    fun x hx => ⟨P σ.symm x,b σ.symm hx,e σ.symm x⟩⟩
noncomputable abbrev SimplexPermutationBijection := @helper_reparam_bijective

theorem definition_10_26_orientation :
    definition_10_14_sign σ = (σ.sign : ℤ) ∧ (σ.sign = 1 ∨ σ.sign = -1) := by
  refine ⟨?_,Int.units_eq_one_or _⟩
  have a := Chapter09.helper_sign_perm (fun i : Fin (k+1) => (i.val : ℤ)) σ
  change definition_10_14_sign σ = _ * definition_10_14_sign (id : Fin (k+1) → Fin (k+1)) at a
  rwa [definition_10_14_positive _ strictMono_id,mul_one] at a
noncomputable abbrev OrientationSign := @definition_10_26_orientation

theorem definition_10_26_positive (x : R k) :
    (fderiv ℝ (S (helper_vertices k)) x).det = 1 := by
  rw [definition_10_26_identity,fderiv_id]
  exact LinearMap.det_id
noncomputable abbrev PositiveStandardSimplex := @definition_10_26_positive

theorem helper_reparam_det (x : R k) :
    (fderiv ℝ (P σ) x).det = ((σ.sign : ℤ) : ℝ) := by
  have h := theorem_10_27_reorder (helper_vertices k) σ id x x
  change (fderiv ℝ (P σ) x).det = _ * (fderiv ℝ (S (helper_vertices k)) x).det at h
  rwa [definition_10_26_positive,mul_one] at h
noncomputable abbrev SimplexPermutationDeterminant := @helper_reparam_det

theorem theorem_10_27_substitution (g : (R k) → ℝ) :
    (∫ x in Q k, g (P σ x)) = ∫ x in Q k, g x := by
  have c : ContDiff ℝ 1 (P σ) := by
    unfold helper_reparam definition_10_26_simplex
    fun_prop
  have a := helper_reparam_bijective σ
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (example_10_4_compact (n := k)).measurableSet
    (f := P σ) (f' := fderiv ℝ (P σ))
    (fun x _ => (c.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) a.injOn g
  rw [a.image_eq] at h
  rcases Int.units_eq_one_or σ.sign with b|b <;>
    simpa [helper_reparam_det,b] using h.symm
noncomputable abbrev ReorderedIntegralSubstitution := @theorem_10_27_substitution

theorem theorem_10_27 (p : Fin (k+1) → R n) (A : (Fin k → Fin n) → (R n) → ℝ) :
    F A (Q k) (S (p ∘ σ)) = (σ.sign : ℤ) * F A (Q k) (S p) := by
  unfold definition_10_11_integral
  rw [← theorem_10_27_substitution σ (fun y => ∑ I, A I (S p y) * J I (S p) y),← integral_const_mul]
  congr 1
  funext x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [theorem_10_27_reorder p σ I x (P σ x),theorem_10_27_reparam]
  simp [mul_left_comm]
noncomputable abbrev OrientedSimplexIntegral := @theorem_10_27

theorem definition_10_26_independent (p : Fin (k+1) → R k)
    (h : LinearIndependent ℝ (fun i : Fin k => p i.succ - p 0)) (x : R k) :
    Bijective (fderiv ℝ (S p) x) ∧ (fderiv ℝ (S p) x).det ≠ 0 := by
  let L := (Fintype.linearCombination ℝ (fun i : Fin k => p i.succ - p 0)).toContinuousLinearMap
  have a : S p = fun y => p 0 + L y := by
    funext y; simp [L,definition_10_26_simplex,Fintype.linearCombination_apply]
  rw [a,(L.hasFDerivAt.const_add _).fderiv]
  have j : Injective L.toLinearMap := h.fintypeLinearCombination_injective
  exact ⟨⟨j,LinearMap.injective_iff_surjective.mp j⟩,fun z =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.mp z (LinearMap.ker_eq_bot.mpr j)⟩
noncomputable abbrev IndependentSimplexJacobian := @definition_10_26_independent

def definition_10_26_zero (p : R n) (s : ℤˣ) (f : (R n) → ℝ) :=
  ((s : ℤ) : ℝ) * f p
noncomputable abbrev SignedPointIntegral := @definition_10_26_zero

theorem theorem_10_27_zero (p : R n) (s t : ℤˣ) (f : (R n) → ℝ) :
    definition_10_26_zero p (s*t) f = (s : ℤ) * definition_10_26_zero p t f := by
  simp [definition_10_26_zero,mul_assoc]
noncomputable abbrev SignedPointOrientation := @theorem_10_27_zero

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
