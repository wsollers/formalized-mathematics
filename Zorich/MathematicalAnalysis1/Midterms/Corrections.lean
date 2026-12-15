import Zorich.MathematicalAnalysis1.Chapter08.Graph
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Filter Topology Asymptotics NormedSpace Chapter07 Chapter08
open scoped Matrix.Norms.Operator RealInnerProductSpace

-- 569:43-44 Displacement is elapsed time times instantaneous velocity, to first order.
theorem midterm_4_1_motion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → E} {t : ℝ} {v : E} (d : HasDerivAt r v t) :
    (fun h => r (t+h)-r t-h • v) =o[𝓝 0] (fun h : ℝ => h) :=
  hasDerivAt_iff_isLittleO_nhds_zero.mp d
abbrev DisplacementCorrection := @midterm_4_1_motion

-- 569:44-45 The pendulum acceleration −g sin θ / l has linear term −g θ / l.
theorem midterm_4_1_pendulum (g l : ℝ) (hl : 0 < l) :
    (fun θ => -g*Real.sin θ/l+g*θ/l) =o[𝓝 0] (fun θ : ℝ => θ) := by
  have h := midterm_4_1_motion (((Real.hasDerivAt_sin 0).const_mul (-g)).div_const l)
  refine h.congr_left (fun θ => ?_)
  simp only [zero_add,Real.sin_zero,Real.cos_zero,smul_eq_mul]; ring
abbrev SmallPendulumCorrection := @midterm_4_1_pendulum

variable {n : ℕ}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

-- 569:46-48 Recenter ∑Xᵏ/k! at A and take its one-slot coefficient, retaining all insertion positions.
theorem midterm_4_1_exp (A : Mat n) : HasFDerivAt NormedSpace.exp
    (continuousMultilinearCurryFin1 ℝ (Mat n) (Mat n) ((expSeries ℝ (Mat n)).changeOrigin A 1)) A := by
  have h := hasFPowerSeriesOnBall_exp_of_radius_pos (expSeries_radius_pos ℝ (Mat n))
  have k := h.changeOrigin (y := A) (by rw [expSeries_radius_eq_top]; simp)
  convert! k.hasFPowerSeriesAt.hasFDerivAt using 1 <;> simp
abbrev NoncommutativeExponentialCorrection := @midterm_4_1_exp

-- 569:46-48 The linear correction to the inverse is H ↦ −A⁻¹HA⁻¹.
theorem midterm_4_1_inverse (A : (Mat n)ˣ) :
    HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Mat n) ↑A⁻¹ ↑A⁻¹) (A:Mat n) :=
  hasFDerivAt_ringInverse A
abbrev InverseMatrixCorrection := @midterm_4_1_inverse

private def entry (i j : Fin n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (⟨⟨fun A : Mat n => A i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩ : Mat n →ₗ[ℝ] ℝ)

private lemma deletedProduct (σ : Equiv.Perm (Fin n)) (h : σ ≠ 1) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (1:Mat n) (σ j) j) = 0 := by
  have ex : ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra! k
    apply h
    apply Equiv.ext; intro j
    change σ j = j
    by_cases e : j = i
    · subst j
      by_contra a
      exact a (σ.injective (k _ a))
    exact k _ e
  obtain ⟨j,ne,d⟩ := ex
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    (Matrix.one_apply_ne d)

-- 569:46-48 At the identity only the identity permutation contributes, giving the trace.
theorem midterm_4_1_det : HasFDerivAt Matrix.det (∑ i, entry (n := n) i i) (1:Mat n) ∧
    ∀ H : Mat n, (∑ i, entry i i) H = H.trace := by
  refine ⟨?_,fun H => by simp [ContinuousLinearMap.sum_apply,Matrix.trace,entry]⟩
  let s := fun σ : Equiv.Perm (Fin n) => ((Equiv.Perm.sign σ : ℤ):ℝ)
  have d (σ : Equiv.Perm (Fin n)) :=
    (HasFDerivAt.finsetProd (u := Finset.univ)
      (fun i _ => (entry (σ i) i).hasFDerivAt (x := (1:Mat n)))).const_mul (s σ)
  have t := HasFDerivAt.fun_sum (u := Finset.univ) (fun σ _ => d σ)
  convert! t using 1
  · funext A; exact Matrix.det_apply' A
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [s,show ∀ i, entry (n := n) i i 1 = 1 from fun i => Matrix.one_apply_eq i]
    rfl
  · intro σ _ h
    have e (i : Fin n) : (∏ j ∈ Finset.univ.erase i, entry (σ j) j 1) = 0 :=
      deletedProduct σ h i
    simp [e]
  · simp
abbrev IdentityDeterminantCorrection := @midterm_4_1_det

-- 569:46-48 The omitted product of the increments is quadratic.
theorem midterm_4_1_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    (fun h : E × E => ⟪a+h.1,b+h.2⟫-⟪a,b⟫-(⟪h.1,b⟫+⟪a,h.2⟫)) =o[𝓝 0] (fun h => h) := by
  have k := (hasFDerivAt_fst (𝕜 := ℝ) (p := (a,b))).inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := (a,b)))
  refine (hasFDerivAt_iff_isLittleO_nhds_zero.mp k).congr_left (fun h => ?_)
  simp [fderivInnerCLM,add_comm]
abbrev TwoVectorCorrection := @midterm_4_1_inner

-- 570:4-9 The exact relative error differs from the absolute linear prediction by o(‖h‖).
theorem midterm_4_2_a (f : Point 3 → ℝ) (x : Point 3) (k : f x ≠ 0)
    (d : DifferentiableAt ℝ f x) :
    (fun h => |f (x+h)-f x|/|f x| - |∑ i, partialAt f i x*h i|/|f x|) =o[𝓝 0]
      (fun h : Point 3 => h) := by
  have p := (proposition_8_2_2 (s := Set.univ) univ_mem d.hasFDerivAt.hasFDerivWithinAt).2
  have e := (hasFDerivAt_iff_isLittleO_nhds_zero.mp d.hasFDerivAt).const_mul_left |f x|⁻¹
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [e.def hc] with h hh
  apply le_trans _ hh
  rw [← sub_div,Real.norm_eq_abs,abs_div,abs_abs,norm_mul,Real.norm_eq_abs,abs_inv,abs_abs,
    ← div_eq_inv_mul,Real.norm_eq_abs,p]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) (abs_pos.mpr k).le
abbrev AbsoluteRelativeCorrection := @midterm_4_2_a

-- 570:10-12 Three one-percent errors: first-order bound 3%, sharp exact bound 3.0301%.
theorem midterm_4_2_b :
    (∀ x y z : ℝ, |x| ≤ 0.05 → |y| ≤ 0.04 → |z| ≤ 0.03 →
      |x/5+y/4+z/3| ≤ 0.03 ∧ |(5+x)*(4+y)*(3+z)-60|/60 ≤ 0.030301) ∧
    |(5+(0.05:ℝ))*(4+0.04)*(3+0.03)-60|/60 = 0.030301 := by
  refine ⟨?_,by norm_num⟩
  intro x y z hx hy hz
  rw [abs_le] at hx hy hz
  have px : 0 ≤ 5+x := by linarith
  have py : 0 ≤ 4+y := by linarith
  have l : (4.95:ℝ)*3.96*2.97 ≤ (5+x)*(4+y)*(3+z) := by gcongr <;> first | positivity | linarith
  have u : (5+x)*(4+y)*(3+z) ≤ (5.05:ℝ)*4.04*3.03 := by gcongr <;> first | positivity | linarith
  rw [abs_le,div_le_iff₀ (by norm_num),abs_le]
  constructor <;> constructor <;> linarith
abbrev SharpRoomError := @midterm_4_2_b

-- 570:13-14 Projection ignores a nonzero error in its kernel.
theorem midterm_4_2_c : ∃ (L : ℝ × ℝ →L[ℝ] ℝ) (x h : ℝ × ℝ),
    L x ≠ 0 ∧ x ≠ 0 ∧ |L (x+h)-L x|/|L x| ≠ ‖h‖/‖x‖ := by
  refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,(1,0),(0,1),?_⟩
  norm_num [Prod.norm_def]
abbrev ProjectionRelativeError := @midterm_4_2_c

-- 570:15-16 The differential on increments is precisely the original linear map.
theorem midterm_4_2_d (L : Point n →ₗ[ℝ] ℝ) (x : Point n) :
    fderiv ℝ L x = L.toContinuousLinearMap := L.toContinuousLinearMap.hasFDerivAt.fderiv
abbrev DifferentialOfLinearFunction := @midterm_4_2_d

-- 570:17-17 As an operator-valued function the derivative is constant; even scalar identity fails at zero.
theorem midterm_4_2_e (L : Point n →ₗ[ℝ] ℝ) :
    fderiv ℝ L = (fun _ => L.toContinuousLinearMap) ∧ deriv (id : ℝ → ℝ) ≠ id := by
  exact ⟨funext (midterm_4_2_d L),fun e => by simpa using congrFun e 0⟩
abbrev ConstantOperatorDerivative := @midterm_4_2_e

end
end Zorich.MathematicalAnalysis1.Midterms
