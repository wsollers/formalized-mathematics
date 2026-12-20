import Lebl.BasicAnalysis2.Chapter08.Matrices
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Asymptotics
open scoped Topology RealInnerProductSpace
variable {n m l : ℕ} {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev p035_l08 := @hasDerivAt_iff_tendsto_slope_zero
abbrev ScalarIncrementLimit := @p035_l08 -- 35:8-54 The ordinary derivative uses a scalar punctured increment.

theorem definition_8_3_1 {f : V → W} {p : V} {A : V →L[ℝ] W} :
    HasFDerivAt f A p ↔ Tendsto (fun h => ‖f (p+h)-f p-A h‖/‖h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto,← map_add_left_nhds_zero p,tendsto_map'_iff]
  simp [Function.comp_def,div_eq_inv_mul]
abbrev TotalDerivativeLimit := @definition_8_3_1 -- 35:55-79 Approximate by one continuous linear map with error negligible against the entire increment.

theorem proposition_8_3_2 {f : V → W} {p : V} {A B : V →L[ℝ] W}
    (h : HasFDerivAt f A p) (k : HasFDerivAt f B p) : A = B := h.unique k
abbrev UniqueTotalDerivative := @proposition_8_3_2 -- 35:80-36:75 Two valid linear approximations at an interior point agree.

theorem example_8_3_3 (A : V →L[ℝ] W) (x : V) : HasFDerivAt A A x := A.hasFDerivAt
abbrev LinearDerivative := @example_8_3_3 -- 36:76-92 A continuous linear map is its own derivative everywhere.

def quadraticPair (z : E 2) := plane (1+z 0+2*z 1+z 0^2) (2*z 0+3*z 1+z 0*z 1)
theorem example_8_3_4 : HasFDerivAt quadraticPair (op !![1,2;2,3]) 0 := by
  rw [definition_8_3_1]
  have e (h : E 2) : quadraticPair (0+h) - quadraticPair 0 - op !![1,2;2,3] h = h 0 • h := by
    ext i; fin_cases i <;> simp [quadraticPair,plane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring
  have k : Tendsto (fun h : E 2 => ‖h 0‖) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun h : E 2 => ‖h 0‖) by fun_prop).tendsto 0
  apply k.congr'
  exact Eventually.of_forall fun h => by
    dsimp only
    rw [e,norm_smul]
    by_cases hh : h = 0
    · simp [hh]
    · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hh)]
abbrev QuadraticPairAtZero := example_8_3_4 -- 36:93-37:53 Direct calculation leaves the first coordinate times the increment.

theorem proposition_8_3_5 {f : V → W} {p : V} (h : DifferentiableAt ℝ f p) :
    ContinuousAt f p := h.continuousAt
abbrev TotalImpliesContinuous := @proposition_8_3_5 -- 37:54-63 Total differentiability implies continuity.
theorem proposition_8_3_6 {f g : V → W} {p : V} {A B : V →L[ℝ] W}
    (h : HasFDerivAt f A p) (k : HasFDerivAt g B p) (a : ℝ) :
    HasFDerivAt (f+g) (A+B) p ∧ HasFDerivAt (a • f) (a • A) p := ⟨h.add k,h.const_smul a⟩
abbrev DerivativeLinearity := @proposition_8_3_6 -- 37:64-111 Addition and constant scaling commute with differentiation.
theorem theorem_8_3_7 {f : V → W} {g : W → Z} {p : V} {A : V →L[ℝ] W} {B : W →L[ℝ] Z}
    (h : HasFDerivAt f A p) (k : HasFDerivAt g B (f p)) :
    HasFDerivAt (g ∘ f) (B.comp A) p := k.comp p h
abbrev ChainRule := @theorem_8_3_7 -- 38:3-121 Evaluate the outer derivative at the inner value and compose in order.

abbrev definition_8_3_8 (f : E n → W) (a : W) (x : E n) (j : Fin n) :=
  HasLineDerivAt ℝ f a x (axis j)
abbrev HasPartial := @definition_8_3_8 -- 39:7-36 Vary just one coordinate; the increment is a real scalar.

abbrev part (f : E n → W) (x : E n) (j : Fin n) := lineDeriv ℝ f x (axis j)
abbrev coord (i : Fin n) : E n →L[ℝ] ℝ := PiLp.proj _ _ i

theorem vectorDerivative {f : V → E m} {A : V →L[ℝ] E m} {p : V} :
    HasFDerivAt f A p ↔ ∀ i, HasFDerivAt (fun x => f x i) ((coord i).comp A) p := by
  rw [← hasFDerivWithinAt_univ,hasFDerivWithinAt_piLp]
  simp [coord]

theorem proposition_8_3_9 {f : E n → E m} {A : E n →L[ℝ] E m} {p : E n}
    (h : HasFDerivAt f A p) (i : Fin m) (j : Fin n) :
    HasPartial (fun x => f x i) (A (axis j) i) p j :=
  (vectorDerivative.mp h i).hasLineDerivAt _
abbrev PartialMatrixEntries := @proposition_8_3_9 -- 39:39-40:86 Each component partial exists and equals an entry of the total derivative.

theorem p040_l11 {f : E n → W} {A : E n →L[ℝ] W} {p : E n}
    (h : HasFDerivAt f A p) (v : E n) : A v = ∑ j, v j • part f p j := by
  have e (j : Fin n) : part f p j = A (axis j) := (h.hasLineDerivAt _).lineDeriv
  simp_rw [e,← map_smul,← map_sum,p012_l38]
abbrev ActionByColumns := @p040_l11 -- 40:3-37 Apply the derivative by adding the coordinate multiples of its columns.

def p040_l95 (f : E n → ℝ) (x : E n) : E n := WithLp.toLp 2 (part f x)
abbrev Gradient := @p040_l95 -- 40:95-102 The Euclidean vector of coordinate derivatives.
theorem p040_l103 {f : E n → ℝ} {p : E n} (h : DifferentiableAt ℝ f p) (v : E n) :
    fderiv ℝ f p v = ⟪Gradient f p,v⟫ := by
  rw [p040_l11 h.hasFDerivAt,p020_l18]
  simp [Gradient,p040_l95,mul_comm]
abbrev DotGradient := @p040_l103 -- 40:103-104 For a differentiable function the gradient represents its derivative.

abbrev p041_l03 := @hasDerivAt_iff_hasFDerivAt
abbrev TangentAsLinearMap := @p041_l03 -- 41:3-23 A velocity vector specifies the linear map on scalar increments.

theorem p041_l24 {f : E n → ℝ} {γ : ℝ → E n} {v : E n} {t : ℝ}
    (h : DifferentiableAt ℝ f (γ t)) (k : HasDerivAt γ v t) :
    HasDerivAt (f ∘ γ) ⟪Gradient f (γ t),v⟫ t := by
  rw [← p040_l103 h]; exact h.hasFDerivAt.comp_hasDerivAt _ k
abbrev AlongCurve := @p041_l24 -- 41:24-49 Differentiate along a curve by pairing the gradient with its velocity.

abbrev p041_l50 := @hasLineDerivAt_iff_tendsto_slope_zero
abbrev DirectionalSlope := @p041_l50 -- 41:50-79 Directional differentiation uses a two-sided real limit, specializing to partials on axes.
theorem p042_l03 {f : E n → ℝ} {p : E n} (h : DifferentiableAt ℝ f p) (v : E n) :
    HasLineDerivAt ℝ f ⟪Gradient f p,v⟫ p v := by
  rw [← p040_l103 h]; exact h.hasFDerivAt.hasLineDerivAt _
abbrev DirectionalGradient := @p042_l03 -- 42:3-16 Unit directions and general velocities obey the same derivative formula.

theorem p042_l17 {f : E n → ℝ} {p : E n} (h : DifferentiableAt ℝ f p) (e : Gradient f p ≠ 0) :
    (∀ v : E n, ‖v‖ = 1 → |lineDeriv ℝ f p v| ≤ ‖Gradient f p‖) ∧
    ∃ v : E n, ‖v‖ = 1 ∧ lineDeriv ℝ f p v = ‖Gradient f p‖ := by
  refine ⟨fun v hv => ?_,‖Gradient f p‖⁻¹ • Gradient f p,?_,?_⟩
  · rw [(p042_l03 h _).lineDeriv]
    simpa [hv] using (theorem_8_2_2 (Gradient f p) v).1
  · simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  · rw [(p042_l03 h _).lineDeriv,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr e)]
abbrev SteepestAscent := @p042_l17 -- 42:17-46 The normalized nonzero gradient realizes the maximum among unit directions.

theorem p042_l30 {f : E n → ℝ} {p : E n} (h : DifferentiableAt ℝ f p)
    {v : E n} (hv : ‖v‖ = 1) (a : ℝ) (e : v = a • Gradient f p) :
    |lineDeriv ℝ f p v| = ‖Gradient f p‖ := by
  have k := (theorem_8_2_2 (Gradient f p) v).2.mpr ⟨a,.inr e⟩
  rw [(p042_l03 h _).lineDeriv,k,hv,mul_one]
abbrev ParallelDirectionEquality := @p042_l30 -- 42:30-45 Both signs of the parallel unit direction attain the bound in absolute value.

def definition_8_3_10 (f : E n → E n) (x : E n) := (fderiv ℝ f x).det
abbrev Jacobian := @definition_8_3_10 -- 42:49-60 The signed determinant, not the full matrix, is the scalar Jacobian.
theorem p042_l61 (f : ℝ → ℝ) (x : ℝ) (h : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).det = deriv f x := by
  have e : (fderiv ℝ f x).toLinearMap = deriv f x • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    apply LinearMap.ext; intro t
    rw [h.hasDerivAt.hasFDerivAt.fderiv]
    change t * deriv f x = deriv f x * t
    exact mul_comm _ _
  change (fderiv ℝ f x).toLinearMap.det = _
  rw [e,LinearMap.det_smul,LinearMap.det_id]; simp
abbrev ScalarJacobian := p042_l61 -- 42:61-62 In one dimension the signed determinant is the ordinary derivative.

theorem p042_l62 {f g : E n → E n} {p : E n}
    (h : DifferentiableAt ℝ f p) (k : DifferentiableAt ℝ g (f p)) :
    Jacobian (g ∘ f) p = Jacobian g (f p) * Jacobian f p := by
  unfold Jacobian definition_8_3_10
  rw [fderiv_comp p k h]
  exact map_mul (LinearMap.det : Module.End ℝ (E n) →* ℝ) _ _
abbrev JacobianChain := @p042_l62 -- 42:61-65 The two signed factors multiply in the chain rule.

theorem p042_l67 {f : E n → E n} {p : E n} (A : E n ≃L[ℝ] E n)
    (h : HasFDerivAt f A.toContinuousLinearMap p) (b : Module.Basis (Fin n) ℝ (E n))
    (s : Set (E n)) :
    MeasureTheory.volume (A '' s) = ENNReal.ofReal |Jacobian f p| * MeasureTheory.volume s ∧
    ((b.map A.toLinearEquiv).orientation = -b.orientation ↔ Jacobian f p < 0) := by
  unfold Jacobian definition_8_3_10
  rw [h.fderiv]
  exact ⟨p028_l19 A.toLinearEquiv.toLinearMap s,(p028_l32 b A.toLinearEquiv).2⟩
abbrev TangentVolumeAndOrientation := @p042_l67 -- 42:66-68 The nonsingular linearization scales volume by the absolute Jacobian and reverses orientation exactly for negative sign.

theorem p042_l74 {f : E n → E m} {p : E n} (h : DifferentiableAt ℝ f p) :
    op (Matrix.of fun i j => part (fun z => f z i) p j) = fderiv ℝ f p := by
  ext v i
  rw [p025_l44]
  simpa only [Matrix.of_apply,smul_eq_mul,mul_comm] using!
    (p040_l11 (vectorDerivative.mp h.hasFDerivAt i) v).symm
abbrev JacobianMatrix := @p042_l74 -- 42:73-75 The rectangular table of coordinate partials represents the total derivative when it exists.

theorem exercise_8_3_1 {γ α : ℝ → E n} {F : E n → ℝ} {v : E n}
    (hγ : HasDerivAt γ v 0) (hα : HasDerivAt α v 0) (e : γ 0 = α 0)
    (h : DifferentiableAt ℝ F (α 0)) : deriv (F ∘ γ) 0 = deriv (F ∘ α) 0 := by
  rw [(p041_l24 (e.symm ▸ h) hγ).deriv,(p041_l24 h hα).deriv,e]
abbrev CommonTangent := @exercise_8_3_1 -- 43:5-21 Matching point and tangent imply matching scalar derivatives.

theorem exercise_8_3_2 : ¬DifferentiableAt ℝ (fun z : E 2 => Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) 0 := by
  simpa only [p020_l27,Fin.sum_univ_two] using (not_differentiableAt_norm_zero (E := E 2))
abbrev ConeTip := exercise_8_3_2 -- 43:22-32 Euclidean distance to zero has no total derivative there.

end Lebl.BasicAnalysis2.Chapter08
