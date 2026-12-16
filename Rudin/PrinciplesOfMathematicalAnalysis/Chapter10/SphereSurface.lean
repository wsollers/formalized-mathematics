import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Spherical
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Forms

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

open Real
def example_10_32 (x : R 2) : R 3 :=
  ![sin (x 0)*cos (x 1),sin (x 0)*sin (x 1),cos (x 0)]
noncomputable abbrev SphereSurface := @example_10_32

local notation "Z" => example_10_32
local notation "D" => Icc (0 : R 2) ![π,2*π]

theorem example_10_32_range : Z '' D = {x : R 3 | ∑ i, (x i)^2 = 1} := by
  have aux (x : R 2) : Z x = example_10_12_c ![1,x 0,x 1] := by
    simp [example_10_32,example_10_12_c]
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩
    rw [aux,mem_setOf_eq,helper_spherical_length]
    simp
  intro h
  have h1 : ∑ i, (x i)^2 = 1 := h
  obtain ⟨u,m,rfl⟩ := example_10_12_ball.symm.subset (show x ∈ {x : R 3 | ∑ i, (x i)^2 ≤ 1}
    from h1.le)
  rw [helper_spherical_length] at h1
  have a : u 0 = 1 := by nlinarith [show 0 ≤ u 0 from m.1 0]
  refine ⟨![u 1,u 2],?_,?_⟩
  · constructor <;> intro i <;> fin_cases i
    · exact m.1 1
    · exact m.1 2
    · exact m.2 1
    · exact m.2 2
  simp [example_10_32,example_10_12_c,a]
noncomputable abbrev SphereImage := @example_10_32_range

theorem example_10_32_surface : definition_10_10 D univ Z := by
  refine ⟨isOpen_univ,isCompact_Icc,mapsTo_univ _ _,univ,Z,isOpen_univ,
    subset_univ _,?_,fun _ _ => rfl⟩
  apply ContDiff.contDiffOn
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [example_10_32] <;> fun_prop
noncomputable abbrev SphereParametrization := @example_10_32_surface

theorem example_10_32_edges (u v : ℝ) :
    Z ![u,0] = ![sin u,0,cos u] ∧ Z ![π,v] = ![0,0,-1] ∧
    Z ![π-u,2*π] = ![sin u,0,-cos u] ∧ Z ![0,2*π-v] = ![0,0,1] := by
  simp [example_10_32]
noncomputable abbrev SphereRectangleEdges := @example_10_32_edges

def helper_curve_value (A : (Fin 1 → Fin n) → (R n) → ℝ) (b : ℝ) (γ : ℝ → R n) :=
  F A ((fun u : R 1 => u 0) ⁻¹' Icc 0 b) (fun u => γ (u 0))
noncomputable abbrev LineIntegralFromZero := @helper_curve_value

theorem example_10_32_constant (A : (Fin 1 → Fin n) → (R n) → ℝ)
    (b : ℝ) (h : 0 ≤ b) (x : R n) :
    helper_curve_value A b (fun _ => x) = 0 := by
  unfold helper_curve_value
  rw [definition_10_11_line (γ := fun _ => x) _ h (fun _ _ _ => differentiableAt_const _)]
  simp
noncomputable abbrev ConstantEdgeIntegral := @example_10_32_constant

theorem example_10_32_reverse (A : (Fin 1 → Fin n) → (R n) → ℝ)
    (b : ℝ) (h : 0 ≤ b) (γ : ℝ → R n) (c : Differentiable ℝ γ) :
    helper_curve_value A b (fun t => γ (b-t)) = -helper_curve_value A b γ := by
  have g (t) (i) := differentiableAt_pi.mp (c t) i
  have f (t) (i) : HasDerivAt (fun u => γ (b-u) i)
      (-deriv (fun v => γ v i) (b-t)) t := by
    simpa [Function.comp_def] using
      (g (b-t) i).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub b)
  unfold helper_curve_value
  rw [definition_10_11_line _ h (fun t _ i => (f t i).differentiableAt),
    definition_10_11_line _ h (fun t _ i => g t i)]
  simp_rw [fun t i => (f t i).deriv,mul_neg,Finset.sum_neg_distrib,intervalIntegral.integral_neg]
  congr 1
  simpa using intervalIntegral.integral_comp_sub_left
    (a := 0) (b := b) (fun u => ∑ i, A (fun _ => i) (γ u) * deriv (fun v => γ v i) u) b
noncomputable abbrev ReverseMeridianIntegral := @example_10_32_reverse

theorem example_10_32_boundary (A : (Fin 1 → Fin 3) → (R 3) → ℝ) :
    helper_curve_value A π (fun u => Z ![u,0]) +
    helper_curve_value A (2*π) (fun v => Z ![π,v]) +
    helper_curve_value A π (fun u => Z ![π-u,2*π]) +
    helper_curve_value A (2*π) (fun v => Z ![0,2*π-v]) = 0 := by
  let γ : ℝ → R 3 := fun u => ![sin u,0,cos u]
  have c : Differentiable ℝ γ := by
    intro x
    apply differentiableAt_pi.mpr
    intro i; fin_cases i <;> simp [γ] <;> fun_prop
  have h (u) : Z ![π-u,2*π] = γ (π-u) := by simp [γ,example_10_32]
  simp_rw [h,fun t => (example_10_32_edges t 0).1,fun t => (example_10_32_edges 0 t).2.1,
    fun t => (example_10_32_edges 0 t).2.2.2]
  rw [example_10_32_constant _ _ (by positivity),example_10_32_constant _ _ (by positivity),
    example_10_32_reverse _ _ pi_pos.le γ c]
  simp [γ]
noncomputable abbrev SphereBoundaryVanishes := @example_10_32_boundary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
