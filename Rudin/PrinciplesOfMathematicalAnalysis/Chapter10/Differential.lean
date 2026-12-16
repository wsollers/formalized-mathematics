import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.LineForms
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Ellipse
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

local notation "e" i:max => (Pi.single i (1 : ℝ))
variable {f : (R n) → ℝ} {γ : ℝ → R n}

def definition_10_18_df (f : (R n) → ℝ) (I : Fin 1 → Fin n) (x : R n) :=
  fderiv ℝ f x (e (I 0))
noncomputable abbrev FunctionDifferential := @definition_10_18_df

def definition_10_18 (A : (Fin k → Fin n) → (R n) → ℝ)
    (I : Fin (k+1) → Fin n) (x : R n) :=
  fderiv ℝ (A (I ∘ Fin.succ)) x (e (I 0))
noncomputable abbrev ExteriorDerivative := @definition_10_18

theorem definition_10_18_continuous (o : IsOpen E) (c : ∀ I, ContDiffOn ℝ 1 (A I) E)
    (L : Fin (k+1) → Fin n) : ContinuousOn (definition_10_18 A L) E :=
  ((c _).continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const
noncomputable abbrev ExteriorDerivativeContinuous := @definition_10_18_continuous

theorem example_10_19_chain {t : ℝ} (c : DifferentiableAt ℝ f (γ t))
    (h : DifferentiableAt ℝ γ t) :
    ∑ i, fderiv ℝ f (γ t) (e i) * deriv (fun s => γ s i) t = deriv (f ∘ γ) t := by
  have a (i : Fin n) : deriv (fun s => γ s i) t = deriv γ t i :=
    (((ContinuousLinearMap.proj i : (R n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      h.hasDerivAt)).deriv
  have b : ∑ i, deriv γ t i • e i = deriv γ t := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [(c.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv]
  conv_rhs => arg 2; rw [← b]
  simp [a,map_sum,mul_comm]
noncomputable abbrev CoordinateChainRule := @example_10_19_chain

theorem example_10_19 {b : ℝ} (hb : 0 ≤ b) (c : ∀ t ∈ Icc (0:ℝ) b, ContDiffAt ℝ 1 f (γ t))
    (h : ∀ t ∈ Icc (0:ℝ) b, ContDiffAt ℝ 1 γ t) :
    F (definition_10_18_df f) ((fun u : R 1 => u 0) ⁻¹' Icc 0 b)
      (fun u => γ (u 0)) = f (γ b) - f (γ 0) := by
  have m (t) (ht : t ∈ Icc (0:ℝ) b) := (c t ht).comp t (h t ht)
  rw [definition_10_11_line _ hb (fun t ht i =>
    (contDiffAt_pi.mp (h t ht) i).differentiableAt one_ne_zero)]
  trans ∫ t in (0:ℝ)..b, deriv (f ∘ γ) t
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    exact fun t ht => example_10_19_chain ((c t ht).differentiableAt one_ne_zero)
      ((h t ht).differentiableAt one_ne_zero)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ γ)
  · rw [uIcc_of_le hb]
    exact fun t ht => ((m t ht).differentiableAt one_ne_zero).hasDerivAt
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb]
  exact fun t ht => ((m t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
noncomputable abbrev ExactFormEndpoints := @example_10_19

open Real
theorem example_10_19_nonexact :
    ¬ ∃ f : (R 2) → ℝ, ContDiff ℝ 1 f ∧
        definition_10_18_df f = (fun I x => if I 0 = 1 then x 0 else 0) := by
  rintro ⟨g,c,eq⟩
  have a : ContDiff ℝ 1 (example_10_12_b 1 1) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [example_10_12_b] <;> fun_prop
  have b := example_10_19 (γ := example_10_12_b 1 1) (f := g) (b := 2*π) (by positivity)
    (fun _ _ => c.contDiffAt) (fun _ _ => a.contDiffAt)
  rw [eq,example_10_12_xy,(example_10_12_ellipse one_pos one_pos).1,sub_self] at b
  exact pi_pos.ne' (by simpa using b)
noncomputable abbrev NonexactCoordinateForm := @example_10_19_nonexact

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
