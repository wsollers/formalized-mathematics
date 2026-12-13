import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Holder
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.VectorNorm
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.EuclideanSpaces
import Mathlib.Tactic.FinCases

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real
variable {p q : ℝ} {u v : ℝ → ℂ}

def exercise_6_10_complex (u : ℝ → ℂ) (α : ℝ → ℝ) (a b : ℝ) : Prop :=
  RSIntegrable (fun t => (u t).re) α a b ∧ RSIntegrable (fun t => (u t).im) α a b
noncomputable abbrev ComplexIntegrable := @exercise_6_10_complex

def exercise_6_10_integral (u : ℝ → ℂ) (α : ℝ → ℝ) (a b : ℝ) : ℂ :=
  ⟨RSIntegral (fun t => (u t).re) α a b,RSIntegral (fun t => (u t).im) α a b⟩
noncomputable abbrev ComplexIntegral := @exercise_6_10_integral

theorem helper_complex_norm (H : ComplexIntegrable u α a b) :
    RSIntegrable (fun t => ‖u t‖) α a b ∧
      ‖ComplexIntegral u α a b‖ ≤ RSIntegral (fun t => ‖u t‖) α a b := by
  let V := fun t => Chapter01.remark_1_38_plane.symm (u t)
  have E : VectorIntegrable V α a b := by
    intro i
    fin_cases i
    · exact H.1
    exact H.2
  have K := theorem_6_25_norm H.1.1 H.1.2.1 E
  have T := theorem_6_25 H.1.1 H.1.2.1 E
  have W : (fun t => ‖V t‖) = fun t => ‖u t‖ := by
    funext t; exact Chapter01.remark_1_38_plane_norm (V t)
  rw [W] at K T
  rw [Chapter01.remark_1_38_plane_norm] at T
  exact ⟨K,T⟩
noncomputable abbrev ComplexIntegralNormBound := @helper_complex_norm

theorem helper_complex_product (H : ComplexIntegrable u α a b) (K : ComplexIntegrable v α a b) :
    ComplexIntegrable (fun t => u t*v t) α a b := by
  constructor
  · simp only [Complex.mul_re]
    exact (helper_sub_integral (theorem_6_13 H.1 K.1) (theorem_6_13 H.2 K.2)).1
  simp only [Complex.mul_im]
  exact (theorem_6_12 (theorem_6_13 H.1 K.2) (theorem_6_13 H.2 K.1)).1
noncomputable abbrev ComplexProductIntegrability := @helper_complex_product

theorem exercise_6_10_c (H : ComplexIntegrable u α a b) (K : ComplexIntegrable v α a b)
    (h : p.HolderConjugate q) :
    ‖ComplexIntegral (fun t => u t*v t) α a b‖ ≤
      RSIntegral (fun t => ‖u t‖^p) α a b ^ p⁻¹ * RSIntegral (fun t => ‖v t‖^q) α a b ^ q⁻¹ := by
  have N := (helper_complex_norm (helper_complex_product H K)).2
  simp only [norm_mul] at N
  exact N.trans (exercise_6_10_real (helper_complex_norm H).1 (helper_complex_norm K).1
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) h)
noncomputable abbrev ComplexHolderInequality := @exercise_6_10_c

theorem exercise_6_10_d {l : Filter ℝ} [l.NeBot] {s t : ℝ → ℝ} {z : ℂ}
    (H : ∀ᶠ x in l, ComplexIntegrable u id (s x) (t x) ∧ ComplexIntegrable v id (s x) (t x))
    (h : p.HolderConjugate q)
    (A : Tendsto (fun x => RiemannIntegral (fun r => ‖u r‖^p) (s x) (t x)) l (𝓝 a))
    (B : Tendsto (fun x => RiemannIntegral (fun r => ‖v r‖^q) (s x) (t x)) l (𝓝 b))
    (C : Tendsto (fun x => ComplexIntegral (fun r => u r*v r) id (s x) (t x)) l (𝓝 z)) :
    ‖z‖ ≤ a^p⁻¹*b^q⁻¹ := by
  apply le_of_tendsto_of_tendsto C.norm
    ((A.rpow_const (Or.inr h.inv_nonneg)).mul (B.rpow_const (Or.inr h.symm.inv_nonneg)))
  exact H.mono fun _ ht => exercise_6_10_c ht.1 ht.2 h
noncomputable abbrev ImproperHolderForEitherEndpoint := @exercise_6_10_d

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
