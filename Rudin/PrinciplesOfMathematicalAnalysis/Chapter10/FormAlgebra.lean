import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Forms

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

def definition_10_13 (E : Set (R n)) (A B : (Fin k → Fin n) → (R n) → ℝ) : Prop :=
  ∀ (D : Set (R k)) (Φ : (R k) → R n), definition_10_10_domain D →
    MapsTo Φ D E → (∀ u ∈ D, ContDiffAt ℝ 1 Φ u) → F A D Φ = F B D Φ
noncomputable abbrev EqualForms := @definition_10_13

theorem helper_form_integrable (d : definition_10_10_domain D) (m : MapsTo Φ D E)
    (p : ∀ u ∈ D, ContDiffAt ℝ 1 Φ u) (c : ∀ I, ContinuousOn (A I) E) :
    IntegrableOn (fun u => ∑ I, A I (Φ u) * J I Φ u) D := by
  apply ContinuousOn.integrableOn_compact (definition_10_10_compact d)
  apply continuousOn_finsetSum
  intro I _
  refine ((c I).comp (show ContinuousOn Φ D from
    fun x hx => (p x hx).continuousAt.continuousWithinAt) m).mul ?_
  intro x hx
  have g : ContDiffAt ℝ 1 (fun u i => Φ u (I i)) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (p x hx) _
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp
    (g.continuousAt_fderiv one_ne_zero)).continuousWithinAt
noncomputable abbrev FormIntegrability := @helper_form_integrable

theorem definition_10_13_scale (c : ℝ) (A : (Fin k → Fin n) → (R n) → ℝ) :
    F (c • A) D Φ = c * F A D Φ := by
  simp only [definition_10_11_integral,Pi.smul_apply,smul_eq_mul,mul_assoc,
    ← Finset.mul_sum,integral_const_mul]
noncomputable abbrev ScaleForm := @definition_10_13_scale

theorem definition_10_13_add (d : definition_10_10_domain D) (m : MapsTo Φ D E)
    (p : ∀ u ∈ D, ContDiffAt ℝ 1 Φ u) (c : ∀ I, ContinuousOn (A I) E)
    (b : ∀ I, ContinuousOn (B I) E) :
    F (A + B) D Φ = F A D Φ + F B D Φ := by
  simp only [definition_10_11_integral,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  exact integral_add (helper_form_integrable d m p c) (helper_form_integrable d m p b)
noncomputable abbrev AddForms := @definition_10_13_add

theorem definition_10_13_neg (A : (Fin k → Fin n) → (R n) → ℝ) :
    F (-A) D Φ = -F A D Φ := by
  simpa using (definition_10_13_scale (D := D) (Φ := Φ) (-1) A)
noncomputable abbrev NegateForm := @definition_10_13_neg

theorem definition_10_13_zero : definition_10_13 E A 0 ↔
    ∀ (D : Set (R k)) (Φ : (R k) → R n), definition_10_10_domain D →
    MapsTo Φ D E → (∀ u ∈ D, ContDiffAt ℝ 1 Φ u) → F A D Φ = 0 := by
  simp [definition_10_13,definition_10_11_integral]
noncomputable abbrev ZeroFormTest := @definition_10_13_zero

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
