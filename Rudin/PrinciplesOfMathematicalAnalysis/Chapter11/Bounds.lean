import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Lebesgue
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}
open scoped NNReal
variable [MeasurableSpace X] {μ : Measure X} {f g : X → EReal}

local notation "L" => definition_11_22_integrable
local notation "J" => definition_11_22
local notation "D" => definition_11_22_defined

theorem helper_bounded [IsFiniteMeasure μ] (m : Measurable f)
    {a b : ℝ} (h : ∀ᵐ x ∂μ, (a:EReal) ≤ f x ∧ f x ≤ (b:EReal)) :
    L μ f ∧ (a:EReal) * ↑(μ.real univ) ≤ J μ f ∧ J μ f ≤ (b:EReal) * ↑(μ.real univ) := by
  let u := fun x => (f x).toReal
  have e : f =ᵐ[μ] fun x => (u x:EReal) := by
    filter_upwards [h] with x t
    exact (EReal.coe_toReal (t.2.trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le t.1).ne').symm
  have l : ∀ᵐ x ∂μ, a ≤ u x ∧ u x ≤ b := by
    filter_upwards [h,e] with x t r
    simpa only [r,EReal.coe_le_coe_iff] using t
  have i : Integrable u μ := by
    apply (integrable_const (max (-a) b)).mono' m.ereal_toReal.aestronglyMeasurable
    filter_upwards [l] with x t
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le.mp (le_max_left (-a) b)).trans t.1,t.2.trans (le_max_right _ _)⟩
  refine ⟨definition_11_22_bridge.mpr ⟨m,u,i,e⟩,?_⟩
  rw [helper_signed_real i e,← EReal.coe_mul,← EReal.coe_mul,
    EReal.coe_le_coe_iff,EReal.coe_le_coe_iff]
  have p := integral_mono_ae (integrable_const a) i (l.mono fun _ t => t.1)
  have q := integral_mono_ae i (integrable_const b) (l.mono fun _ t => t.2)
  simpa only [integral_const,smul_eq_mul,mul_comm] using And.intro p q
noncomputable abbrev BoundedIntegralBridge := @helper_bounded

theorem remarks_11_23_a [IsFiniteMeasure μ] (m : Measurable f)
    {a b : ℝ} (h : ∀ᵐ x ∂μ, (a:EReal) ≤ f x ∧ f x ≤ (b:EReal)) : L μ f :=
  (helper_bounded m h).1
noncomputable abbrev BoundedIntegrable := @remarks_11_23_a

theorem remarks_11_23_b [IsFiniteMeasure μ] (m : Measurable f)
    {a b : ℝ} (h : ∀ᵐ x ∂μ, (a:EReal) ≤ f x ∧ f x ≤ (b:EReal)) :
    (a:EReal) * ↑(μ.real univ) ≤ J μ f ∧ J μ f ≤ (b:EReal) * ↑(μ.real univ) :=
  (helper_bounded m h).2
noncomputable abbrev IntegralBounds := @remarks_11_23_b

theorem remarks_11_23_c (a : L μ f) (b : L μ g) (h : f ≤ᵐ[μ] g) : J μ f ≤ J μ g := by
  obtain ⟨_,u,i,p⟩ := definition_11_22_bridge.mp a
  obtain ⟨_,v,j,q⟩ := definition_11_22_bridge.mp b
  rw [helper_signed_real i p,helper_signed_real j q,EReal.coe_le_coe_iff]
  apply integral_mono_ae i j
  filter_upwards [h,p,q] with x t r s
  exact EReal.coe_le_coe_iff.mp (r ▸ s ▸ t)
noncomputable abbrev IntegralMonotone := @remarks_11_23_c

theorem remarks_11_23_d (a : L μ f) (c : ℝ) :
    L μ (fun x => (c:EReal) * f x) ∧
    J μ (fun x => (c:EReal) * f x) = (c:EReal) * J μ f := by
  obtain ⟨m,u,i,p⟩ := definition_11_22_bridge.mp a
  have e : (fun x => (c:EReal) * f x) =ᵐ[μ] fun x => ((c*u x : ℝ):EReal) := by
    filter_upwards [p] with x t
    rw [t,EReal.coe_mul]
  refine ⟨definition_11_22_bridge.mpr ⟨measurable_const.mul m,_,i.const_mul c,e⟩,?_⟩
  rw [helper_signed_real (i.const_mul c) e,helper_signed_real i p,integral_const_mul,EReal.coe_mul]
noncomputable abbrev IntegralScalar := @remarks_11_23_d

theorem remarks_11_23_e (S : Set X) (z : μ S = 0) (f : X → EReal) :
    J (μ.restrict S) f = 0 := by simp [definition_11_22,Measure.restrict_eq_zero.mpr z]
noncomputable abbrev IntegralNull := @remarks_11_23_e

theorem remarks_11_23_f {A E : Set X} (h : L (μ.restrict E) f) (a : A ⊆ E) :
    L (μ.restrict A) f := by
  obtain ⟨m,u,i,p⟩ := definition_11_22_bridge.mp h
  exact definition_11_22_bridge.mpr ⟨m,u,IntegrableOn.mono_set i a,
    p.filter_mono (ae_mono (Measure.restrict_mono a le_rfl))⟩
noncomputable abbrev IntegrableSubset := @remarks_11_23_f

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
