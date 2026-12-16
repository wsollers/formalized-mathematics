import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Simple
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}
open scoped NNReal
variable [MeasurableSpace X] {μ : Measure X} {f g : X → EReal}

def definition_11_21 (μ : Measure X) (s : SimpleFunc X ℝ≥0) :=
  let t := s.map ((↑) : ℝ≥0 → ℝ≥0∞)
  ∑ a ∈ t.range, a * μ (t ⁻¹' {a})
noncomputable abbrev SimpleIntegral := @definition_11_21

def definition_11_21_sup (μ : Measure X) (f : X → ℝ≥0∞) :=
  ⨆ (s : SimpleFunc X ℝ≥0) (_ : ∀ x, ↑(s x) ≤ f x), definition_11_21 μ s
noncomputable abbrev NonnegativeIntegral := @definition_11_21_sup

theorem definition_11_21_bridge (μ : Measure X) (f : X → ℝ≥0∞) :
    definition_11_21_sup μ f = ∫⁻ x, f x ∂μ := (lintegral_eq_nnreal f μ).symm
noncomputable abbrev NonnegativeIntegralBridge := @definition_11_21_bridge

theorem definition_11_21_agree (μ : Measure X) (s : SimpleFunc X ℝ≥0) :
    definition_11_21_sup μ (fun x => s x) = definition_11_21 μ s := by
  rw [definition_11_21_bridge]
  exact (s.map ((↑) : ℝ≥0 → ℝ≥0∞)).lintegral_eq_lintegral μ
noncomputable abbrev SimpleAgreement := @definition_11_21_agree

def definition_11_22_defined (μ : Measure X) (f : X → EReal) :=
  Measurable f ∧ ((∫⁻ x, (f x).toENNReal ∂μ) ≠ ∞ ∨ (∫⁻ x, (-f x).toENNReal ∂μ) ≠ ∞)
noncomputable abbrev IntegralExists := @definition_11_22_defined

def definition_11_22 (μ : Measure X) (f : X → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ) : EReal)
noncomputable abbrev SignedIntegral := @definition_11_22

def definition_11_22_integrable (μ : Measure X) (f : X → EReal) :=
  Measurable f ∧ (∫⁻ x, (f x).toENNReal ∂μ) ≠ ∞ ∧ (∫⁻ x, (-f x).toENNReal ∂μ) ≠ ∞
noncomputable abbrev RudinIntegrable := @definition_11_22_integrable

local notation "L" => definition_11_22_integrable
local notation "J" => definition_11_22

theorem helper_integrable_finite (h : L μ f) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ ∧ f x ≠ ⊥ := by
  filter_upwards [ae_lt_top (measurable_ereal_toENNReal.comp h.1) h.2.1,
    ae_lt_top (measurable_ereal_toENNReal.comp h.1.neg) h.2.2] with x a b
  simp only [Function.comp_apply] at a b
  exact ⟨fun t => by simp [t] at a,fun t => by simp [t] at b⟩
noncomputable abbrev FiniteIntegrand := @helper_integrable_finite

theorem helper_real_parts {u : X → ℝ} (h : Integrable u μ) :
    (∫⁻ x, ENNReal.ofReal (u x) ∂μ) ≠ ∞ :=
  (lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm (u x)) h.hasFiniteIntegral).ne
noncomputable abbrev RealPartFinite := @helper_real_parts

theorem definition_11_22_bridge :
    L μ f ↔ Measurable f ∧ ∃ u : X → ℝ, Integrable u μ ∧ f =ᵐ[μ] fun x => (u x:EReal) := by
  constructor
  · intro h
    have a := integrable_toReal_of_lintegral_ne_top
      (measurable_ereal_toENNReal.comp h.1).aemeasurable h.2.1
    have b := integrable_toReal_of_lintegral_ne_top
      (measurable_ereal_toENNReal.comp h.1.neg).aemeasurable h.2.2
    refine ⟨h.1,_,a.sub b,?_⟩
    filter_upwards [helper_integrable_finite h] with x t
    simp only [Pi.sub_apply,Function.comp_apply,Pi.neg_apply]
    rw [← EReal.coe_toReal t.1 t.2,← EReal.coe_neg]
    simp only [EReal.real_coe_toENNReal,ENNReal.toReal_ofReal',EReal.toReal_coe]
    congr 1
    grind
  · rintro ⟨m,u,i,e⟩
    refine ⟨m,?_,?_⟩
    · rw [lintegral_congr_ae (show (fun x => (f x).toENNReal) =ᵐ[μ]
        fun x => ENNReal.ofReal (u x) by filter_upwards [e] with x h; rw [h]; rfl)]
      exact helper_real_parts i
    · rw [lintegral_congr_ae (show (fun x => (-f x).toENNReal) =ᵐ[μ]
        fun x => ENNReal.ofReal (-u x) by filter_upwards [e] with x h; rw [h]; rfl)]
      exact helper_real_parts i.neg
noncomputable abbrev IntegrabilityBridge := @definition_11_22_bridge

theorem helper_signed_real {u : X → ℝ} (i : Integrable u μ)
    (e : f =ᵐ[μ] fun x => (u x:EReal)) : J μ f = ↑(∫ x, u x ∂μ) := by
  have hn : (∫⁻ x, ENNReal.ofReal (-u x) ∂μ) ≠ ∞ := helper_real_parts i.neg
  unfold definition_11_22
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i,EReal.coe_sub,
    EReal.coe_ennreal_toReal (helper_real_parts i),
    EReal.coe_ennreal_toReal hn]
  congr 2
  all_goals
    apply lintegral_congr_ae
    filter_upwards [e] with x h
    rw [h]
    rfl
noncomputable abbrev SignedRealBridge := @helper_signed_real

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
