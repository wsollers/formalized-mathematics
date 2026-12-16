import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.ComplexIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
open scoped InnerProductSpace

def definition_11_34 (μ : Measure X) (f : X → ℂ) :=
  Measurable f ∧ Integrable (fun x => ‖f x‖^2) μ
noncomputable abbrev SquareIntegrable := @definition_11_34

def definition_11_34_norm (μ : Measure X) (f : X → ℂ) :=
  Real.sqrt (∫ x, ‖f x‖^2 ∂μ)
noncomputable abbrev SquareMeanNorm := @definition_11_34_norm

local notation "Q" => definition_11_34
local notation "N" => definition_11_34_norm

theorem definition_11_34_bridge :
    Q μ f ↔ Measurable f ∧ MemLp f 2 μ :=
  and_congr_right fun m => (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).symm
noncomputable abbrev SquareIntegrableBridge := @definition_11_34_bridge

theorem helper_inner_norms (h : MemLp f 2 μ) (k : MemLp g 2 μ) :
    ⟪h.norm.toLp _, k.norm.toLp _⟫_ℝ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.norm.coeFn_toLp,k.norm.coeFn_toLp] with x a b
  rw [a,b,Real.inner_apply,mul_comm]
noncomputable abbrev InnerProductOfModuli := @helper_inner_norms

theorem definition_11_34_norm_bridge (h : MemLp f 2 μ) :
    N μ f = ‖h.toLp f‖ := by
  have e := helper_inner_norms h h
  simp only [real_inner_self_eq_norm_sq,← sq] at e
  rw [definition_11_34_norm,← e,Real.sqrt_sq (norm_nonneg _),Lp.norm_toLp,Lp.norm_toLp,
    eLpNorm_norm]
noncomputable abbrev SquareNormBridge := @definition_11_34_norm_bridge

theorem theorem_11_35 (h : Q μ f) (k : Q μ g) :
    Integrable (f * g) μ ∧ (∫ x, ‖f x * g x‖ ∂μ) ≤ N μ f * N μ g := by
  have a := (definition_11_34_bridge.mp h).2
  have b := (definition_11_34_bridge.mp k).2
  refine ⟨a.integrable_mul b,?_⟩
  simp_rw [norm_mul,← helper_inner_norms a b,definition_11_34_norm_bridge a,
    definition_11_34_norm_bridge b]
  have z := real_inner_le_norm (a.norm.toLp _) (b.norm.toLp _)
  simpa only [Lp.norm_toLp,eLpNorm_norm] using z
noncomputable abbrev IntegralSchwarz := @theorem_11_35

theorem theorem_11_36 (h : Q μ f) (k : Q μ g) :
    Q μ (f + g) ∧ N μ (f + g) ≤ N μ f + N μ g := by
  obtain ⟨m,a⟩ := definition_11_34_bridge.mp h
  obtain ⟨n,b⟩ := definition_11_34_bridge.mp k
  refine ⟨definition_11_34_bridge.mpr ⟨m.add n,a.add b⟩,?_⟩
  rw [definition_11_34_norm_bridge (a.add b),definition_11_34_norm_bridge a,
    definition_11_34_norm_bridge b,MemLp.toLp_add]
  exact norm_add_le _ _
noncomputable abbrev QuadraticTriangle := @theorem_11_36

theorem remark_11_37 (a : MemLp f 2 μ) (b : MemLp g 2 μ) :
    N μ (f - g) = dist (a.toLp f) (b.toLp g) ∧ (N μ (f - g) = 0 ↔ f =ᵐ[μ] g) := by
  rw [definition_11_34_norm_bridge (a.sub b),MemLp.toLp_sub a b,← dist_eq_norm,dist_eq_zero]
  exact ⟨rfl,MemLp.toLp_eq_toLp_iff a b⟩
noncomputable abbrev QuadraticMetric := @remark_11_37

theorem exercise_11_18_zero :
    ∃ f g : ℝ → ℂ, let μ := Measure.dirac (0:ℝ)
                   Q μ f ∧ Q μ g ∧
                   ‖∫ x, f x * conj (g x) ∂μ‖^2 =
                     (∫ x, ‖f x‖^2 ∂μ) * (∫ x, ‖g x‖^2 ∂μ) ∧
                   ¬ ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c * f x := by
  refine ⟨fun _ => 0,fun _ => 1,?_⟩
  simp [definition_11_34,ae_dirac_iff]
noncomputable abbrev ZeroFirstSchwarzCounterexample := @exercise_11_18_zero

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
