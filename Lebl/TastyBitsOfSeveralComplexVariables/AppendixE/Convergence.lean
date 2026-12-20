import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Measure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem p231_l07 {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : ℕ → X → Y} {f : X → Y} (m : ∀ n, Measurable (F n))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∃ g, Measurable g ∧ f =ᵐ[μ] g := by
  have a := aemeasurable_of_tendsto_metrizable_ae' (fun n => (m n).aemeasurable) h
  exact ⟨a.mk f, a.measurable_mk, a.ae_eq_mk⟩
abbrev MeasurableLimitRepresentative := @p231_l07

theorem theorem_E_1_1 {F : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞}
    (m : ∀ n, Measurable (F n))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    (∫⁻ x, f x ∂μ) ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le m)
  exact h.mono fun _ hx => hx.liminf_eq.symm
abbrev FatouForAlmostEverywhereLimits := @theorem_E_1_1

theorem theorem_E_1_2 {F : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞}
    (m : ∀ n, Measurable (F n)) (inc : ∀ n, ∀ᵐ x ∂μ, F n x ≤ F (n+1) x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  have a : ∀ᵐ x ∂μ, Monotone (fun n => F n x) :=
    (ae_all_iff.mpr inc).mono fun _ hx => monotone_nat_of_le_succ hx
  have b : Monotone (fun n => ∫⁻ x, F n x ∂μ) :=
    fun _ _ u => lintegral_mono_ae (a.mono fun _ hx => hx u)
  have lo := theorem_E_1_1 m h
  rw [(tendsto_atTop_iSup b).liminf_eq] at lo
  have hi : (⨆ n, ∫⁻ x, F n x ∂μ) ≤ ∫⁻ x, f x ∂μ := by
    refine iSup_le fun n => lintegral_mono_ae ?_
    filter_upwards [a,h] with x ax hx
    exact ge_of_tendsto hx ((eventually_ge_atTop n).mono fun _ u => ax u)
  rw [lo.antisymm hi]
  exact tendsto_atTop_iSup b
abbrev MonotoneConvergence := @theorem_E_1_2

private lemma realBound {z : ℂ} {b : ℝ≥0∞} (hb : b < ∞) (h : ‖z‖ₑ ≤ b) :
    ‖z‖ ≤ b.toReal := by simpa using ENNReal.toReal_mono hb.ne h

theorem theorem_E_1_3 {F : ℕ → X → ℂ} {f : X → ℂ} {g : X → ℝ≥0∞}
    (m : ∀ n, Measurable (F n))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (mg : AEMeasurable g μ) (ig : (∫⁻ x, g x ∂μ) < ∞)
    (b : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ₑ ≤ g x) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have mg' := integrable_toReal_of_lintegral_ne_top mg ig.ne
  have mf (n) := (m n).aestronglyMeasurable (μ := μ)
  have r (n) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ (g x).toReal := by
    filter_upwards [ae_lt_top' mg ig.ne,b n] with _ h₁ h₂ using realBound h₁ h₂
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop mf h, ?_⟩,
    tendsto_integral_of_dominated_convergence _ mf mg' r h⟩
  exact lt_of_le_of_lt (lintegral_mono_ae (ae_enorm_le_bound b h)) ig
abbrev DominatedConvergence := @theorem_E_1_3

def fatouPrinciple (μ : Measure X) :=
  ∀ (F : ℕ → X → ℝ≥0∞) (f : X → ℝ≥0∞), (∀ n, Measurable (F n)) →
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    (∫⁻ x, f x ∂μ) ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop

def monotonePrinciple (μ : Measure X) :=
  ∀ (F : ℕ → X → ℝ≥0∞) (f : X → ℝ≥0∞), (∀ n, Measurable (F n)) →
    (∀ n, ∀ᵐ x ∂μ, F n x ≤ F (n+1) x) →
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ))

def dominatedPrinciple (μ : Measure X) :=
  ∀ (F : ℕ → X → ℂ) (f : X → ℂ) (g : X → ℝ≥0∞), (∀ n, Measurable (F n)) →
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    AEMeasurable g μ → (∫⁻ x, g x ∂μ) < ∞ → (∀ n, ∀ᵐ x ∂μ, ‖F n x‖ₑ ≤ g x) →
    Integrable f μ ∧ Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))

theorem p231_l09 (μ : Measure X) :
    (fatouPrinciple μ ↔ monotonePrinciple μ) ∧
    (monotonePrinciple μ ↔ dominatedPrinciple μ) := by
  have a : fatouPrinciple μ := fun _ _ => theorem_E_1_1
  have b : monotonePrinciple μ := fun _ _ => theorem_E_1_2
  have c : dominatedPrinciple μ := fun _ _ _ => theorem_E_1_3
  exact ⟨iff_of_true a b, iff_of_true b c⟩
abbrev EquivalentConvergenceStatements := @p231_l09

theorem theorem_E_1_4 {U : Set ℝ} (o : IsOpen U) {F D : ℝ → X → ℂ}
    (h : ∀ t ∈ U, Integrable (F t) μ)
    (d : ∀ᵐ x ∂μ, ∀ t ∈ U, HasDerivAt (fun s => F s x) (D t x) t)
    {g : X → ℝ≥0∞} (mg : AEMeasurable g μ) (ig : (∫⁻ x, g x ∂μ) < ∞)
    (b : ∀ᵐ x ∂μ, ∀ t ∈ U, ‖D t x‖ₑ ≤ g x) {t : ℝ} (ht : t ∈ U) :
    Integrable (D t) μ ∧ HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, D t x ∂μ) t := by
  classical
  let A (s : ℝ) := if s ∈ U then F s else (0 : X → ℂ)
  have ma (s) : AEStronglyMeasurable (A s) μ := by
    by_cases hs : s ∈ U
    · simpa [A,hs] using (h s hs).aestronglyMeasurable
    · simp [A,hs, aestronglyMeasurable_zero]
  let Q (s : ℝ) := (s - t)⁻¹ • (A s - F t)
  have md : AEStronglyMeasurable (D t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t) (f := Q)
      (fun s => ((ma s).sub (h t ht).aestronglyMeasurable).const_smul _) ?_
    filter_upwards [d] with x dx
    refine (hasDerivAt_iff_tendsto_slope.mp (dx t ht)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds ht)] with s hs
    simp [Q, A, hs, slope_def_module]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (o.mem_nhds ht)
    ((o.eventually_mem ht).mono fun s hs => (h s hs).aestronglyMeasurable)
    (h t ht) md ?_ (integrable_toReal_of_lintegral_ne_top mg ig.ne) d
  filter_upwards [ae_lt_top' mg ig.ne,b] with _ fin bx
  exact fun s hs => realBound fin (bx s hs)
abbrev DifferentiationUnderIntegral := @theorem_E_1_4

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
