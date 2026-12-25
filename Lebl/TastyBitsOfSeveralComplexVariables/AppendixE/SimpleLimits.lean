import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Simple

/-!
## Which measurable functions are simple limits? p. 230

Lebl's simple functions have nonzero sets of finite measure (p. 229).
At a point where a limit is nonzero some approximant must be nonzero.
Thus countably many sets of finite measure must cover the support.
Conversely one can carry out the finite-measure exhaustion on just
that support, and set every approximant to zero off it.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Set Filter Function
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The support of a function admitting such an approximation is
covered by the union of the supports of its approximants. -/
lemma approximationSupport {f : X → ℂ} (hf : Measurable f) :
    (∃ g : ℕ → SimpleFunc X ℂ, (∀ n, (g n).FinMeasSupp μ) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ↔
    SigmaFinite (μ.restrict (support f)) := by
  have measurable : MeasurableSet (support f) := (hf (measurableSet_singleton 0)).compl
  constructor
  · rintro ⟨g, finite, limit⟩
    let S (n : ℕ) := support (g n) ∪ (support f)ᶜ
    refine ⟨⟨⟨S, fun _ => trivial, ?_, ?_⟩⟩⟩
    · intro n
      rw [Measure.restrict_apply' measurable]
      apply lt_of_le_of_lt (measure_mono _) (SimpleFunc.finMeasSupp_iff_support.mp (finite n))
      rintro x ⟨h,hx⟩
      exact h.resolve_right (fun h' => h' hx)
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ support f
    · by_contra missing
      have zero : ∀ n, g n x = 0 := by
        intro n
        by_contra h
        exact missing (mem_iUnion.mpr ⟨n,Or.inl h⟩)
      apply hx
      apply tendsto_nhds_unique (limit x)
      simp only [zero]
      exact tendsto_const_nhds
    exact mem_iUnion.mpr ⟨0,Or.inr hx⟩
  intro h
  letI := h
  obtain ⟨g, finite, limit⟩ := p230_l72_corrected (μ := μ.restrict (support f)) hf
  refine ⟨fun n => (g n).restrict (support f), ?_, ?_⟩
  · intro n
    have bound := SimpleFunc.finMeasSupp_iff_support.mp (finite n)
    rw [Measure.restrict_apply' measurable] at bound
    apply SimpleFunc.finMeasSupp_iff_support.mpr
    refine lt_of_le_of_lt (measure_mono ?_) bound
    intro x hx
    rw [mem_support, SimpleFunc.restrict_apply _ measurable] at hx
    by_cases h : x ∈ support f
    · rw [indicator_of_mem h] at hx
      exact ⟨hx,h⟩
    exact False.elim (hx (indicator_of_notMem h _))
  intro x
  simp only [SimpleFunc.restrict_apply _ measurable]
  by_cases hx : x ∈ support f
  · simp only [indicator_of_mem hx]
    exact limit x
  simp only [indicator_of_notMem hx, notMem_support.mp hx]
  exact tendsto_const_nhds

/-- In the real case, use precisely the simple integrands of p. 229. -/
lemma realApproximationSupport {f : X → ℝ} (hf : Measurable f) :
    (∃ g : ℕ → SimpleIntegrand μ,
      ∀ x, Tendsto (fun n => (g n).val x) atTop (𝓝 (f x))) ↔
    SigmaFinite (μ.restrict (support f)) := by
  have complex := approximationSupport (μ := μ) (Complex.continuous_ofReal.measurable.comp hf)
  have same : support (Complex.ofReal ∘ f) = support f := by
    ext x
    simp [support]
  rw [same] at complex
  rw [← complex]
  constructor
  · rintro ⟨g,limit⟩
    refine ⟨fun n => (g n).val.map Complex.ofReal, fun n =>
      (SimpleFunc.finMeasSupp_iff_support.mpr (g n).property).map Complex.ofReal_zero, ?_⟩
    exact fun x => (Complex.continuous_ofReal.tendsto _).comp (limit x)
  rintro ⟨g,finite,limit⟩
  refine ⟨fun n => ⟨(g n).map Complex.re,
    SimpleFunc.finMeasSupp_iff_support.mp ((finite n).map Complex.zero_re)⟩, ?_⟩
  intro x
  simpa [SimpleFunc.map_apply, comp_def] using
    (Complex.continuous_re.tendsto _).comp (limit x)

/-- The exact measure hypothesis for Lebl's universal pointwise
approximation statement. Necessity already follows from the constant one. -/
theorem p230_l72_iff (μ : Measure X) :
    ((∀ f : X → ℝ, Measurable f →
      ∃ g : ℕ → SimpleIntegrand μ,
        ∀ x, Tendsto (fun n => (g n).val x) atTop (𝓝 (f x))) ↔ SigmaFinite μ) ∧
    ((∀ f : X → ℂ, Measurable f →
      ∃ g : ℕ → SimpleFunc X ℂ, (∀ n, (g n).FinMeasSupp μ) ∧
        ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ↔ SigmaFinite μ) := by
  constructor
  · constructor
    · intro all
      have h := (realApproximationSupport (μ := μ) (f := fun _ => 1) measurable_const).mp
        (all _ measurable_const)
      simpa [support] using h
    intro h f hf
    exact (realApproximationSupport hf).mpr inferInstance
  constructor
  · intro all
    have h := (approximationSupport (μ := μ) (f := fun _ => 1) measurable_const).mp
      (all _ measurable_const)
    simpa [support] using h
  intro h f hf
  exact p230_l72_corrected hf

abbrev SimpleLimitsIffSigmaFinite := @p230_l72_iff

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
