import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Products

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Set Filter
open scoped ENNReal

-- For uncountable counting measure, the rectangle prescription alone
-- does not determine a product. Here the product integrates vertical
-- section masses first, and still agrees on every measurable rectangle.
abbrev Line := NullMeasurableSpace ℝ volume
abbrev lebesgue : Measure Line := (volume : Measure ℝ).completion
def coord : Line → ℝ := id

private theorem coord_m : Measurable coord := fun _ h => h.nullMeasurableSet

private theorem count_complete (X : Type*) [MeasurableSpace X] :
    (Measure.count : Measure X).IsComplete := by
  exact Measure.isComplete_iff.mpr fun s h => by
    rw [Measure.count_eq_zero_iff.mp h]; exact .empty

private theorem graph_null {X : Type*} [MeasurableSpace X] {r : X → ℝ} (hr : Measurable r) :
    (Measure.count.prod lebesgue) {p : X × Line | r p.1 = coord p.2} = 0 := by
  letI : SigmaFinite lebesgue := p231_l63.mpr (by
    obtain ⟨s,hs,hu⟩ := (p231_l63 (μ := (volume : Measure ℝ))).mp inferInstance
    exact ⟨s,hs,hu⟩)
  have hm : MeasurableSet {p : X × Line | r p.1 = coord p.2} :=
    measurableSet_eq_fun (hr.comp measurable_fst) (coord_m.comp measurable_snd)
  rw [Measure.prod_apply hm]
  have zero (x : X) : lebesgue (Prod.mk x ⁻¹' {p : X × Line | r p.1 = coord p.2}) = 0 := by
    change volume {y : ℝ | r x = y} = 0
    rw [Set.setOf_eq_eq_singleton', measure_singleton]
  simp only [zero, lintegral_zero]

private theorem graph_zero {X : Type*} [MeasurableSpace X] {r : X → ℝ} (hr : Measurable r)
    {f : X × Line → ℝ} (off : ∀ x y, r x ≠ coord y → f (x,y) = 0) :
    f =ᵐ[Measure.count.prod lebesgue] 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (graph_null hr)] with p hp
  exact off p.1 p.2 hp

theorem p232_l39_failure :
    (Measure.count : Measure (ℝ × ℝ)).IsComplete ∧ lebesgue.IsComplete ∧
    ∃ f : (ℝ × ℝ) × Line → ℝ, Integrable f (Measure.count.prod lebesgue) ∧
      ¬ (∀ᵐ y ∂lebesgue, Integrable (fun x => f (x,y)) Measure.count) := by
  classical
  obtain ⟨S,hS⟩ := p229_l18 (volume : Measure ℝ)
  let f (p : (ℝ × ℝ) × Line) :=
    if p.1.1 = coord p.2 then S.indicator (fun _ => (1 : ℝ)) p.1.2 else 0
  have e : f =ᵐ[Measure.count.prod lebesgue] 0 :=
    graph_zero measurable_fst fun _ _ h => if_neg h
  refine ⟨count_complete _, inferInstance, f, (integrable_congr e).mpr (integrable_zero _ _ _), ?_⟩
  intro h
  have bad (y : Line) (hy : Integrable (fun x => f (x,y)) Measure.count) : False := by
    letI := count_complete (ℝ × ℝ)
    have m := aemeasurable_iff_measurable.mp hy.aemeasurable
    have a : Measurable (S.indicator (fun _ => (1 : ℝ))) := by
      simpa [Function.comp_def, f] using m.comp (measurable_prodMk_left (x := coord y))
    exact hS ((measurable_indicator_const_iff (1 : ℝ)).mp a).nullMeasurableSet
  have z : lebesgue univ = 0 := measure_mono_null (fun y _ => bad y) (ae_iff.mp h)
  exact (isOpen_univ.measure_pos (volume : Measure ℝ) univ_nonempty).ne' z
abbrev CompleteFactorsDoNotEnsureSections := p232_l39_failure

def diag (s : Set ℝ) (p : ℝ × Line) :=
  ({coord p.2} : Set ℝ).indicator (fun _ => s.indicator (fun _ => (1 : ℝ)) (coord p.2)) p.1

private theorem diag_zero (s : Set ℝ) : diag s =ᵐ[Measure.count.prod lebesgue] 0 :=
  graph_zero measurable_id fun _ _ h => indicator_of_notMem h _

private theorem diag_inner (s : Set ℝ) (y : Line) :
    (∫ x, diag s (x,y) ∂Measure.count) = s.indicator (fun _ => (1 : ℝ)) (coord y) := by
  change (∫ x, ({coord y} : Set ℝ).indicator (fun _ => s.indicator (fun _ => (1 : ℝ)) (coord y)) x ∂Measure.count) = _
  rw [integral_indicator_const _ (measurableSet_singleton _), count_real_singleton, one_smul]

theorem p232_l41_failure :
    (Measure.count : Measure ℝ).IsComplete ∧ lebesgue.IsComplete ∧
    ∃ f : ℝ × Line → ℝ, Integrable f (Measure.count.prod lebesgue) ∧
      ¬ Integrable (fun y => ∫ x, f (x,y) ∂Measure.count) lebesgue := by
  obtain ⟨S,hS⟩ := p229_l18 (volume : Measure ℝ)
  refine ⟨count_complete _, inferInstance, diag S,
    (integrable_congr (diag_zero S)).mpr (integrable_zero _ _ _), ?_⟩
  simp_rw [diag_inner]
  intro h
  have m : Measurable ((coord ⁻¹' S).indicator (fun _ => (1 : ℝ))) :=
    aemeasurable_iff_measurable.mp h.aemeasurable
  exact hS ((measurable_indicator_const_iff (1 : ℝ)).mp m)
abbrev CompleteFactorsDoNotEnsureInnerIntegral := p232_l41_failure

theorem p232_l46_failure :
    (Measure.count : Measure ℝ).IsComplete ∧ lebesgue.IsComplete ∧
    ∃ f : ℝ × Line → ℝ, Measurable f ∧ Integrable f (Measure.count.prod lebesgue) ∧
      (∫ p, f p ∂Measure.count.prod lebesgue) = 0 ∧
      (∫ y, ∫ x, f (x,y) ∂Measure.count ∂lebesgue) = 1 := by
  let S := Icc (0 : ℝ) 1
  have e := diag_zero S
  refine ⟨count_complete _, inferInstance, diag S, ?_,
    (integrable_congr e).mpr (integrable_zero _ _ _),
    (integral_congr_ae e).trans (integral_zero _ _), ?_⟩
  · have a : MeasurableSet {p : ℝ × Line | p.1 = coord p.2} :=
      measurableSet_eq_fun measurable_fst (coord_m.comp measurable_snd)
    exact ((measurable_const.indicator (coord_m measurableSet_Icc)).comp measurable_snd).indicator a
  · simp_rw [diag_inner]
    change (∫ y, (coord ⁻¹' S).indicator (fun _ => (1 : ℝ)) y ∂lebesgue) = 1
    rw [integral_indicator_const _ (coord_m measurableSet_Icc), measureReal_def]
    change (volume (Icc (0 : ℝ) 1)).toReal • (1 : ℝ) = 1
    simp [Real.volume_Icc]
abbrev DiagonalProductAndReverseIntegralDiffer := p232_l46_failure

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
