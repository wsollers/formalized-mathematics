import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Measure
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Set Filter Function
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def p229_l23 (μ : Measure X) := {f : SimpleFunc X ℝ // μ (support f) < ∞}
abbrev SimpleIntegrand := @p229_l23

theorem p229_l24 (f : SimpleIntegrand μ) :
    Integrable f.val μ ∧
    (∫ x, f.val x ∂μ) = ∑ y ∈ f.val.range, μ.real (f.val ⁻¹' {y}) * y := by
  have h := (SimpleFunc.finMeasSupp_iff_support.mpr f.property).integrable
  exact ⟨h, f.val.integral_eq_sum h⟩
abbrev SimpleIntegralByFibers := @p229_l24

theorem p229_l36 {n k : ℕ} (a b : Fin k → Fin n → ℝ) (h : ∀ i, a i ≤ b i)
    (c : Fin k → ℝ) :
    (∫ x, ∑ i, (Icc (a i) (b i)).indicator (fun _ => c i) x) =
      ∑ i, (∏ j, (b i j - a i j)) * c i := by
  have hi (i : Fin k) : Integrable ((Icc (a i) (b i)).indicator (fun _ => c i)) :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator_const _ measurableSet_Icc, measureReal_def,
      Real.volume_Icc_pi_toReal (h i), smul_eq_mul]
abbrev StepFunctionBoxSum := @p229_l36

theorem p230_l69 {n k : ℕ} (a b : Fin k → Fin n → ℝ) (c : Fin k → ℝ) :
    ∃ g : SimpleIntegrand (volume : Measure (Fin n → ℝ)), ∀ x,
      g.val x = ∑ i, (Icc (a i) (b i)).indicator (fun _ => c i) x := by
  let t (i : Fin k) := (SimpleFunc.const (Fin n → ℝ) (c i)).restrict (Icc (a i) (b i))
  have e (J : Finset (Fin k)) (x : Fin n → ℝ) :
      (∑ i ∈ J, t i) x = ∑ i ∈ J, (Icc (a i) (b i)).indicator (fun _ => c i) x := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, SimpleFunc.coe_add, Pi.add_apply,ih]
      unfold t
      rw [SimpleFunc.restrict_apply _ measurableSet_Icc]
      rfl
  have hi : Integrable (⇑(∑ i, t i)) := by
    rw [funext (e Finset.univ)]
    exact integrable_finsetSum _ fun i _ =>
      (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  exact ⟨⟨_,SimpleFunc.finMeasSupp_iff_support.mp
    (SimpleFunc.integrable_iff_finMeasSupp.mp hi)⟩,e Finset.univ⟩
abbrev BoxStepsAreSimple := @p230_l69

def p229_l38 (μ : Measure X) (f : X → ℝ≥0∞) :=
  ⨆ g : SimpleFunc X ℝ≥0∞, ⨆ (_ : g.FinMeasSupp μ), ⨆ (_ : ∀ x, g x < ∞),
    ⨆ (_ : ∀ x, g x ≤ f x), ∫⁻ x, g x ∂μ
abbrev FiniteSupportLowerIntegral := @p229_l38

-- Negative levels do not affect the supremum: replace the minorant
-- by its positive part, which remains in the same finite-support class.
theorem p230_l03 (μ : Measure X) (f : X → ℝ≥0∞) :
    (⨆ g : SimpleIntegrand μ, ⨆ (_ : ∀ x, ENNReal.ofReal (g.val x) ≤ f x),
      ENNReal.ofReal (∫ x, g.val x ∂μ)) = FiniteSupportLowerIntegral μ f := by
  apply le_antisymm
  · refine iSup_le fun g => iSup_le fun h => ?_
    let t := g.val.map ENNReal.ofReal
    have ht : t.FinMeasSupp μ :=
      (SimpleFunc.finMeasSupp_iff_support.mpr g.property).map ENNReal.ofReal_zero
    have hi := (p229_l24 g).1
    refine le_trans (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part
      (fun x => le_max_left (g.val x) 0))) ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part
      (Eventually.of_forall fun x => le_max_right _ _)]
    refine le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le
      (fun x => ENNReal.ofReal_lt_top) (le_iSup_of_le h ?_)))
    exact lintegral_mono fun x => by simp [t,SimpleFunc.map_apply,ENNReal.ofReal_max]
  · refine iSup_le fun g => iSup_le fun h => iSup_le fun fin => iSup_le fun l => ?_
    let t : SimpleIntegrand μ := ⟨g.map ENNReal.toReal,
      SimpleFunc.finMeasSupp_iff_support.mp (h.map ENNReal.toReal_zero)⟩
    have e (x) : ENNReal.ofReal (t.val x) = g x := ENNReal.ofReal_toReal (fin x).ne
    refine le_iSup_of_le t (le_iSup_of_le (fun x => (e x).le.trans (l x)) ?_)
    rw [ofReal_integral_eq_lintegral_ofReal (p229_l24 t).1
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_mono fun x => (e x).ge
abbrev LowerIntegralByRealMinorants := @p230_l03

private lemma finite_restrict [SigmaFinite μ] {E : Type*} [Zero E] (g : SimpleFunc X E) (n : ℕ) :
    (g.restrict (spanningSets μ n)).FinMeasSupp μ := by
  apply SimpleFunc.finMeasSupp_iff_support.mpr
  refine lt_of_le_of_lt (measure_mono ?_) (measure_spanningSets_lt_top μ n)
  intro x hx
  by_contra h
  exact hx (by rw [g.restrict_apply (measurableSet_spanningSets μ n), indicator_of_notMem h])

private lemma exhaust [SigmaFinite μ] {E : Type*} [Zero E] [TopologicalSpace E]
    {g : ℕ → SimpleFunc X E} {f : X → E} (h : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (x : X) :
    Tendsto (fun n => (g n).restrict (spanningSets μ n) x) atTop (𝓝 (f x)) := by
  refine (h x).congr' ?_
  filter_upwards [eventually_mem_spanningSets μ x] with n hn
  rw [SimpleFunc.restrict_apply _ (measurableSet_spanningSets μ n), indicator_of_mem hn]

theorem p230_l73_nonnegative [SigmaFinite μ] {f : X → ℝ≥0∞} (h : Measurable f) :
    ∃ a : ℕ → SimpleFunc X ℝ≥0∞,
      (∀ n, (a n).FinMeasSupp μ ∧ (∀ x, a n x < ∞) ∧ ∀ x, a n x ≤ f x) ∧
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫⁻ x, a n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  let a (n : ℕ) := (SimpleFunc.eapprox f n).restrict (spanningSets μ n)
  have conv (x) : Tendsto (fun n => a n x) atTop (𝓝 (f x)) :=
    exhaust (μ := μ) (g := SimpleFunc.eapprox f) (SimpleFunc.tendsto_eapprox h) x
  have inc (x) : Monotone fun n => a n x := by
    intro n m nm
    simp only [a, SimpleFunc.restrict_apply _ (measurableSet_spanningSets μ _)]
    by_cases hn : x ∈ spanningSets μ n
    · rw [indicator_of_mem hn, indicator_of_mem (monotone_spanningSets μ nm hn)]
      exact SimpleFunc.monotone_eapprox f nm x
    · rw [indicator_of_notMem hn]
      exact zero_le
  have t := lintegral_tendsto_of_tendsto_of_monotone (μ := μ) (f := fun n => ⇑(a n))
    (fun n => (a n).measurable.aemeasurable) (Eventually.of_forall inc)
    (Eventually.of_forall conv)
  refine ⟨a,fun n => ⟨finite_restrict _ _,?_,?_⟩,conv,t⟩
  · intro x
    rw [show a n = (SimpleFunc.eapprox f n).restrict (spanningSets μ n) from rfl,
      SimpleFunc.restrict_apply _ (measurableSet_spanningSets μ _)]
    by_cases hn : x ∈ spanningSets μ n
    · rw [indicator_of_mem hn]
      exact SimpleFunc.eapprox_lt_top f n x
    · rw [indicator_of_notMem hn]
      exact ENNReal.zero_lt_top
  · exact fun x => ge_of_tendsto (conv x) ((eventually_ge_atTop n).mono fun _ nm => inc x nm)
abbrev NonnegativeSimpleApproximation := @p230_l73_nonnegative

theorem p230_l03_corrected [SigmaFinite μ] {f : X → ℝ≥0∞} (h : Measurable f) :
    FiniteSupportLowerIntegral μ f = ∫⁻ x, f x ∂μ := by
  refine le_antisymm (iSup_le fun g => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun hg => lintegral_mono hg) ?_
  obtain ⟨a,b,_,t⟩ := p230_l73_nonnegative (μ := μ) h
  apply le_of_tendsto t
  filter_upwards with n
  exact le_iSup_of_le (a n) (le_iSup_of_le (b n).1
    (le_iSup_of_le (b n).2.1 (le_iSup_of_le (b n).2.2 le_rfl)))
abbrev LowerIntegralByExhaustion := @p230_l03_corrected

def infiniteAtom : Measure Unit := (∞ : ℝ≥0∞) • Measure.dirac ()

private lemma vanishes {E : Type*} [Zero E] {g : SimpleFunc Unit E}
    (h : g.FinMeasSupp infiniteAtom) : g () = 0 := by
  by_contra e
  have ne := SimpleFunc.finMeasSupp_iff_support.mp h
  have hs : support g = univ := eq_univ_of_forall fun x => by cases x; exact e
  simp [hs, infiniteAtom] at ne

theorem p230_l03_atom :
    FiniteSupportLowerIntegral infiniteAtom (fun _ => 1) = 0 ∧
    (∫⁻ _ : Unit, (1 : ℝ≥0∞) ∂infiniteAtom) = ∞ := by
  refine ⟨nonpos_iff_eq_zero.mp (iSup_le fun g => iSup_le fun hg =>
    iSup_le fun _ => iSup_le fun _ => ?_), by simp [infiniteAtom]⟩
  have hz : (g : Unit → ℝ≥0∞) = 0 := funext fun x => by cases x; exact vanishes hg
  simp [hz]
abbrev InfiniteAtomLowerIntegral := p230_l03_atom

open BoxIntegral IntegrationParams in
theorem p230_l68 {n : ℕ} {I : Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {r : ℝ}
    (h : HasIntegral I Riemann f (volume : Measure (Fin n → ℝ)).toBoxAdditive.toSMul r)
    (hf : IntegrableOn f I) : r = ∫ x in I, f x :=
  (h.mono henstock_le_riemann).unique (hf.hasBoxIntegral Henstock rfl)
abbrev RiemannAndLebesgueAgree := @p230_l68

theorem p230_l72_corrected [SigmaFinite μ] {f : X → ℂ} (hf : Measurable f) :
    ∃ g : ℕ → SimpleFunc X ℂ, (∀ n, (g n).FinMeasSupp μ) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  let a := SimpleFunc.approxOn f hf univ 0 (mem_univ _)
  refine ⟨fun n => (a n).restrict (spanningSets μ n), fun n => finite_restrict _ _, ?_⟩
  exact exhaust (μ := μ) (g := a) fun _ => SimpleFunc.tendsto_approxOn hf (mem_univ _)
    (subset_closure (mem_univ _))
abbrev SimplePointwiseApproximation := @p230_l72_corrected

theorem p230_l72_atom :
    Measurable (fun _ : Unit => (1 : ℂ)) ∧
    ¬ ∃ g : ℕ → SimpleFunc Unit ℂ, (∀ n, (g n).FinMeasSupp infiniteAtom) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 1) := by
  refine ⟨measurable_const, ?_⟩
  rintro ⟨g, hg, ht⟩
  have hz : Tendsto (fun n => g n ()) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (vanishes (hg n)).symm)
  exact zero_ne_one (tendsto_nhds_unique hz (ht ()))
abbrev InfiniteAtomApproximationFails := p230_l72_atom

theorem p230_l73 {f : X → ℂ} (m : Measurable f) (h : Integrable f μ) :
    ∃ g : ℕ → SimpleFunc X ℂ, (∀ n, (g n).FinMeasSupp μ) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let a := SimpleFunc.approxOn f m univ 0 (mem_univ _)
  have hi (n) : Integrable (a n) μ :=
    SimpleFunc.integrable_approxOn m h (mem_univ _) (integrable_zero _ _ _) n
  refine ⟨a, fun n => SimpleFunc.integrable_iff_finMeasSupp.mp (hi n),
    fun _ => SimpleFunc.tendsto_approxOn m (mem_univ _) (subset_closure (mem_univ _)), ?_⟩
  exact (tendsto_integral_approxOn_of_measurable_of_range_subset m h univ (subset_univ _)).congr
    fun n => (a n).integral_eq_integral (hi n)
abbrev IntegrableSimpleApproximation := @p230_l73

theorem p230_l74 :
    ∃ a : ℕ → ℕ → ℝ, (∀ n, Integrable (a n) Measure.count) ∧
      (∀ k, Tendsto (fun n => a n k) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n => ∫ k, a n k ∂Measure.count) atTop (𝓝 0) := by
  let a (n : ℕ) := ({n} : Set ℕ).indicator (fun _ => (1 : ℝ))
  refine ⟨a,fun n => (integrableOn_const (by simp)).integrable_indicator
    (measurableSet_singleton n),fun k => ?_,fun h => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (indicator_of_notMem (show k ∉ ({n} : Set ℕ) from hn.ne) _).symm
  · have t : Tendsto (fun n => ∫ k, a n k ∂Measure.count) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun n => ?_
      unfold a
      rw [integral_indicator_const _ (measurableSet_singleton n),
        count_real_singleton,one_smul]
    exact zero_ne_one (tendsto_nhds_unique h t)
abbrev EscapingMassObstructsLimitExchange := p230_l74

theorem p230_l75 :
    ∃ a : ℕ → ℕ → ℝ, (∀ n, Integrable (a n) Measure.count) ∧
      (∀ k, Tendsto (fun n => a n k) atTop (𝓝 1)) ∧
      ¬ Integrable (fun _ : ℕ => (1 : ℝ)) Measure.count := by
  refine ⟨fun n => (Iic n).indicator (fun _ => 1),fun n => ?_,fun k => ?_,?_⟩
  · have fin := Measure.count_apply_lt_top.mpr (finite_Iic n)
    exact (integrableOn_const fin.ne).integrable_indicator (finite_Iic n).measurableSet
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (indicator_of_mem (show k ∈ Iic n from hn) (fun _ : ℕ => (1 : ℝ))).symm
  · rw [integrable_const_iff_isFiniteMeasure one_ne_zero,isFiniteMeasure_iff,
      Measure.count_apply_infinite infinite_univ]
    exact lt_irrefl _
abbrev IntegrabilityCanFailAtTheLimit := p230_l75

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
