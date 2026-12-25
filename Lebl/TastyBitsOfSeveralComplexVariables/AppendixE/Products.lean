import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Set Filter
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

-- For arbitrary factors use rectangular covers, not an assumption that
-- the masses of sections of every product-measurable set are measurable.
private def rectangle (s : Set (X × Y)) :=
  ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ s = A ×ˢ B

private def sliceMass (ν : Measure Y) (s : Set (X × Y)) (x : X) :=
  ν (Prod.mk x ⁻¹' s)

omit [MeasurableSpace X] in
private lemma slice_rectangle (ν : Measure Y) (A : Set X) (B : Set Y) :
    sliceMass ν (A ×ˢ B) = A.indicator (fun _ => ν B) := by
  classical
  funext x
  by_cases h : x ∈ A <;> simp [sliceMass, h]

private def price (μ : Measure X) (ν : Measure Y) (s : Set (X × Y)) : ℝ≥0∞ := by
  classical
  exact if rectangle s then ∫⁻ x, sliceMass ν s x ∂μ else ∞

private lemma price_other (μ : Measure X) (ν : Measure Y) (s : Set (X × Y))
    (h : ¬ rectangle s) : price μ ν s = ∞ := by simp [price,h]

private lemma price_rectangle {A : Set X} {B : Set Y} (a : MeasurableSet A)
    (b : MeasurableSet B) : price μ ν (A ×ˢ B) = μ A * ν B := by
  have r : rectangle (A ×ˢ B) := ⟨A,B,a,b,rfl⟩
  rw [price,if_pos r,slice_rectangle,lintegral_indicator_const a,mul_comm]

/-- A rectangle-cover product. Every set of finite mass has a
countable cover by rectangles of finite price. The latter condition
does not follow from the rectangle rule alone. -/
structure RectangleProduct (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y)) : Prop where
  mass : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
    ρ (A ×ˢ B) = μ A * ν B
  covers : ∀ s, ρ s < ∞ → ∃ (A : ℕ → Set X) (B : ℕ → Set Y),
    (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ μ (A i) * ν (B i) < ∞) ∧
    s ⊆ ⋃ i, A i ×ˢ B i

lemma rectangleProductExists (μ : Measure X) (ν : Measure Y) :
    ∃ ρ, RectangleProduct μ ν ρ := by
  have z : price μ ν ∅ = 0 := by
    simpa using price_rectangle (μ := μ) (ν := ν) MeasurableSet.empty MeasurableSet.empty
  let m := OuterMeasure.ofFunction (price μ ν) z
  have gen : (inferInstance : MeasurableSpace (X × Y)) ≤ m.caratheodory := by
    apply sup_le
    · rintro _ ⟨C,hC,rfl⟩
      apply OuterMeasure.ofFunction_caratheodory
      intro t
      by_cases ht : rectangle t
      · obtain ⟨A,B,a,b,rfl⟩ := ht
        rw [show (A ×ˢ B) ∩ (Prod.fst ⁻¹' C) = (A ∩ C) ×ˢ B from
              Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,
                fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩,
            show (A ×ˢ B) \ (Prod.fst ⁻¹' C) = (A \ C) ×ˢ B from
              Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,
                fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩,
            price_rectangle (a.inter hC) b, price_rectangle (a.diff hC) b,
            price_rectangle a b, ← add_mul, measure_inter_add_sdiff _ hC]
      · rw [price_other μ ν t ht]; exact le_top
    · rintro _ ⟨D,hD,rfl⟩
      apply OuterMeasure.ofFunction_caratheodory
      intro t
      by_cases ht : rectangle t
      · obtain ⟨A,B,a,b,rfl⟩ := ht
        rw [show (A ×ˢ B) ∩ (Prod.snd ⁻¹' D) = A ×ˢ (B ∩ D) from
              Set.ext fun _ => and_assoc,
            show (A ×ˢ B) \ (Prod.snd ⁻¹' D) = A ×ˢ (B \ D) from
              Set.ext fun _ => and_assoc,
            price_rectangle a (b.inter hD), price_rectangle a (b.diff hD),
            price_rectangle a b, ← mul_add, measure_inter_add_sdiff _ hD]
      · rw [price_other μ ν t ht]; exact le_top
  refine ⟨m.toMeasure gen, fun A B a b => ?_, ?_⟩
  case refine_2 =>
    intro s hs
    have bound : m (toMeasurable (m.toMeasure gen) s) < ∞ := by
      rw [← toMeasure_apply m gen (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact hs
    change OuterMeasure.ofFunction (price μ ν) z (toMeasurable (m.toMeasure gen) s) < ∞ at bound
    rw [OuterMeasure.ofFunction_eq_iInf_mem _ _ (price_other μ ν)] at bound
    obtain ⟨t,ht,cov,small⟩ := (show ∃ t : ℕ → Set (X × Y), (∀ i, rectangle (t i)) ∧
        toMeasurable (m.toMeasure gen) s ⊆ ⋃ i, t i ∧ (∑' i, price μ ν (t i)) < ∞ by
      simpa only [iInf_lt_iff, exists_prop] using bound)
    unfold rectangle at ht
    choose A B ha hb eq using ht
    refine ⟨A, B, fun i => ⟨ha i, hb i, ?_⟩, ?_⟩
    · have h := lt_of_le_of_lt (ENNReal.le_tsum i) small
      rwa [eq i, price_rectangle (ha i) (hb i)] at h
    simp_rw [eq] at cov
    exact (subset_toMeasurable _ _).trans cov
  rw [toMeasure_apply _ _ (a.prod b)]
  refine le_antisymm ((OuterMeasure.ofFunction_le _).trans_eq (price_rectangle a b)) ?_
  rw [show m = OuterMeasure.ofFunction (price μ ν) z from rfl,
    OuterMeasure.ofFunction_eq_iInf_mem _ _ (price_other μ ν)]
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun cov => ?_
  have meas (i) : AEMeasurable (sliceMass ν (t i)) μ := by
    obtain ⟨C,D,hC,_,e⟩ := ht i
    rw [e,slice_rectangle]
    exact (measurable_const.indicator hC).aemeasurable
  calc
    μ A * ν B = ∫⁻ x, sliceMass ν (A ×ˢ B) x ∂μ := by
      rw [slice_rectangle,lintegral_indicator_const a,mul_comm]
    _ ≤ ∫⁻ x, ∑' i, sliceMass ν (t i) x ∂μ := by
      refine lintegral_mono fun x => ?_
      have h := preimage_mono (f := Prod.mk x) cov
      rw [preimage_iUnion] at h
      exact (measure_mono h).trans (measure_iUnion_le _)
    _ = ∑' i, price μ ν (t i) := by
      rw [lintegral_tsum meas]
      exact tsum_congr fun i => by rw [price,if_pos (ht i)]

theorem p231_l68_general (μ : Measure X) (ν : Measure Y) :
    ∃ ρ : Measure (X × Y), ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      ρ (A ×ˢ B) = μ A * ν B := by
  obtain ⟨ρ,h⟩ := rectangleProductExists μ ν
  exact ⟨ρ,h.mass⟩
abbrev ProductMeasureByRectangleCovers := @p231_l68_general

theorem p231_l68 [SFinite ν] (A : Set X) (B : Set Y) :
    μ.prod ν (A ×ˢ B) = μ A * ν B := Measure.prod_prod A B
abbrev ProductRectangleMass := @p231_l68

theorem theorem_E_1_5_i {f : X × Y → ℝ≥0∞} (h : Measurable f) :
    (∀ x, Measurable (fun y => f (x,y))) ∧ (∀ y, Measurable (fun x => f (x,y))) :=
  ⟨fun _ => h.comp measurable_prodMk_left, fun _ => h.comp measurable_prodMk_right⟩
abbrev TonelliSections := @theorem_E_1_5_i

section
variable [SFinite μ] [SFinite ν]

theorem theorem_E_1_5_ii {f : X × Y → ℝ≥0∞} (h : Measurable f) :
    Measurable (fun y => ∫⁻ x, f (x,y) ∂μ) ∧ Measurable (fun x => ∫⁻ y, f (x,y) ∂ν) :=
  ⟨h.lintegral_prod_left', h.lintegral_prod_right'⟩
abbrev TonelliMeasurableIntegrals := @theorem_E_1_5_ii

theorem theorem_E_1_5_iii {f : X × Y → ℝ≥0∞} (h : Measurable f) :
    (∫⁻ p, f p ∂μ.prod ν) = (∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν) ∧
    (∫⁻ p, f p ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ :=
  ⟨lintegral_prod_symm f h.aemeasurable, lintegral_prod f h.aemeasurable⟩
abbrev TonelliBothOrders := @theorem_E_1_5_iii

variable {f : X × Y → ℝ}

theorem theorem_E_1_6_i_corrected (h : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧ (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) :=
  ⟨h.prod_right_ae, h.prod_left_ae⟩
abbrev FubiniSections := @theorem_E_1_6_i_corrected

theorem theorem_E_1_6_ii_corrected (h : Integrable f (μ.prod ν)) :
    Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧ Integrable (fun x => ∫ y, f (x,y) ∂ν) μ :=
  ⟨h.integral_prod_right, h.integral_prod_left⟩
abbrev FubiniIntegrableIntegrals := @theorem_E_1_6_ii_corrected

theorem theorem_E_1_6_iii_corrected (h : Integrable f (μ.prod ν)) :
    (∫ p, f p ∂μ.prod ν) = (∫ y, ∫ x, f (x,y) ∂μ ∂ν) ∧
    (∫ p, f p ∂μ.prod ν) = ∫ x, ∫ y, f (x,y) ∂ν ∂μ :=
  ⟨integral_prod_symm f h, integral_prod f h⟩
abbrev FubiniBothOrders := @theorem_E_1_6_iii_corrected

theorem p232_l65 (h : AEStronglyMeasurable f (μ.prod ν))
    (fin : (∫⁻ x, ∫⁻ y, ‖f (x,y)‖ₑ ∂ν ∂μ) < ∞) :
    Integrable f (μ.prod ν) ∧
    (∫ x, ∫ y, f (x,y) ∂ν ∂μ) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν := by
  have m : Integrable f (μ.prod ν) := by
    refine ⟨h, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ h.enorm]
    exact fin
  exact ⟨m, (integral_prod f m).symm.trans (integral_prod_symm f m)⟩
abbrev AbsoluteIntegralPermitsSwap := @p232_l65

end

def iterated : (n : ℕ) → ((Fin n → ℝ) → ℂ) → ℂ
  | 0, f => f default
  | n+1, f => ∫ t : ℝ, iterated n fun x =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm (t,x))

private lemma iterated_eq {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Integrable f) :
    (∫ x, f x) = iterated n f := by
  induction n with
  | zero => simp [iterated, integral_unique, measureReal_def, volume_pi, Measure.pi_empty_univ]
            exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have mp : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
    have hi : Integrable (f ∘ e) ((volume : Measure ℝ).prod volume) :=
      mp.integrable_comp_of_integrable hf
    refine (mp.integral_comp' f).symm.trans ((integral_prod _ hi).trans ?_)
    rw [iterated]
    exact integral_congr_ae (hi.prod_right_ae.mono fun _ h => ih h)

theorem p231_l65 {n : ℕ} {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    {f : (Fin n → ℝ) → ℂ} (hf : IntegrableOn f s) :
    (∫ x in s, f x) = iterated n (s.indicator f) :=
  (integral_indicator hs).symm.trans (iterated_eq (hf.integrable_indicator hs))
abbrev CoordinateIntegrationOnSubsets := @p231_l65

theorem p232_l31 : μ.IsComplete ↔
    ∀ A B : Set X, B ⊆ A → μ A = 0 → MeasurableSet B :=
  ⟨fun h _ _ sub hz => h.out _ (measure_mono_null sub hz),
    fun h => Measure.isComplete_iff.mpr fun A => h A A Subset.rfl⟩
abbrev CompleteMeasureCriterion := @p232_l31

theorem p232_l32 (μ : Measure X) :
    μ.completion.IsComplete ∧ (∀ s : Set X, μ.completion s = μ s) ∧
      ∀ s : Set X, MeasurableSet s → NullMeasurableSet s μ :=
  ⟨inferInstance, μ.completion_apply, fun _ h => h.nullMeasurableSet⟩
abbrev CompletionRetainsMass := @p232_l32

theorem p232_l33 :
    ∃ (m : Measure ℝ) (n : Measure Bool), m.IsComplete ∧ n.IsComplete ∧
      ¬ (m.prod n).IsComplete := by
  obtain ⟨S,hs⟩ := p229_l18 (volume : Measure ℝ)
  refine ⟨Measure.count, 0, Measure.isComplete_iff.mpr (fun A h => by
    rw [Measure.count_eq_zero_iff.mp h]; exact .empty),
    Measure.isComplete_iff.mpr (fun B _ => (to_countable B).measurableSet), ?_⟩
  intro h
  have z : (Measure.count.prod (0 : Measure Bool)) (S ×ˢ univ) = 0 := by
    rw [Measure.prod_prod]; simp
  have a := (h.out _ z).preimage (measurable_prodMk_right (y := true))
  exact hs (by simpa [Set.preimage, Set.prod] using a.nullMeasurableSet (μ := volume))
abbrev CompleteFactorsIncompleteProduct := p232_l33

theorem p232_l70 (a : ℕ → ℝ → ℂ)
    (h : ∀ n : ℕ, AEStronglyMeasurable (a (n+1)) (volume.restrict (Icc 0 1)))
    (b : (∑' n : ℕ, ∫⁻ x in Icc (0 : ℝ) 1, ‖a (n+1) x‖ₑ) < ∞) :
    (∫ x in Icc (0 : ℝ) 1, ∑' n : ℕ, a (n+1) x) =
      ∑' n : ℕ, ∫ x in Icc (0 : ℝ) 1, a (n+1) x :=
  integral_tsum h b.ne
abbrev IntegratingAnAbsolutelySummableSeries := p232_l70

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
