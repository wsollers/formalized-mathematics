import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.OpenBoxes
import Mathlib.MeasureTheory.Measure.Count

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}

def definition_11_12 (C : Set (Set X)) (μ : Set X → ℝ≥0∞) :=
  definition_11_1_sigma C ∧ μ ∅ = 0 ∧
  ∀ s : ℕ → Set X, (∀ i, s i ∈ C) → Pairwise (Disjoint on s) →
    μ (⋃ i, s i) = ∑' i, μ (s i)
noncomputable abbrev RudinMeasureSpace := @definition_11_12

def definition_11_12_space {C : Set (Set X)} {μ : Set X → ℝ≥0∞}
    (h : definition_11_12 C μ) (a : univ ∈ C) : MeasurableSpace X where
  MeasurableSet' s := s ∈ C
  measurableSet_empty := (helper_ring h.1.1 ⟨_,a⟩).empty_mem
  measurableSet_compl s b := by simpa [sdiff_eq] using (h.1.1 a b).2
  measurableSet_iUnion s b := h.1.2 s b
noncomputable abbrev WholeSetSigmaAlgebra := @definition_11_12_space

def definition_11_12_measure {C : Set (Set X)} {μ : Set X → ℝ≥0∞}
    (h : definition_11_12 C μ) (a : univ ∈ C) : @Measure X (definition_11_12_space h a) :=
  letI := definition_11_12_space h a
  Measure.ofMeasurable (fun s _ => μ s) h.2.1 (fun s => h.2.2 s)
noncomputable abbrev WholeSetMeasure := @definition_11_12_measure

theorem definition_11_12_values {C : Set (Set X)} {μ : Set X → ℝ≥0∞}
    (h : definition_11_12 C μ) (a : univ ∈ C) {S : Set X} (b : S ∈ C) :
    definition_11_12_measure h a S = μ S := by
  letI := definition_11_12_space h a
  exact Measure.ofMeasurable_apply _ (show MeasurableSet S from b)
noncomputable abbrev WholeSetMeasureAgrees := @definition_11_12_values

theorem helper_rudin_measure [MeasurableSpace X] (μ : Measure X) :
    definition_11_12 {S | MeasurableSet S} μ := by
  refine ⟨⟨?_,?_⟩,measure_empty,?_⟩
  · intro A B a b
    change MeasurableSet A at a
    change MeasurableSet B at b
    exact ⟨a.union b,a.diff b⟩
  · exact fun s t => MeasurableSet.iUnion (f := s) (fun i => show MeasurableSet (s i) from t i)
  exact fun s t p => measure_iUnion p (fun i => show MeasurableSet (s i) from t i)
noncomputable abbrev MathlibMeasureOnSigmaRing := @helper_rudin_measure

theorem definition_11_12_examples (n : ℕ) [NeZero n] :
    definition_11_12 {S | definition_11_9_measurable (helper_lebesgue_outer n) S}
      (helper_lebesgue_outer n) ∧
    definition_11_12 (univ : Set (Set ℕ)) Measure.count ∧
    (∀ S : Set ℕ, Measure.count S = S.encard) ∧
    (∀ (Y : Type*) [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ],
      definition_11_12 {S | MeasurableSet S} μ ∧ μ univ = 1) := by
  obtain ⟨u,w⟩ := theorem_11_10 (example_11_6 n) (fun _ => helper_elementary_finite volume)
  refine ⟨⟨u,measure_empty,w⟩,?_,fun S => Measure.count_apply (Set.to_countable _).measurableSet,
    fun _ _ μ _ => ⟨helper_rudin_measure μ,measure_univ⟩⟩
  have e : {S : Set ℕ | MeasurableSet S} = univ := eq_univ_of_forall fun S =>
    show MeasurableSet S from (Set.to_countable S).measurableSet
  rw [← e];exact helper_rudin_measure _
noncomputable abbrev StandardMeasureExamples := @definition_11_12_examples

theorem definition_11_12_notation (P : X → Prop) (x : X) : x ∈ {y | P y} ↔ P x := Iff.rfl
noncomputable abbrev PropertySet := @definition_11_12_notation

def definition_11_13 [MeasurableSpace X] (f : X → EReal) :=
  ∀ a : ℝ, MeasurableSet {x | (a:EReal) < f x}
noncomputable abbrev MeasurableExtendedFunction := @definition_11_13

theorem example_11_14 {n : ℕ} [NeZero n] {μ : Set (Fin n → ℝ) → ℝ≥0∞}
    (h : definition_11_5 n μ) (b : ∀ A ∈ definition_11_4_elementary n, μ A ≠ ∞)
    {g : (Fin n → ℝ) → EReal} (c : Continuous g) :
    @definition_11_13 _ (definition_11_7 h b).caratheodory g :=
  fun _ => helper_borel_le h b _ (isOpen_lt continuous_const c).measurableSet
noncomputable abbrev ContinuousMeasurable := @example_11_14

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
