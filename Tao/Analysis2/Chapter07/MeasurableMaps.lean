import Tao.Analysis2.Chapter07.LebesgueMeasure
import Tao.Analysis2.Chapter01.RelativeTopology
import Tao.Analysis2.Chapter02.Continuity

/-! Definition 7.5.1 and Lemmas 7.5.2–3, PDFs 176–177. An ambient
representative is tested only on the specified domain Ω. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
variable {Ω : Set (Coordinates n)} {f : Coordinates n → X}

def definition_7_5_1 (Ω : Set (Coordinates n)) (f : Coordinates n → X) :=
  ∀ V : Set X, IsOpen V → Lebesgue (Ω ∩ f ⁻¹' V)

abbrev MeasurableOnDomain (Ω : Set (Coordinates n)) (f : Coordinates n → X) :=
  definition_7_5_1 Ω f

theorem measurableDomain (hf : MeasurableOnDomain Ω f) : Lebesgue Ω := by
  simpa using hf univ isOpen_univ

theorem relativePreimage {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    {D : Set Y} {g : Y → Z} (hg : ContinuousOn g D) {V : Set Z} (hv : IsOpen V) :
    ∃ W : Set Y, IsOpen W ∧ D ∩ g ⁻¹' V = W ∩ D := by
  have hc := Chapter02.continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp hg)
  have ho := (Chapter02.theorem_2_1_5 (Chapter01.distLaws D) (Chapter01.distLaws Z)
    (D.restrict g)).2.1.mp hc _ ((Chapter01.openBridge _).mpr hv)
  have he : (Subtype.val : D → Y) ⁻¹' (D ∩ g ⁻¹' V) = (D.restrict g) ⁻¹' V := by
    ext x
    exact ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩
  have hr : Chapter01.RelativelyOpen dist D (D ∩ g ⁻¹' V) :=
    ⟨inter_subset_left,by rw [he]; exact ho⟩
  obtain ⟨W,hw,he⟩ := (Chapter01.proposition_1_3_4_a (Chapter01.distLaws Y) D _).mp hr
  exact ⟨W,(Chapter01.openBridge _).mp hw,he⟩

theorem lemma_7_5_2 [NeZero n] {Y : Type} [MetricSpace Y] {g : Coordinates n → Y}
    (hΩ : Lebesgue Ω) (hg : ContinuousOn g Ω) : MeasurableOnDomain Ω g := by
  intro V hv
  obtain ⟨W,hw,he⟩ := relativePreimage hg hv
  rw [he]
  exact (lemma_7_4_4_c (lemma_7_4_11 W (.inl hw)) hΩ).1

abbrev ContinuousMapsMeasurable := @lemma_7_5_2

theorem lemma_7_5_3 [NeZero m] {g : Coordinates n → Coordinates m} :
    MeasurableOnDomain Ω g ↔ ∀ B : BoxData m, Lebesgue (Ω ∩ g ⁻¹' inside B) := by
  refine ⟨fun h B => h _ (p161_l38 B),?_⟩
  intro h V hv
  obtain ⟨J,hJ,B,rfl⟩ := lemma_7_4_10 hv
  rw [preimage_iUnion,inter_iUnion]
  exact (lemma_7_4_9 (E := fun j => Ω ∩ g ⁻¹' inside (B j)) fun j => h (B j)).1

abbrev MeasurableByBoxTests := @lemma_7_5_3
abbrev exercise_7_5_1 := @lemma_7_5_3
abbrev VerifyBoxPreimageCriterion := @exercise_7_5_1

end

end Tao.Analysis2.Chapter07
