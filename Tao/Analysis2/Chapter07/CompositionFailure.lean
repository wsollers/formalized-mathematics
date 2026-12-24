import Tao.Analysis2.Chapter07.MeasurableMaps
import Tao.Analysis2.Chapter07.PuncturedSquare
import Tao.Analysis2.Chapter07.NonmeasurableSelector
import Tao.Analysis2.Chapter07.PlanarLength
import Mathlib.Tactic.FinCases

/-! Exercise 7.5.5 and the warning on PDF 177. Put the nonmeasurable
set on a null horizontal line. Its planar indicator is measurable,
but restriction along the horizontal embedding is not. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped Classical

variable {n : ℕ} {f g : Coordinates n → ℝ}

theorem exercise_7_5_5 (hf : MeasurableOnDomain univ f)
    {A : Set (Coordinates n)} (hm : Lebesgue A) (hz : outer A = 0)
    (h : ∀ x ∈ univ \ A, f x = g x) : MeasurableOnDomain univ g := by
  intro V hv
  have h₁ := measurableDifference (hf V hv) hm
  have h₂ := (exercise_7_4_10 (A := A ∩ g ⁻¹' V) inter_subset_left hm hz).1
  have he : univ ∩ g ⁻¹' V = ((univ ∩ f ⁻¹' V) \ A) ∪ (A ∩ g ⁻¹' V) := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx,h x ⟨mem_univ _,hx⟩]
  rw [he]
  exact (lemma_7_4_4_c h₁ h₂).2

abbrev MeasurableAfterNullChange := @exercise_7_5_5

def horizontalEmbedding (x : Coordinates 1) : Coordinates 2 := ![x 0,0]

theorem embeddingContinuous : Continuous horizontalEmbedding := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const

theorem indicatorFailure {E : Set (Coordinates 1)} (he : ¬ Lebesgue E) :
    ¬ MeasurableOnDomain univ (E.indicator (fun _ => (1:ℝ))) := by
  intro h
  have heq : univ ∩ (E.indicator (fun _ => (1:ℝ))) ⁻¹' Ioi 0 = E := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  exact he (heq ▸ h _ isOpen_Ioi)

theorem p177_l23 :
    ∃ (f : Coordinates 1 → Coordinates 2) (g : Coordinates 2 → ℝ),
      MeasurableOnDomain univ f ∧ MeasurableOnDomain univ g ∧
      ¬ MeasurableOnDomain univ (g ∘ f) := by
  obtain ⟨E,he⟩ := remark_7_4_6
  let S := horizontalEmbedding '' E
  let g := S.indicator (fun _ => (1:ℝ))
  have hinj : Function.Injective horizontalEmbedding := by
    intro x y h
    funext i
    rw [Subsingleton.elim i 0]
    exact congrFun h 0
  have hsub : S ⊆ {x : Coordinates 2 | x 1 = 0} := by
    rintro _ ⟨x,_,rfl⟩
    rfl
  obtain ⟨hm,hz⟩ := exercise_7_4_10 hsub (lemma_7_4_4_f p167_l60) p167_l60
  refine ⟨horizontalEmbedding,g,lemma_7_5_2 p171_l33.2 embeddingContinuous.continuousOn,?_,?_⟩
  · have h₀ : MeasurableOnDomain (univ : Set (Coordinates 2)) (fun _ => (0:ℝ)) :=
      lemma_7_5_2 p171_l33.2 continuousOn_const
    exact exercise_7_5_5 h₀ hm hz (fun _ hx => (indicator_of_notMem hx.2 _).symm)
  · have eq : g ∘ horizontalEmbedding = E.indicator (fun _ => (1:ℝ)) := by
      funext x
      simp [g,S,indicator,hinj.mem_set_image]
    rw [eq]
    exact indicatorFailure he

abbrev MeasurableCompositionCanFail := p177_l23

theorem p179_l15 : ∃ f : Coordinates 1 → ℝ, ¬ MeasurableOnDomain univ f := by
  obtain ⟨E,he⟩ := remark_7_4_6
  exact ⟨_,indicatorFailure he⟩

abbrev NonmeasurableIndicatorExists := p179_l15

end

end Tao.Analysis2.Chapter07
