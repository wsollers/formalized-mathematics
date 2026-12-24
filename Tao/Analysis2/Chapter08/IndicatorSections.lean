import Tao.Analysis2.Chapter08.MatchingSections

/-! PDF 202. Extend the sections and their integrals by zero.
Outside the outer interval the section is empty. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {E : Set Plane} {N : ℕ}

theorem sectionSupported (rev : Bool) (hs : E ⊆ squareSet N) (x : Line) :
    sectionAt rev E x ⊆ spanSet N := fun y hy => ((pointInSquare rev N x y).mp (hs hy)).2

theorem p202_l06 (rev : Bool) (he : Lebesgue E) (hs : E ⊆ squareSet N) :
    ∃ F : Line → ℝ, RealIntegrable univ F ∧ (∀ x, 0 ≤ F x) ∧
      realIntegral univ F = (outer E).toReal ∧
      AlmostEvery univ (fun x => RealIntegrable univ (characteristic (sectionAt rev E x)) ∧
        realIntegral univ (characteristic (sectionAt rev E x)) = F x) := by
  let X := spanSet N
  let F := X.indicator (upperSections rev N E)
  obtain ⟨hi,hi',_⟩ := p201_l20 rev he hs
  obtain ⟨hm,hm'⟩ := p198_l45 p171_l33.2 hi (subset_univ _)
  refine ⟨F,hm,?_,hm'.trans hi',aeExtend (p202_l03 rev he hs) ?_ ?_⟩
  · intro x
    by_cases hx : x ∈ X
    · rw [show F x = upperSections rev N E x from indicator_of_mem hx _]
      exact (upperMassBounds (spanMeasurable N) (spanFinite N) _).2.1
    simp [F,hx]
  · rintro x hx ⟨h,h'⟩
    have h₁ : (spanSet N).indicator (characteristic (sectionAt rev E x)) =
        characteristic (sectionAt rev E x) := by
      funext y
      by_cases hy : y ∈ X
      · exact indicator_of_mem hy _
      have he : y ∉ sectionAt rev E x := fun h => hy (sectionSupported rev hs x h)
      exact (indicator_of_notMem hy _).trans (indicator_of_notMem he _).symm
    have h₂ := p198_l45 p171_l33.2 h (subset_univ _)
    rw [h₁] at h₂
    exact ⟨h₂.1,h₂.2.trans (h'.trans (indicator_of_mem hx _).symm)⟩
  · intro x hx
    have h₀ : characteristic (sectionAt rev E x) = fun _ => 0 := by
      funext y
      have h : y ∉ sectionAt rev E x := fun hy => hx ((pointInSquare rev N x y).mp (hs hy)).1
      exact indicator_of_notMem h _
    rw [h₀]
    exact ⟨integrableZero p171_l33.2,(realIntegralZero p171_l33.2).trans
      (indicator_of_notMem hx _).symm⟩

abbrev ExtendIndicatorSections := @p202_l06

structure Iterates (rev : Bool) (f : Plane → ℝ≥0∞) : Prop where
  plane : NonnegativeMeasurable univ f
  sections : AlmostEvery univ (fun x => NonnegativeMeasurable univ (fun y =>
    f (pointInOrder rev x y)))
  outerMap : NonnegativeMeasurable univ (innerIntegral rev univ f)
  value : iterated rev univ f = nonnegativeIntegral univ f

theorem iterateVia {rev : Bool} {f : Plane → ℝ≥0∞} {F : Line → ℝ≥0∞}
    (hf : NonnegativeMeasurable univ f)
    (hm : NonnegativeMeasurable univ F) (hi : nonnegativeIntegral univ F = nonnegativeIntegral univ f)
    (ha : AlmostEvery univ (fun x => NonnegativeMeasurable univ (fun y =>
      f (pointInOrder rev x y)) ∧ F x = innerIntegral rev univ f x)) :
    Iterates rev f := by
  obtain ⟨hu,hu'⟩ := transferNonnegative hm
    (aeConsequence ha (Q := fun x => F x = innerIntegral rev univ f x) fun _ _ h => h.2)
  exact ⟨hf,aeConsequence ha (fun _ _ h => h.1),hu,hu'.trans hi⟩

theorem p200_l28 (rev : Bool) (he : Lebesgue E) (hs : E ⊆ squareSet N) :
    Iterates rev (indicatorValue E) := by
  obtain ⟨F,hF,hn,hi,ha⟩ := p202_l06 rev he hs
  obtain ⟨hm,hv⟩ := indicatorFacts p171_l33.2 he (subset_univ _)
  obtain ⟨hc,ht⟩ := clampFacts hF
  apply iterateVia hm hc
  · rw [realIntegralOfNonnegative p171_l33.2 (fun x _ => hn x)] at hi
    exact (ENNReal.ofReal_toReal ht.ne).symm.trans ((congrArg ENNReal.ofReal hi).trans
      ((ENNReal.ofReal_toReal ((lemma_7_2_5_vii hs).trans_lt (squareFinite N)).ne).trans hv.symm))
  refine aeConsequence ha fun x _ h => ?_
  obtain ⟨hu,hu'⟩ := clampFacts h.1
  have ht' := h.2
  rw [realIntegralOfNonnegative p171_l33.2 (fun y _ => indicatorNonneg _ y)] at ht'
  have eq : (fun y => indicatorValue E (pointInOrder rev x y)) =
      clamp (characteristic (sectionAt rev E x)) := by
    funext y
    by_cases hy : pointInOrder rev x y ∈ E <;>
      simp [clamp,characteristic,indicatorValue,sectionAt,hy]
  rw [innerIntegral,eq]
  exact ⟨hu,(congrArg ENNReal.ofReal ht'.symm).trans (ENNReal.ofReal_toReal hu'.ne)⟩

abbrev BoundedIndicatorFubini := @p200_l28

end

end Tao.Analysis2.Chapter08
