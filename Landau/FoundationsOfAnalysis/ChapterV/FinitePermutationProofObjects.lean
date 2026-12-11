import Landau.FoundationsOfAnalysis.ChapterV.FiniteCorrespondence

/-!
# Modified finite correspondences

Source: SRC-000372, Chapter V §8, printed p. 112 (PDF 126).
The swap is proved for arbitrary bijections, without the contradictory
cardinality hypothesis used in the surrounding reductio. Specializing the
two indices to Landau's `m₀` and last index gives his exact construction.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def swapIndex {α : Type} [DecidableEq α] (a b n : α) : α :=
  if n = a then b else if n = b then a else n

theorem swapIndex_involutive {α : Type} [DecidableEq α] (a b n : α) :
    swapIndex a b (swapIndex a b n) = n := by
  by_cases ha : n = a
  · subst n; by_cases hab : a = b <;> simp_all [swapIndex]
  · by_cases hb : n = b
    · subst n; simp_all [swapIndex]
    · simp_all [swapIndex]

namespace Section8

/-- Swap the two images, leaving all other values unchanged (PDF 126,
lines 41–46). For the source instance take `a = m₀`, `b = x+1`. -/
def unnumbered_definition_p126_l041_o01 {α β : Type} [DecidableEq α]
    (f : α → β) (a b n : α) : β :=
  if n = a then f b else if n = b then f a else f n
abbrev SwapCorrespondenceImages := @unnumbered_definition_p126_l041_o01

/-- The modified map is still a correspondence (PDF 126, line 47). -/
theorem unnumbered_supporting_result_p126_l047_o01 {α β : Type} [DecidableEq α]
    (f : α → β) (hf : Correspondence f) (a b : α) :
    Correspondence (unnumbered_definition_p126_l041_o01 f a b) := by
  have he (n : α) : unnumbered_definition_p126_l041_o01 f a b n = f (swapIndex a b n) := by
    by_cases ha : n = a <;> by_cases hb : n = b <;>
      simp_all [unnumbered_definition_p126_l041_o01, swapIndex]
  constructor
  · intro n m h
    simp only [he] at h
    have hs := congrArg (swapIndex a b) (hf.1 _ _ h)
    simpa only [swapIndex_involutive] using hs
  · intro y
    obtain ⟨n, hn⟩ := hf.2 y
    exact ⟨swapIndex a b n, by rw [he, swapIndex_involutive a b n, hn]⟩
abbrev SwappingImagesPreservesCorrespondence := @unnumbered_supporting_result_p126_l047_o01

end Section8
end Landau.FoundationsOfAnalysis.ChapterV
