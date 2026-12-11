import Landau.FoundationsOfAnalysis.ChapterV.FiniteReindexing
import Landau.FoundationsOfAnalysis.ChapterV.FinitePermutationProofObjects

/-!
# Induction sets and permutations used in finite reindexing

Source: SRC-000372, Chapter V §8, printed pp. 116–120 (PDF 130–134).
The first positive index is represented by zero in `Fin`; the last index of
the segment through `x+1` is represented by `x.val`.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

theorem swapIndex_correspondence {α : Type} [DecidableEq α] (a b : α) :
    Section8.Correspondence (swapIndex a b) := by
  constructor
  · intro n m h
    have := congrArg (swapIndex a b) h
    simpa only [swapIndex_involutive] using this
  · intro n
    exact ⟨swapIndex a b n, swapIndex_involutive a b n⟩

namespace Section8

/-- The split-fold induction set, with the first block length fixed (PDF 130, line 28). -/
def unnumbered_definition_p130_l028_o01 (x : ChapterI.Natural)
    (op : ArithmeticOperation) (y : ChapterI.Natural) : Prop :=
  ∀ f : Fin (x + y).val → ComplexNumber,
    definition_69 (x + y) op f = arithmeticOperation op
      (definition_69 x op (firstSequence x y f)) (definition_69 y op (lastSequence x y f))
abbrev SplitFoldInductionSet := unnumbered_definition_p130_l028_o01

/-- The termwise-combination induction set (PDF 130, line 71). -/
def unnumbered_definition_p130_l071_o01 (op : ArithmeticOperation)
    (x : ChapterI.Natural) : Prop :=
  ∀ f g : Fin x.val → ComplexNumber,
    definition_69 x op (fun n => arithmeticOperation op (f n) (g n)) =
      arithmeticOperation op (definition_69 x op f) (definition_69 x op g)
abbrev TermwiseFoldInductionSet := unnumbered_definition_p130_l071_o01

/-- The reindexing induction set quantifies over all admissible maps and
sequences, exactly as stipulated in PDF 131, lines 46–57. -/
def unnumbered_definition_p131_l046_o01 (op : ArithmeticOperation)
    (x : ChapterI.Natural) : Prop :=
  ∀ s : Fin x.val → Fin x.val, Correspondence s →
    ∀ f : Fin x.val → ComplexNumber,
      definition_69 x op (fun n => f (s n)) = definition_69 x op f
abbrev ReindexingInductionSet := unnumbered_definition_p131_l046_o01

/-- The named image `a = s(1)` (PDF 132, line 51). -/
def unnumbered_definition_p132_l051_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) : Fin (x.val + 1) := s ⟨0, by omega⟩
abbrev FirstIndexImage := unnumbered_definition_p132_l051_o01

/-- The uniquely determined inverse image `b` of the first index (PDF 132,
lines 53–55). Surjectivity supplies it; injectivity makes the choice unique. -/
noncomputable def unnumbered_definition_p132_l053_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s) : Fin (x.val + 1) :=
  Classical.choose (hs.2 ⟨0, by omega⟩)
noncomputable abbrev FirstIndexPreimage := unnumbered_definition_p132_l053_o01

/-- The named preimage is unique (PDF 132, lines 53–55). -/
theorem unnumbered_supporting_result_p132_l055_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s) :
    s (unnumbered_definition_p132_l053_o01 x s hs) = ⟨0, by omega⟩ ∧
      ∀ b, s b = ⟨0, by omega⟩ → b = unnumbered_definition_p132_l053_o01 x s hs := by
  have h := Classical.choose_spec (hs.2 ⟨0, by omega⟩)
  exact ⟨h, fun b hb => hs.1 b _ (hb.trans h.symm)⟩
abbrev FirstIndexPreimageSpecification := unnumbered_supporting_result_p132_l055_o01

/-- Landau's map `s₁`, fixing the first index (PDF 132, lines 67–71).
The parameter `b` is the inverse image chosen immediately above. -/
def unnumbered_definition_p132_l069_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (b n : Fin (x.val + 1)) : Fin (x.val + 1) :=
  if n = ⟨0, by omega⟩ then ⟨0, by omega⟩ else
    if n = b then s ⟨0, by omega⟩ else s n
abbrev PermutationFixingFirstIndex := unnumbered_definition_p132_l069_o01

/-- Landau's `s₂` interchanges the first index and its image (PDF 132, lines 74–80). -/
def unnumbered_definition_p132_l076_o01 (x : ChapterI.Natural)
    (a n : Fin (x.val + 1)) : Fin (x.val + 1) := swapIndex ⟨0, by omega⟩ a n
abbrev SwapFirstIndexWithImage := unnumbered_definition_p132_l076_o01

/-- Landau's `s₃` interchanges the first index and its preimage (PDF 133, lines 30–34). -/
def unnumbered_definition_p133_l032_o01 (x : ChapterI.Natural)
    (b n : Fin (x.val + 1)) : Fin (x.val + 1) := swapIndex ⟨0, by omega⟩ b n
abbrev SwapFirstIndexWithPreimage := unnumbered_definition_p133_l032_o01

/-- Landau's `s₄` fixes both endpoints and retains the interior map
(PDF 133, lines 74–77). -/
def unnumbered_definition_p133_l076_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (n : Fin (x.val + 1)) : Fin (x.val + 1) :=
  if n = ⟨0, by omega⟩ then ⟨0, by omega⟩ else
    if n = ⟨x.val, by omega⟩ then ⟨x.val, by omega⟩ else s n
abbrev PermutationFixingBothEndpoints := unnumbered_definition_p133_l076_o01

end Section8

theorem permutationFixingFirst_eq_swap (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (b : Fin (x.val + 1))
    (hb : s b = ⟨0, by omega⟩) (n : Fin (x.val + 1)) :
    Section8.unnumbered_definition_p132_l069_o01 x s b n =
      Section8.unnumbered_definition_p126_l041_o01 s ⟨0, by omega⟩ b n := by
  unfold Section8.unnumbered_definition_p132_l069_o01
    Section8.unnumbered_definition_p126_l041_o01
  rw [hb]

namespace Section8

/-- Both maps in case 3(a) are correspondences (PDF 132, line 81). -/
theorem unnumbered_supporting_result_p132_l081_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s)
    (b : Fin (x.val + 1)) (hb : s b = ⟨0, by omega⟩) :
    Correspondence (unnumbered_definition_p132_l069_o01 x s b) ∧
      Correspondence (unnumbered_definition_p132_l076_o01 x (s ⟨0, by omega⟩)) := by
  constructor
  · have he := funext (permutationFixingFirst_eq_swap x s b hb)
    rw [he]
    exact unnumbered_supporting_result_p126_l047_o01 s hs _ b
  · exact swapIndex_correspondence _ _
abbrev FirstIndexFactorMapsAreCorrespondences := unnumbered_supporting_result_p132_l081_o01

/-- The first factorization `s = s₂ ∘ s₁` (PDF 133, line 5). -/
theorem unnumbered_supporting_result_p133_l005_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s)
    (b : Fin (x.val + 1)) (hb : s b = ⟨0, by omega⟩) (n : Fin (x.val + 1)) :
    s n = unnumbered_definition_p132_l076_o01 x (s ⟨0, by omega⟩)
      (unnumbered_definition_p132_l069_o01 x s b n) := by
  by_cases hn : n = ⟨0, by omega⟩
  · subst n
    simp only [unnumbered_definition_p132_l076_o01, unnumbered_definition_p132_l069_o01, swapIndex, ite_true]
  · by_cases hnb : n = b
    · subst n
      have hne : s ⟨0, by omega⟩ ≠ (⟨0, by omega⟩ : Fin (x.val + 1)) := by
        intro h
        exact hn (hs.1 _ _ (hb.trans h.symm))
      simp only [unnumbered_definition_p132_l076_o01, unnumbered_definition_p132_l069_o01,
        swapIndex, if_neg hn, if_neg hne, hb, ite_true]
    · have hne : s n ≠ (⟨0, by omega⟩ : Fin (x.val + 1)) := by
        intro h; exact hnb (hs.1 _ _ (h.trans hb.symm))
      have hna : s n ≠ s ⟨0, by omega⟩ := fun h => hn (hs.1 _ _ h)
      simp only [unnumbered_definition_p132_l076_o01, unnumbered_definition_p132_l069_o01,
        swapIndex, if_neg hn, if_neg hnb, if_neg hne, if_neg hna]
abbrev PermutationFactorsThroughImageSwap := unnumbered_supporting_result_p133_l005_o01

/-- The third map is a correspondence (PDF 133, line 35). -/
theorem unnumbered_supporting_result_p133_l035_o01 (x : ChapterI.Natural)
    (b : Fin (x.val + 1)) : Correspondence (unnumbered_definition_p133_l032_o01 x b) :=
  swapIndex_correspondence _ _
abbrev PreimageSwapIsCorrespondence := unnumbered_supporting_result_p133_l035_o01

/-- The second factorization `s = s₁ ∘ s₃` (PDF 133, line 37). -/
theorem unnumbered_supporting_result_p133_l037_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (b : Fin (x.val + 1))
    (hb : s b = ⟨0, by omega⟩) (n : Fin (x.val + 1)) :
    s n = unnumbered_definition_p132_l069_o01 x s b
      (unnumbered_definition_p133_l032_o01 x b n) := by
  rw [permutationFixingFirst_eq_swap x s b hb]
  have he (m : Fin (x.val + 1)) :
      unnumbered_definition_p126_l041_o01 s ⟨0, by omega⟩ b m =
        s (swapIndex ⟨0, by omega⟩ b m) := by
    by_cases h : m = ⟨0, by omega⟩ <;> by_cases h' : m = b <;>
      simp_all [unnumbered_definition_p126_l041_o01, swapIndex]
  rw [he]
  exact (congrArg s (swapIndex_involutive ⟨0, by omega⟩ b n)).symm
abbrev PermutationFactorsThroughPreimageSwap := unnumbered_supporting_result_p133_l037_o01

/-- The endpoint-fixed fourth map is a correspondence (PDF 134, line 5). -/
theorem unnumbered_supporting_result_p134_l005_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s)
    (hfirst : s ⟨0, by omega⟩ = ⟨x.val, by omega⟩)
    (hlast : s ⟨x.val, by omega⟩ = ⟨0, by omega⟩) :
    Correspondence (unnumbered_definition_p133_l076_o01 x s) := by
  have he : unnumbered_definition_p133_l076_o01 x s =
      unnumbered_definition_p126_l041_o01 s ⟨0, by omega⟩ ⟨x.val, by omega⟩ := by
    funext n
    simp only [unnumbered_definition_p133_l076_o01,
      unnumbered_definition_p126_l041_o01, hfirst, hlast]
  rw [he]
  exact unnumbered_supporting_result_p126_l047_o01 s hs _ _
abbrev EndpointFixedMapIsCorrespondence := unnumbered_supporting_result_p134_l005_o01

/-- The fixed indices used in the first factorization (PDF 133, line 12). -/
theorem unnumbered_supporting_result_p133_l012_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (b : Fin (x.val + 1))
    (ha : (s ⟨0, by omega⟩).val < x.val) :
    unnumbered_definition_p132_l069_o01 x s b ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      unnumbered_definition_p132_l076_o01 x (s ⟨0, by omega⟩) ⟨x.val, by omega⟩ =
        ⟨x.val, by omega⟩ := by
  have hx := x.positive
  have hzero : (⟨x.val, by omega⟩ : Fin (x.val + 1)) ≠ ⟨0, by omega⟩ := by
    intro h; have he := congrArg Fin.val h; change x.val = 0 at he; omega
  have himage : (⟨x.val, by omega⟩ : Fin (x.val + 1)) ≠ s ⟨0, by omega⟩ := by
    intro h; have he := congrArg Fin.val h; change x.val = (s ⟨0, by omega⟩).val at he; omega
  constructor
  · simp only [unnumbered_definition_p132_l069_o01, ite_true]
  · simp only [unnumbered_definition_p132_l076_o01, swapIndex,
      if_neg hzero, if_neg himage]
abbrev FirstFactorizationFixesRequiredIndices := unnumbered_supporting_result_p133_l012_o01

/-- The preimage transposition fixes the last index in case 3(b) (PDF 133, line 44). -/
theorem unnumbered_supporting_result_p133_l044_o01 (x : ChapterI.Natural)
    (b : Fin (x.val + 1)) (hb : b.val < x.val) :
    unnumbered_definition_p133_l032_o01 x b ⟨x.val, by omega⟩ = ⟨x.val, by omega⟩ := by
  have hx := x.positive
  have hzero : (⟨x.val, by omega⟩ : Fin (x.val + 1)) ≠ ⟨0, by omega⟩ := by
    intro h; have he := congrArg Fin.val h; change x.val = 0 at he; omega
  have hlast : (⟨x.val, by omega⟩ : Fin (x.val + 1)) ≠ b := by
    intro h; have he := congrArg Fin.val h; change x.val = b.val at he; omega
  simp only [unnumbered_definition_p133_l032_o01, swapIndex, if_neg hzero, if_neg hlast]
abbrev PreimageSwapFixesLastIndex := unnumbered_supporting_result_p133_l044_o01

/-- The named image and preimage both exceed the first index in case 3
(PDF 132, line 59). -/
theorem unnumbered_supporting_result_p132_l059_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s)
    (ha : 0 < (s ⟨0, by omega⟩).val) :
    0 < (unnumbered_definition_p132_l051_o01 x s).val ∧
      0 < (unnumbered_definition_p132_l053_o01 x s hs).val := by
  refine ⟨ha, ?_⟩
  have hb := (unnumbered_supporting_result_p132_l055_o01 x s hs).1
  by_cases h : 0 < (unnumbered_definition_p132_l053_o01 x s hs).val
  · exact h
  have he : unnumbered_definition_p132_l053_o01 x s hs = ⟨0, by omega⟩ :=
    Fin.ext (by change (unnumbered_definition_p132_l053_o01 x s hs).val = 0; omega)
  rw [he] at hb
  have heq := congrArg Fin.val hb
  change (s ⟨0, by omega⟩).val = 0 at heq
  omega
abbrev ImageAndPreimageExceedFirstIndex := unnumbered_supporting_result_p132_l059_o01

end Section8
end Landau.FoundationsOfAnalysis.ChapterV
