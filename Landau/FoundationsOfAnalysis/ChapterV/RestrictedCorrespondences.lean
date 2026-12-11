import Landau.FoundationsOfAnalysis.ChapterV.FiniteCorrespondence

/-!
# Restricting a correspondence at a fixed endpoint

Source: SRC-000372, Chapter V §8, printed p. 118 (PDF 132).
The shift `s(1+n)-1` is expressed on zero-based finite indices. Its input
index increases by one and its output index decreases by one.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV
namespace Section8

/-- A permutation fixing the last index restricts to the shorter segment
(PDF 132, line 5). -/
theorem unnumbered_supporting_result_p132_l005_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s)
    (hlast : s ⟨x.val, by omega⟩ = ⟨x.val, by omega⟩) :
    ∃ t : Fin x.val → Fin x.val, Correspondence t ∧
      ∀ n : Fin x.val, (t n).val = (s ⟨n.val, by have := n.isLt; omega⟩).val := by
  have bound (n : Fin x.val) : (s ⟨n.val, by have := n.isLt; omega⟩).val < x.val := by
    have hlt := (s ⟨n.val, by have := n.isLt; omega⟩).isLt
    have hne : s ⟨n.val, by have := n.isLt; omega⟩ ≠ ⟨x.val, by omega⟩ := by
      intro h
      have he := congrArg Fin.val (hs.1 _ _ (h.trans hlast.symm))
      change n.val = x.val at he
      have := n.isLt
      omega
    have hval : (s ⟨n.val, by have := n.isLt; omega⟩).val ≠ x.val := by
      intro h; exact hne (Fin.ext h)
    omega
  let t (n : Fin x.val) : Fin x.val := ⟨_, bound n⟩
  refine ⟨t, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro n m h
    have hv := congrArg Fin.val h
    change (s ⟨n.val, by have := n.isLt; omega⟩).val =
      (s ⟨m.val, by have := m.isLt; omega⟩).val at hv
    have he := hs.1 ⟨n.val, by have := n.isLt; omega⟩
      ⟨m.val, by have := m.isLt; omega⟩ (Fin.ext hv)
    have heq := congrArg Fin.val he
    exact Fin.ext heq
  · intro m
    obtain ⟨n, hn⟩ := hs.2 ⟨m.val, by have := m.isLt; omega⟩
    have hne : n.val ≠ x.val := by
      intro h
      have he : n = ⟨x.val, by omega⟩ := Fin.ext h
      rw [he, hlast] at hn
      have heq := congrArg Fin.val hn
      change x.val = m.val at heq
      have := m.isLt
      omega
    have hlt : n.val < x.val := by have := n.isLt; omega
    have heq := congrArg Fin.val hn
    exact ⟨⟨n.val, hlt⟩, Fin.ext heq⟩
abbrev LastFixedCorrespondenceRestricts := unnumbered_supporting_result_p132_l005_o01

end Section8

theorem shiftedCorrespondence_positive (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Section8.Correspondence s)
    (hfirst : s ⟨0, by omega⟩ = ⟨0, by omega⟩) (n : Fin x.val) :
    0 < (s ⟨n.val + 1, by have := n.isLt; omega⟩).val := by
  have hne : (s ⟨n.val + 1, by have := n.isLt; omega⟩).val ≠ 0 := by
    intro h
    have he := hs.1 _ _ ((Fin.ext h).trans hfirst.symm)
    have heq := congrArg Fin.val he
    change n.val + 1 = 0 at heq
    omega
  omega

namespace Section8

/-- The shifted correspondence `s(1+n)-1` (PDF 132, line 27). -/
def unnumbered_definition_p132_l027_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (n : Fin x.val) : Fin x.val :=
  ⟨(s ⟨n.val + 1, by have := n.isLt; omega⟩).val - 1, by
    have := (s ⟨n.val + 1, by have := n.isLt; omega⟩).isLt
    have := x.positive
    omega⟩
abbrev ShiftCorrespondencePastFirstIndex := unnumbered_definition_p132_l027_o01

/-- Fixing the first index makes the shifted map a correspondence
(PDF 132, lines 27–28). -/
theorem unnumbered_supporting_result_p132_l028_o01 (x : ChapterI.Natural)
    (s : Fin (x.val + 1) → Fin (x.val + 1)) (hs : Correspondence s)
    (hfirst : s ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    Correspondence (unnumbered_definition_p132_l027_o01 x s) := by
  constructor
  · intro n m h
    have hp := shiftedCorrespondence_positive x s hs hfirst n
    have hq := shiftedCorrespondence_positive x s hs hfirst m
    have he := congrArg Fin.val h
    change (s ⟨n.val + 1, by have := n.isLt; omega⟩).val - 1 =
      (s ⟨m.val + 1, by have := m.isLt; omega⟩).val - 1 at he
    have himage : s ⟨n.val + 1, by have := n.isLt; omega⟩ =
        s ⟨m.val + 1, by have := m.isLt; omega⟩ := Fin.ext (by omega)
    have hi := congrArg Fin.val (hs.1 _ _ himage)
    change n.val + 1 = m.val + 1 at hi
    apply Fin.ext
    omega
  · intro m
    obtain ⟨n, hn⟩ := hs.2 ⟨m.val + 1, by have := m.isLt; omega⟩
    have hp : 0 < n.val := by
      by_cases h : n.val = 0
      · have he : n = ⟨0, by omega⟩ := Fin.ext h
        rw [he, hfirst] at hn
        have heq := congrArg Fin.val hn
        change 0 = m.val + 1 at heq
        omega
      · omega
    let k : Fin x.val := ⟨n.val - 1, by have := n.isLt; omega⟩
    refine ⟨k, ?_⟩
    have he : (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin (x.val + 1)) = n := by
      apply Fin.ext
      change n.val - 1 + 1 = n.val
      omega
    apply Fin.ext
    change (s ⟨k.val + 1, by have := k.isLt; omega⟩).val - 1 = m.val
    rw [he, hn]
    change m.val + 1 - 1 = m.val
    omega
abbrev ShiftedFirstFixedMapIsCorrespondence := unnumbered_supporting_result_p132_l028_o01

end Section8
end Landau.FoundationsOfAnalysis.ChapterV
