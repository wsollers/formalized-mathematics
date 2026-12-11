import Landau.FoundationsOfAnalysis.ChapterV.AbsoluteValue

/-!
# Finite correspondences

Source: SRC-000372, Chapter V §8, printed p. 112 (PDF 126).
The indices are Landau's positive naturals. `Fin` is used only inside the
cardinality proof; index `i` corresponds to the positive natural `i + 1`.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def InitialSegment (x : ChapterI.Natural) := {n : ChapterI.Natural // n ≤ x}

namespace Section8

/-- Landau's unnumbered terminology, printed p. 112 (PDF 126, lines 14–15). -/
def unnumbered_definition_p126_l014_o01 {α β : Type} (f : α → β) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b)
abbrev Correspondence := @unnumbered_definition_p126_l014_o01

end Section8

def segmentOfFin (x : ChapterI.Natural) (i : Fin x.val) : InitialSegment x :=
  ⟨⟨i.val + 1, by omega⟩, (ChapterI.le_iff_val _ _).mpr (by
    change i.val + 1 ≤ x.val
    have := i.isLt
    omega)⟩

def segmentToFin (x : ChapterI.Natural) (n : InitialSegment x) : Fin x.val :=
  ⟨n.val.val - 1, by
    have := n.val.positive
    have := (ChapterI.le_iff_val _ _).mp n.property
    omega⟩

theorem segmentOfFin_toFin (x : ChapterI.Natural) (n : InitialSegment x) :
    segmentOfFin x (segmentToFin x n) = n := by
  apply Subtype.ext
  apply ChapterI.natural_ext
  have := n.val.positive
  change n.val.val - 1 + 1 = n.val.val
  omega

theorem segmentToFin_ofFin (x : ChapterI.Natural) (i : Fin x.val) :
    segmentToFin x (segmentOfFin x i) = i := by
  apply Fin.ext
  change i.val + 1 - 1 = i.val
  omega

/-- Removing the image of the last index reduces both finite domains by one. -/
theorem fin_injection_bound {n m : Nat} (f : Fin n → Fin m)
    (hf : ∀ a b, f a = f b → a = b) : n ≤ m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ (f ⟨0, by omega⟩).isLt)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, by omega⟩
      let lift (i : Fin n) : Fin (n + 1) := ⟨i.val, by have := i.isLt; omega⟩
      have hn (i : Fin n) : (f (lift i)).val ≠ (f last).val := by
        intro he
        have he' := congrArg Fin.val (hf _ _ (Fin.ext he))
        have := i.isLt
        change i.val = n at he'
        omega
      let g (i : Fin n) : Fin m :=
        ⟨if (f (lift i)).val < (f last).val then (f (lift i)).val else (f (lift i)).val - 1, by
          have := (f (lift i)).isLt
          have := (f last).isLt
          have := hn i
          split <;> omega⟩
      have hg : ∀ a b, g a = g b → a = b := by
        intro a b he
        have hv := congrArg Fin.val he
        have ha := hn a
        have hb := hn b
        change (if (f (lift a)).val < (f last).val then (f (lift a)).val else (f (lift a)).val - 1) =
          (if (f (lift b)).val < (f last).val then (f (lift b)).val else (f (lift b)).val - 1) at hv
        have heq : (f (lift a)).val = (f (lift b)).val := by split at hv <;> split at hv <;> omega
        have hv' := congrArg (fun i : Fin (n + 1) => i.val) (hf _ _ (Fin.ext heq))
        exact Fin.ext hv'
      have := ih g hg
      omega

theorem theorem_274 (x y : ChapterI.Natural) (hxy : x < y) :
    ¬ ∃ f : InitialSegment x → InitialSegment y, Section8.Correspondence f := by
  classical
  rintro ⟨f, _, hs⟩
  let g (b : InitialSegment y) : InitialSegment x := Classical.choose (hs b)
  have hg (b : InitialSegment y) : f (g b) = b := Classical.choose_spec (hs b)
  let k (i : Fin y.val) : Fin x.val := segmentToFin x (g (segmentOfFin y i))
  have hk : ∀ a b, k a = k b → a = b := by
    intro a b he
    have he' := congrArg (segmentOfFin x) he
    change segmentOfFin x (segmentToFin x _) = segmentOfFin x (segmentToFin x _) at he'
    rw [segmentOfFin_toFin, segmentOfFin_toFin] at he'
    have he'' := congrArg f he'
    rw [hg, hg] at he''
    have := congrArg (segmentToFin y) he''
    simpa only [segmentToFin_ofFin] using this
  have := fin_injection_bound k hk
  have := (ChapterI.lt_iff_val x y).mp hxy
  omega
abbrev UnequalInitialSegmentsHaveNoBijection := theorem_274

end Landau.FoundationsOfAnalysis.ChapterV
