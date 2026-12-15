import Bartle.RealAnalysis.AppendixC.SmallTerms

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Chapter07 MeasureTheory Set
open scoped Classical

variable {a b ε : ℝ} {P : Panels} {U : Set ℝ}

def flag (C : Panel → Prop) (I : Panel) : ℝ := if C I then 1 else 0
def lengths (C : Panel → Prop) (P : Panels) := weighted (flag C) P

theorem weightedScale (k : Panel → ℝ) (P : Panels) (t : ℝ) :
    weighted (fun I => t * k I) P = t * weighted k P := by
  induction P with
  | nil => simp [weighted]
  | cons I P ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at *
    rw [ih, mul_add, mul_assoc]

theorem lengthsNonneg (C : Panel → Prop) (p : Chain a b P) : 0 ≤ lengths C P := by
  apply weightedNonneg p
  intro I _
  unfold flag
  split <;> norm_num

abbrev Intervals := List (ℝ × ℝ)
def cost (L : Intervals) : ℝ := (L.map fun J => J.2 - J.1).sum
def unionOf (L : Intervals) := {x | ∃ J ∈ L, x ∈ Ioo J.1 J.2}
def proper (L : Intervals) := ∀ J ∈ L, J.1 < J.2

theorem finiteVolume (L : Intervals) (h : proper L) :
    0 ≤ cost L ∧ volume (unionOf L) ≤ ENNReal.ofReal (cost L) := by
  induction L with
  | nil => simp [cost, unionOf]
  | cons J L ih =>
    obtain ⟨d, v⟩ := ih fun K i => h K (List.mem_cons_of_mem _ i)
    have z := sub_nonneg.mpr (h J (by simp)).le
    have e : unionOf (J :: L) = Ioo J.1 J.2 ∪ unionOf L := by
      ext x
      simp [unionOf, or_and_right, exists_or]
    rw [show cost (J :: L) = J.2 - J.1 + cost L by simp [cost],
      e, ENNReal.ofReal_add z d]
    refine ⟨add_nonneg z d, (measure_union_le _ _).trans ?_⟩
    rw [Real.volume_Ioo]
    exact add_le_add le_rfl v

theorem shortNodeCover (h : U.Finite) (he : 0 < ε) :
    ∃ L, proper L ∧ U ⊆ unionOf L ∧ cost L < ε := by
  induction U, h using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨[], by simp [proper], empty_subset _, by simpa [cost] using he⟩
  | @insert x U _ _ ih =>
    obtain ⟨L, h, s, w⟩ := ih (half_pos he)
    let J := (x - ε / 4, x + ε / 4)
    refine ⟨J :: L, ?_, ?_, ?_⟩
    · intro K i
      rcases List.mem_cons.mp i with rfl|i
      · dsimp [J]; linarith
      exact h K i
    · intro y hy
      rcases mem_insert_iff.mp hy with rfl|hy
      · exact ⟨J, by simp, by dsimp [J]; constructor <;> linarith⟩
      obtain ⟨K, i, k⟩ := s hy
      exact ⟨K, List.mem_cons_of_mem _ i, k⟩
    · simp only [cost, List.map_cons, List.sum_cons, J] at *
      linarith

def meets (U : Set ℝ) (I : Panel) := (U ∩ core I).Nonempty

def interiors (U : Set ℝ) (P : Panels) : Intervals :=
  P.flatMap fun I => if meets U I then [(I.l, I.r)] else []

theorem memInteriors {J : ℝ × ℝ} :
    J ∈ interiors U P ↔ ∃ I ∈ P, meets U I ∧ (I.l, I.r) = J := by
  rw [interiors, List.mem_flatMap]
  refine exists_congr fun I => and_congr_right fun _ => ?_
  split <;> simp_all [eq_comm]

theorem interiorCost (U : Set ℝ) (P : Panels) :
    cost (interiors U P) = lengths (meets U) P := by
  induction P with
  | nil => simp [cost, interiors, lengths, weighted]
  | cons I P ih =>
    by_cases e : meets U I <;>
      simp [cost, interiors, lengths, weighted, flag, e] at ih ⊢ <;> rw [ih]

theorem p361_l46 (p : Chain a b P) (s : U ⊆ Icc a b) :
    proper (interiors U P) ∧ U \ unionOf (interiors U P) ⊆ nodes P ∧
      (U \ unionOf (interiors U P)).Finite := by
  have h : U \ unionOf (interiors U P) ⊆ nodes P := by
    rintro x ⟨hx, n⟩
    rcases locate p (s hx) with k|⟨I, i, y⟩
    · exact k
    exact (n ⟨_, memInteriors.mpr ⟨I, i, ⟨x, hx, y⟩, rfl⟩, y⟩).elim
  refine ⟨?_, h, (finiteNodes P).subset h⟩
  intro J j
  obtain ⟨I, i, _, rfl⟩ := memInteriors.mp j
  exact (panelIn p I i).1

theorem p361_l47 (p : Chain a b P) (s : U ⊆ Icc a b) (h : lengths (meets U) P < ε) :
    ∃ L, proper L ∧ U ⊆ unionOf L ∧ cost L < ε := by
  obtain ⟨w, _, t⟩ := p361_l46 p s
  obtain ⟨T, ht, u, z⟩ := shortNodeCover t (sub_pos.mpr h)
  refine ⟨interiors U P ++ T, ?_, ?_, ?_⟩
  · intro J j
    exact (List.mem_append.mp j).elim (w J) (ht J)
  · intro x hx
    by_cases i : x ∈ unionOf (interiors U P)
    · obtain ⟨J, j, y⟩ := i
      exact ⟨J, List.mem_append_left _ j, y⟩
    obtain ⟨J, j, y⟩ := u ⟨hx, i⟩
    exact ⟨J, List.mem_append_right _ j, y⟩
  rw [show cost (interiors U P ++ T) = cost (interiors U P) + cost T by simp [cost],
    interiorCost]
  linarith

abbrev MissedPointsAreNodes := @p361_l46
abbrev PayForNodesFromSlack := @p361_l47

end
end Bartle.RealAnalysis.AppendixC
