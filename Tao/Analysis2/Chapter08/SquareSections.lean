import Tao.Analysis2.Chapter08.RiemannPartition
import Tao.Analysis2.Chapter08.IndicatorEnvelopes
import Mathlib.Tactic.FinCases

/-! §8.5. Use the same argument for the two integration orders.
The Boolean parameter is false for inner integration in y and
true for inner integration in x. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Analysis1.Chapter11
open scoped Classical ENNReal

abbrev Line := Coordinates 1
abbrev Plane := Coordinates 2

def pointInOrder (rev : Bool) (x y : Line) : Plane :=
  if rev then ![y 0,x 0] else ![x 0,y 0]

def sectionAt (rev : Bool) (E : Set Plane) (x : Line) : Set Line :=
  (pointInOrder rev x) ⁻¹' E

def spanSet (N : ℕ) := onLine (Icc (-(N:ℝ)) N)

def squareBox (N : ℕ) : BoxData 2 :=
  ⟨fun _ => -(N:ℝ),fun _ => (N:ℝ),fun _ => neg_le_self (Nat.cast_nonneg _)⟩

def squareSet (N : ℕ) := closedBox (squareBox N)

theorem pointInSquare (rev : Bool) (N : ℕ) (x y : Line) :
    pointInOrder rev x y ∈ squareSet N ↔ x ∈ spanSet N ∧ y ∈ spanSet N := by
  have h (p : Plane) : p ∈ squareSet N ↔
      p 0 ∈ Icc (-(N:ℝ)) N ∧ p 1 ∈ Icc (-(N:ℝ)) N := by
    constructor
    · intro hp
      exact ⟨⟨hp.1 0,hp.2 0⟩,hp.1 1,hp.2 1⟩
    rintro ⟨ha,hb⟩
    constructor <;> intro i <;> fin_cases i
    · exact ha.1
    · exact hb.1
    · exact ha.2
    · exact hb.2
  rw [h]
  cases rev
  · rfl
  · exact and_comm

theorem spanMeasurable (N : ℕ) : Lebesgue (spanSet N) := (p197_l39 boxCC).1
theorem squareMeasurable (N : ℕ) : Lebesgue (squareSet N) := (lemma_7_4_4_e _).2

theorem spanCost (N : ℕ) : outer (spanSet N) = ENNReal.ofReal (2 * (N:ℝ)) := by
  have h := closedIntervalCost (neg_le_self (Nat.cast_nonneg (α := ℝ) N))
  rwa [sub_neg_eq_add,← two_mul] at h

theorem spanFinite (N : ℕ) : outer (spanSet N) < ∞ :=
  (spanCost N).trans_lt ENNReal.ofReal_lt_top

theorem squareCost (N : ℕ) : outer (squareSet N) = outer (spanSet N) * outer (spanSet N) := by
  rw [squareSet,proposition_7_2_6,cost,p161_l42,spanCost]
  simp only [squareBox,sub_neg_eq_add,← two_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (N:ℝ))]

theorem squareFinite (N : ℕ) : outer (squareSet N) < ∞ := by
  rw [squareCost]
  exact ENNReal.mul_lt_top (spanFinite N) (spanFinite N)

theorem p200_l50 {E : Set Plane} {N : ℕ} (he : Lebesgue E) (hs : E ⊆ squareSet N) :
    Lebesgue (squareSet N \ E) ∧
    (outer E).toReal + (outer (squareSet N \ E)).toReal =
      (outer (spanSet N)).toReal * (outer (spanSet N)).toReal ∧
    (outer (squareSet N \ E)).toReal = 4 * (N:ℝ)^2 - (outer E).toReal := by
  have h := he (squareSet N)
  rw [inter_eq_self_of_subset_right hs] at h
  have h₁ := (lemma_7_2_5_vii hs).trans_lt (squareFinite N)
  have h₂ := (lemma_7_2_5_vii (show squareSet N \ E ⊆ squareSet N from sdiff_subset)).trans_lt
    (squareFinite N)
  have eq := congrArg ENNReal.toReal h.symm
  rw [ENNReal.toReal_add h₁.ne h₂.ne,squareCost,ENNReal.toReal_mul] at eq
  refine ⟨measurableDifference (squareMeasurable N) he,eq,?_⟩
  rw [spanCost,ENNReal.toReal_ofReal (by positivity)] at eq
  linarith

abbrev ComplementInSquare := @p200_l50

end

end Tao.Analysis2.Chapter08
