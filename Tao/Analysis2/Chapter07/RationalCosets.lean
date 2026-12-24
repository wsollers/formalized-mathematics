import Tao.Analysis2.Chapter07.OuterOnLine
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Real.Sqrt

/-! Proposition 7.3.1, PDF 169. Quotient the line by rational
differences. Select one point in the unit interval from each coset. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function

def p169_l14 (x : ℝ) : Set ℝ := {y | ∃ q : ℚ, y = x + q}
abbrev rationalCoset := p169_l14

def p169_l27 := range rationalCoset
abbrev RationalCosets := p169_l27

theorem p169_l17 : rationalCoset (Real.sqrt 2) ∈ RationalCosets ∧
    rationalPoints = rationalCoset 0 := by
  refine ⟨⟨_,rfl⟩,?_⟩
  ext y
  simp [rationalPoints,rationalCoset,p169_l14,eq_comm]

abbrev CosetExamples := p169_l17

theorem sameCoset {x y : ℝ} (q : ℚ) (h : x - y = q) :
    rationalCoset x = rationalCoset y := by
  ext z
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨q+a,by push_cast; linarith⟩
  · rintro ⟨a,ha⟩
    exact ⟨a-q,by push_cast; linarith⟩

theorem p169_l18 : rationalCoset 2 = rationalCoset 0 := sameCoset 2 (by norm_num)

abbrev DifferentCosetNames := p169_l18

theorem p169_l20 {x y z : ℝ} (hx : z ∈ rationalCoset x) (hy : z ∈ rationalCoset y) :
    x - y ∈ rationalPoints ∧ rationalCoset x = rationalCoset y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have he : x-y = ((b-a:ℚ) : ℝ) := by push_cast; linarith
  exact ⟨⟨b-a,he.symm⟩,sameCoset _ he⟩

abbrev OverlappingCosetsEqual := @p169_l20

theorem p169_l22 (x y : ℝ) :
    rationalCoset x = rationalCoset y ∨ Disjoint (rationalCoset x) (rationalCoset y) := by
  by_cases he : rationalCoset x = rationalCoset y
  · exact .inl he
  · exact .inr (disjoint_left.mpr fun _ hx hy => he (p169_l20 hx hy).2)

abbrev CosetDichotomy := p169_l22

theorem p169_l23 (A : RationalCosets) : ∃ x : ℝ, x ∈ A.val ∩ Icc 0 1 := by
  rcases A with ⟨_,x,rfl⟩
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show -x < 1 - x by linarith)
  exact ⟨x+q,⟨q,rfl⟩,by linarith,by linarith⟩

abbrev CosetMeetsUnitInterval := p169_l23

def selector (s : RationalCosets → ℝ) := ∀ A, s A ∈ A.val ∩ Icc 0 1

theorem p169_l29 : ∃ s, selector s := Classical.axiomOfChoice p169_l23

abbrev RationalCosetChoice := p169_l29

def p169_l31 (s : RationalCosets → ℝ) : Set ℝ := range s
abbrev transversal := p169_l31

theorem selectedRange {s} (hs : selector s) : transversal s ⊆ Icc 0 1 := by
  rintro _ ⟨A,rfl⟩
  exact (hs A).2

theorem cosetAtMember (A : RationalCosets) {x} (hx : x ∈ A.val) :
    A.val = rationalCoset x := by
  rcases A with ⟨_,y,rfl⟩
  exact (p169_l20 hx (show x ∈ rationalCoset x from ⟨0,by simp⟩)).2

end

end Tao.Analysis2.Chapter07
