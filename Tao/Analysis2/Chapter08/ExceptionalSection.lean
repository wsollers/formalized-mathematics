import Tao.Analysis2.Chapter08.AlmostEveryOperations
import Tao.Analysis2.Chapter08.SquareSections
import Tao.Analysis2.Chapter07.ProductEquality

/-! Remark 8.5.2, PDF 199. The sign function on the vertical axis
is zero almost everywhere in the plane. On the exceptional section
its absolute value is one off the origin. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

def axisSign (p : Plane) : ℝ :=
  if p 0 = 0 then (if 0 < p 1 then 1 else if p 1 < 0 then -1 else 0) else 0

theorem verticalNull : outer {p : Plane | p 0 = 0} = 0 := by
  have hs : {p : Plane | p 0 = 0} ⊆ paired ({0} : Set Line) (univ : Set Line) := by
    intro p hp
    refine ⟨0,rfl,fun _ => p 1,mem_univ _,?_⟩
    funext i
    fin_cases i
    · exact (show p 0 = 0 from hp).symm
    · rfl
  have h := lemma_7_2_5_vii hs
  rw [p168_l16,p167_l23,zero_mul] at h
  exact le_antisymm h bot_le

theorem p199_l57 :
    AlmostEvery univ (fun p => axisSign p = 0) ∧
    RealIntegrable univ axisSign ∧ realIntegral univ axisSign = 0 := by
  have hs : {p ∈ univ | ¬ axisSign p = 0} ⊆ {p : Plane | p 0 = 0} := by
    intro p hp
    exact Classical.byContradiction fun h => hp.2 (if_neg h)
  have hz : AlmostEvery univ (fun p => axisSign p = 0) :=
    le_antisymm ((lemma_7_2_5_vii hs).trans_eq verticalNull) bot_le
  obtain ⟨hi,he⟩ := p196_l20 (g := axisSign) (integrableZero p171_l33.2)
    (aeConsequence hz fun _ _ h => h.symm)
  exact ⟨hz,hi,he.trans (realIntegralZero p171_l33.2)⟩

abbrev VerticalSignIntegral := p199_l57

theorem p199_l60 (x : Line) :
    RealIntegrable univ (fun y : Line => axisSign ![x 0,y 0]) ↔ x 0 ≠ 0 := by
  constructor
  · intro hi hx
    let g (y : Line) := ENNReal.ofReal |axisSign ![x 0,y 0]|
    have hs : {y ∈ univ | ¬ g y = 1} ⊆ ({0} : Set Line) := by
      intro y hy
      have h₀ : y 0 = 0 := by
        rcases lt_trichotomy (y 0) 0 with h|h|h
        · exact (hy.2 (by simp [g,axisSign,hx,h,not_lt.mpr h.le])).elim
        · exact h
        exact (hy.2 (by simp [g,axisSign,hx,h])).elim
      show y = 0
      funext i
      rw [Subsingleton.elim i 0]
      exact h₀
    have h : AlmostEvery univ (fun y => g y = 1) :=
      le_antisymm ((lemma_7_2_5_vii hs).trans_eq (p167_l23 0)) bot_le
    have he := proposition_8_2_6_d (g := fun _ => 1) p171_l33.2 h
    have ht : outer (univ : Set Line) = ∞ := by simpa [outerLine,onLine] using example_7_2_8
    rw [p159_l11_constructed p171_l33.2,ht] at he
    exact (realCriterion.mp hi).2.ne he
  · intro hx
    have he : (fun y : Line => axisSign ![x 0,y 0]) = fun _ => 0 := by
      funext y
      simp [axisSign,hx]
    rw [he]
    exact integrableZero p171_l33.2

abbrev VerticalSignSectionCriterion := p199_l60

end

end Tao.Analysis2.Chapter08
