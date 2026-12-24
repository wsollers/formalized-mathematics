import Tao.Analysis2.Chapter07.OuterProperties
import Mathlib.Data.Fin.Tuple.Basic

/-! Exercise 7.2.2, PDF 168. Multiply the widths of concatenated
boxes. Take infima one factor at a time. If a factor has infinite outer
measure, take its infimum first so the fixed multiplier stays finite. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n m k : ℕ}

def paired (A : Set (Coordinates n)) (B : Set (Coordinates m)) :
    Set (Coordinates (n+m)) := {z | ∃ x ∈ A, ∃ y ∈ B, Fin.append x y = z}

def pairBox (A : BoxData n) (B : BoxData m) : BoxData (n+m) :=
  ⟨Fin.append A.lo B.lo,Fin.append A.hi B.hi,by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using A.ordered j
    · intro j
      simpa using B.ordered j⟩

theorem pairCost (A : BoxData n) (B : BoxData m) :
    cost (pairBox A B) = cost A * cost B := by
  have eq : boxVolume (pairBox A B) = boxVolume A * boxVolume B := by
    simp only [boxVolume,definition_7_2_1_volume,pairBox,Fin.prod_univ_add,
      Fin.append_left,Fin.append_right]
  rw [cost,eq,ENNReal.ofReal_mul (boxVolume_nonneg A)]
  rfl

theorem productBoxes (A : BoxData n) (B : BoxData m) :
    outer (paired (inside A) (inside B)) ≤ cost A * cost B := by
  rw [← pairCost]
  apply outer_le_single
  rintro _ ⟨x,hx,y,hy,rfl⟩ i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [pairBox] using hx j
  · intro j
    simpa [pairBox] using hy j

theorem boundByBoxes (A : Set (Coordinates n)) (S : Set (Coordinates k))
    (T : BoxData n → Set (Coordinates k))
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bound : ∀ B, outer (T B) ≤ cost B * c)
    (cover : ∀ {J : Type} (U : J → BoxData n), Covers U A → S ⊆ ⋃ j, T (U j)) :
    outer S ≤ outer A * c := by
  have each {J : Type} [Countable J] (U : J → BoxData n) (hU : Covers U A) :
      outer S ≤ (∑' j, cost (U j)) * c := by
    rw [← ENNReal.tsum_mul_right]
    exact (lemma_7_2_5_vii (cover U hU)).trans
      ((lemma_7_2_5_x _).trans (ENNReal.tsum_le_tsum fun j => bound _))
  by_cases hz : c = 0
  · obtain ⟨_,J,hJ,U,hU,rfl⟩ := p162_l53 A
    simpa only [hz,mul_zero] using each U hU
  apply (ENNReal.div_le_iff hz hc).mp
  exact le_outer fun U hU => (ENNReal.div_le_iff hz hc).mpr (each U hU)

theorem productCoverLeft {A : Set (Coordinates n)} {B : Set (Coordinates m)}
    {J : Type} (U : J → BoxData n) (hU : Covers U A) :
    paired A B ⊆ ⋃ j, paired (inside (U j)) B := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hU hx)
  exact mem_iUnion.mpr ⟨j,x,hj,y,hy,rfl⟩

theorem productCoverRight {A : Set (Coordinates n)} {B : Set (Coordinates m)}
    {J : Type} (U : J → BoxData m) (hU : Covers U B) :
    paired A B ⊆ ⋃ j, paired A (inside (U j)) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hU hy)
  exact mem_iUnion.mpr ⟨j,x,hx,y,hj,rfl⟩

theorem exercise_7_2_2 (A : Set (Coordinates n)) (B : Set (Coordinates m)) :
    outer (paired A B) ≤ outer A * outer B := by
  by_cases hb : outer B ≠ ∞
  · apply boundByBoxes A _ (fun C => paired (inside C) B) hb _ productCoverLeft
    intro C
    rw [mul_comm]
    exact boundByBoxes B _ (fun D => paired (inside C) (inside D))
      ENNReal.ofReal_ne_top (fun D => by rw [mul_comm]; exact productBoxes C D) productCoverRight
  by_cases ha : outer A ≠ ∞
  · rw [mul_comm]
    apply boundByBoxes B _ (fun D => paired A (inside D)) ha _ productCoverRight
    intro D
    rw [mul_comm]
    exact boundByBoxes A _ (fun C => paired (inside C) (inside D))
      ENNReal.ofReal_ne_top (fun C => productBoxes C D) productCoverLeft
  simp [not_ne_iff.mp ha,not_ne_iff.mp hb]

abbrev ProductOuterBound := @exercise_7_2_2

theorem p168_l14 (c : ℝ≥0∞) :
    (0 < c → c * ∞ = ∞ ∧ ∞ * c = ∞) ∧
    (0 : ℝ≥0∞) * ∞ = 0 ∧ ∞ * (0 : ℝ≥0∞) = 0 := by
  refine ⟨fun h => ?_,zero_mul _,mul_zero _⟩
  exact ⟨ENNReal.mul_top h.ne',ENNReal.top_mul h.ne'⟩

abbrev InfiniteProductConvention := p168_l14

end

end Tao.Analysis2.Chapter07
