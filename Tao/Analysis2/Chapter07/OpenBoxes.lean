import Tao.Analysis2.Chapter07.MeasureGoal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Linarith

/-! Section 7.2, PDF 161. A box is specified by its ordered
endpoints. A collapsed side is permitted. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ}

structure definition_7_2_1 (n : ℕ) where
  lo : Coordinates n
  hi : Coordinates n
  ordered : lo ≤ hi

abbrev BoxData := definition_7_2_1

def inside (B : BoxData n) : Set (Coordinates n) :=
  {x | ∀ i, x i ∈ Ioo (B.lo i) (B.hi i)}

def closedBox (B : BoxData n) : Set (Coordinates n) := Icc B.lo B.hi

def definition_7_2_1_volume (B : BoxData n) : ℝ := ∏ i, (B.hi i - B.lo i)
abbrev boxVolume (B : BoxData n) : ℝ := definition_7_2_1_volume B

def cost (B : BoxData n) : ℝ≥0∞ := ENNReal.ofReal (boxVolume B)

theorem boxVolume_nonneg (B : BoxData n) : 0 ≤ boxVolume B :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr (B.ordered i)

def unitBox (n : ℕ) : BoxData n := ⟨0,1,fun _ => zero_le_one⟩

theorem p161_l36 (n : ℕ) :
    inside (unitBox n) = {x | ∀ i, 0 < x i ∧ x i < 1} ∧ boxVolume (unitBox n) = 1 := by
  exact ⟨rfl,by simp [boxVolume,definition_7_2_1_volume,unitBox]⟩

abbrev OpenUnitCube := p161_l36

theorem p161_l37 (B : BoxData 1) :
    inside B = (fun x : Coordinates 1 => x 0) ⁻¹' Ioo (B.lo 0) (B.hi 0) ∧
      boxVolume B = B.hi 0 - B.lo 0 := by
  refine ⟨?_,Fin.prod_univ_one _⟩
  ext x
  exact ⟨fun h => h 0,fun h i => by simpa [Subsingleton.elim i 0] using
    (show x 0 ∈ Ioo (B.lo 0) (B.hi 0) from h)⟩

abbrev IntervalBox := p161_l37

theorem p161_l38 (B : BoxData n) : IsOpen (inside B) := by
  have eq : inside B = ⋂ i, (fun x : Coordinates n => x i) ⁻¹' Ioo (B.lo i) (B.hi i) := by
    ext x
    simp [inside]
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

abbrev OpenBoxIsOpen := @p161_l38

theorem p161_l39 (B : BoxData n) {i} (he : B.hi i = B.lo i) :
    inside B = ∅ ∧ boxVolume B = 0 := by
  constructor
  · refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact (lt_trans (hx i).1 (hx i).2).ne he.symm
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr he)

abbrev DegenerateOpenBox := @p161_l39

theorem p161_l42 (B : BoxData 2) :
    boxVolume B = (B.hi 0 - B.lo 0) * (B.hi 1 - B.lo 1) :=
  Fin.prod_univ_two _

abbrev RectangleArea := p161_l42

theorem inside_subset (B : BoxData n) : inside B ⊆ closedBox B :=
  fun _ hx => ⟨fun i => (hx i).1.le,fun i => (hx i).2.le⟩

def shiftBox (x : Coordinates n) (B : BoxData n) : BoxData n :=
  ⟨x + B.lo,x + B.hi,fun i => add_le_add_right (B.ordered i) (x i)⟩

theorem shiftInside (x : Coordinates n) (B : BoxData n) :
    inside (shiftBox x B) = translate x (inside B) := by
  ext y
  constructor
  · intro hy
    refine ⟨y-x,fun i => ?_,add_sub_cancel _ _⟩
    have h : x i + B.lo i < y i ∧ y i < x i + B.hi i := hy i
    change B.lo i < y i - x i ∧ y i - x i < B.hi i
    constructor <;> linarith
  · rintro ⟨z,hz,rfl⟩ i
    exact ⟨add_lt_add_right (hz i).1 _,add_lt_add_right (hz i).2 _⟩

theorem shiftVolume (x : Coordinates n) (B : BoxData n) :
    boxVolume (shiftBox x B) = boxVolume B := by
  simp [boxVolume,definition_7_2_1_volume,shiftBox]

end

end Tao.Analysis2.Chapter07
