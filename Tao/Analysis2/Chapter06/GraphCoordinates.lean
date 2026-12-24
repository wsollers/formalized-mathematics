import Tao.Analysis2.Chapter06.ShrinkInverse
import Mathlib.Data.Fin.Tuple.Basic

/-! Graph coordinates, PDF 154–157. Select any coordinate i
as the dependent variable. Fin.succAbove enumerates the other
coordinates in their original order. Choosing Fin.last gives
the order used in Theorem 6.8.1. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {n : ℕ} [NeZero n] (i : Fin (n+1))

def dropCoordinate (y : RowVector (n+1)) : RowVector n :=
  WithLp.toLp 2 (fun j => y (i.succAbove j))

def insertCoordinate (x : RowVector n) (t : ℝ) : RowVector (n+1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t x.ofLp)

def zeroSlice (x : RowVector n) := insertCoordinate i x 0

@[simp] theorem insertedValue (x : RowVector n) (t : ℝ) :
    insertCoordinate i x t i = t := Fin.insertNth_apply_same (α := fun _ => ℝ) i t x.ofLp

@[simp] theorem insertedOther (x : RowVector n) (t : ℝ) (j : Fin n) :
    insertCoordinate i x t (i.succAbove j) = x j := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i t x.ofLp j

@[simp] theorem dropInserted (x : RowVector n) (t : ℝ) :
    dropCoordinate i (insertCoordinate i x t) = x := by
  ext j
  exact insertedOther i x t j

omit [NeZero n] in
theorem coordinateExt {x y : RowVector (n+1)}
    (h : x i = y i) (hu : ∀ j, x (i.succAbove j) = y (i.succAbove j)) : x = y := by
  ext j
  exact Fin.succAboveCases i h hu j

@[simp] theorem insertDropped (y : RowVector (n+1)) :
    insertCoordinate i (dropCoordinate i y) (y i) = y :=
  coordinateExt i (insertedValue _ _ _) (fun _ => insertedOther _ _ _ _)

theorem insertByBasisRow (x : RowVector n) (t : ℝ) :
    insertCoordinate i x t = zeroSlice i x + t • basisRow i := by
  apply coordinateExt i <;> simp [zeroSlice,basisRowValue,Fin.succAbove_ne]

theorem sliceLinear : LinearTransformation (zeroSlice i) := by
  constructor
  · intro x y
    apply coordinateExt i <;> simp [zeroSlice]
  · intro x c
    apply coordinateExt i <;> simp [zeroSlice]

theorem sliceBasis (j : Fin n) : zeroSlice i (basisRow j) = basisRow (i.succAbove j) := by
  apply coordinateExt i <;> simp [zeroSlice,basisRowValue,Fin.ne_succAbove,
    Fin.succAbove_right_injective.eq_iff]

theorem dropLinear : LinearTransformation (dropCoordinate i) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

def coordinateRow (y : RowVector (n+1)) := oneRow (y i)

omit [NeZero n] in
theorem coordinateRowLinear : LinearTransformation (coordinateRow i) := by
  constructor
  · intro u v
    ext j
    fin_cases j
    rfl
  · intro u c
    ext j
    fin_cases j
    rfl

def p154_l14 (U : Set (RowVector n)) (g : RowVector n → ℝ) :=
  (fun x => insertCoordinate i x (g x)) '' U

abbrev coordinateGraph := @p154_l14

theorem p154_l19 (S : Set (RowVector (n+1))) (U : Set (RowVector n)) :
    (∃ g, S = coordinateGraph i U g) ↔
      (∀ y ∈ S, dropCoordinate i y ∈ U) ∧
      ∀ x ∈ U, ∃! t : ℝ, insertCoordinate i x t ∈ S := by
  constructor
  · rintro ⟨g,rfl⟩
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      rwa [dropInserted]
    · intro x hx
      refine ⟨g x,⟨x,hx,rfl⟩,?_⟩
      rintro t ⟨y,hy,he⟩
      have h := congrArg (dropCoordinate i) he
      rw [dropInserted,dropInserted] at h
      subst y
      simpa using congrArg (fun z : RowVector (n+1) => z i) he.symm
  · rintro ⟨hu,h⟩
    choose! g hg using fun x hx => (h x hx).exists
    refine ⟨g,Subset.antisymm (fun y hy => ?_) ?_⟩
    · have hx := hu y hy
      have he := (h _ hx).unique (hg _ hx) (show insertCoordinate i (dropCoordinate i y)
        (y i) ∈ S by rwa [insertDropped])
      exact ⟨_,hx,by dsimp only; rw [he,insertDropped]⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hg x hx

abbrev CoordinateGraphCriterion := @p154_l19

end

end Tao.Analysis2.Chapter06
