import Tao.Analysis2.Chapter06.GraphCoordinates
import Tao.Analysis1.Chapter03.Graphs

/-! PDF 154. The vertical line test and the open upper
semicircle. A pair of distinct points with the same independent
coordinate excludes any graph over that coordinate. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

theorem p154_l05 (G : Set (ℝ × ℝ)) :
    (∃! f : ℝ → ℝ, Tao.Analysis1.Chapter03.Graph f = G) ↔
      ∀ x, ∃! y, (x,y) ∈ G := by
  refine ⟨?_,Tao.Analysis1.Chapter03.exercise_3_5_10_converse G⟩
  rintro ⟨f,rfl,_⟩ x
  refine ⟨f x,⟨x,rfl⟩,?_⟩
  rintro t ⟨s,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

abbrev VerticalLineCriterion := p154_l05

theorem graphSeparation {n : ℕ} [NeZero n] {i : Fin (n+1)}
    {U : Set (RowVector n)} {g : RowVector n → ℝ} {p q : RowVector (n+1)}
    (hp : p ∈ coordinateGraph i U g) (hq : q ∈ coordinateGraph i U g)
    (he : dropCoordinate i p = dropCoordinate i q) : p = q := by
  obtain ⟨x,_,rfl⟩ := hp
  obtain ⟨y,_,rfl⟩ := hq
  simp only [dropInserted] at he
  rw [he]

theorem dropPlaneX (z : RowVector 2) : dropCoordinate (n := 1) 0 z = oneRow (z 1) := by
  ext j
  fin_cases j
  rfl

theorem dropPlaneY (z : RowVector 2) : dropCoordinate (n := 1) 1 z = oneRow (z 0) := by
  ext j
  fin_cases j
  rfl

theorem insertPlaneY (z : RowVector 1) (t : ℝ) :
    insertCoordinate 1 z t = !₂[z 0,t] := by
  apply coordinateExt 1
  · exact insertedValue 1 z t
  · intro j
    fin_cases j
    exact insertedOther 1 z t 0

def planeCircle := {z : RowVector 2 | z 0 ^ 2 + z 1 ^ 2 = 1}

theorem p154_l09 (U : Set (RowVector 1)) (g : RowVector 1 → ℝ) :
    planeCircle ≠ coordinateGraph 1 U g ∧ planeCircle ≠ coordinateGraph 0 U g := by
  constructor
  · intro he
    have hp : (!₂[0,1] : RowVector 2) ∈ planeCircle := by norm_num [planeCircle]
    have hq : (!₂[0,-1] : RowVector 2) ∈ planeCircle := by norm_num [planeCircle]
    rw [he] at hp hq
    have h := graphSeparation hp hq (by rw [dropPlaneY,dropPlaneY]; rfl)
    have hv := congrArg (fun z : RowVector 2 => z 1) h
    norm_num at hv
  · intro he
    have hp : (!₂[1,0] : RowVector 2) ∈ planeCircle := by norm_num [planeCircle]
    have hq : (!₂[-1,0] : RowVector 2) ∈ planeCircle := by norm_num [planeCircle]
    rw [he] at hp hq
    have h := graphSeparation hp hq (by rw [dropPlaneX,dropPlaneX]; rfl)
    have hv := congrArg (fun z : RowVector 2 => z 0) h
    norm_num at hv

abbrev CircleNeitherGlobalGraph := p154_l09

theorem p154_l10 :
    {z | z ∈ planeCircle ∧ 0 < z 1} =
      coordinateGraph (n := 1) 1 {x | |x 0| < 1} (fun x => Real.sqrt (1-x 0 ^ 2)) := by
  apply Subset.antisymm
  · rintro z ⟨hz,hp⟩
    change z 0 ^ 2 + z 1 ^ 2 = 1 at hz
    have hu : |z 0| < 1 := by rw [abs_lt]; constructor <;> nlinarith
    refine ⟨oneRow (z 0),hu,?_⟩
    dsimp only
    rw [insertPlaneY]
    change (!₂[z 0,Real.sqrt (1-z 0 ^ 2)] : RowVector 2) = z
    rw [show 1-z 0 ^ 2 = z 1 ^ 2 by linarith,Real.sqrt_sq hp.le]
    ext j
    fin_cases j <;> rfl
  · rintro _ ⟨x,hx,rfl⟩
    have hu := abs_lt.mp (show |x 0| < 1 from hx)
    have hp : 0 < 1-x 0 ^ 2 := by nlinarith [hu.1,hu.2]
    simp [insertPlaneY,planeCircle,Real.sq_sqrt hp.le,Real.sqrt_pos.mpr hp]

abbrev UpperSemicircleGraph := p154_l10

end

end Tao.Analysis2.Chapter06
