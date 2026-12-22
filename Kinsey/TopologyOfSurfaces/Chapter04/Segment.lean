import Kinsey.TopologyOfSurfaces.Chapter04.Cells
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Metric
noncomputable section

def intervalCells : Cells (Option Bool) ℝ where
  dim
    | none => 1
    | some _ => 0
  core
    | none => Ioo (-1) 1
    | some false => {-1}
    | some true => {1}
  faces
    | none => {some false,some true}
    | some _ => ∅

private def vertexChart (a : ℝ) : ↥({a} : Set ℝ) ≃ₜ Disc 0 where
  toFun _ := ⟨0,mem_ball_self one_pos⟩
  invFun _ := ⟨a,rfl⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

private lemma vertex_data (b : Bool) : CellData intervalCells (some b) := by
  cases b <;> simp [CellData,intervalCells,closure_singleton] <;> exact ⟨vertexChart _⟩

private lemma edge_data : CellData intervalCells none := by
  let e : ℝ ≃L[ℝ] Chapter02.Point 1 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Chapter02.Point,Chapter02.p013_l25])
  have h : Ioo (-1 : ℝ) 1 = ball (0 : ℝ) 1 := by simp [Real.ball_eq_Ioo]
  refine ⟨⟨(((Homeomorph.setCongr h).trans Homeomorph.unitBall.symm).trans
    e.toHomeomorph).trans Homeomorph.unitBall⟩,toFinite _,?_,?_⟩
  · simp [intervalCells]
  · change closure (Ioo (-1 : ℝ) 1) \ Ioo (-1) 1 = _
    rw [closure_Ioo (by norm_num)]
    ext x
    simp [intervalCells]
    <;> grind

private lemma separated :
    Pairwise (fun i j => Disjoint (intervalCells.core i) (intervalCells.core j)) := by
  rintro (_ | (_ | _)) (_ | (_ | _)) h <;> simp [intervalCells,disjoint_left] at *
    <;> grind

theorem figure_4_1_segment :
    CellComplex intervalCells univ ∧ Realization intervalCells univ = Icc (-1) 1 := by
  have data (i : Option Bool) : CellData intervalCells i := by
    cases i with
    | none => exact edge_data
    | some b => exact vertex_data b
  have hc : CellComplex intervalCells univ :=
    ⟨finite_univ,fun i _ => ⟨data i,fun j _ => data j,separated.set_pairwise _⟩,
      fun _ _ => subset_univ _,separated.set_pairwise _⟩
  refine ⟨hc,Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i,⟨_,hi⟩,_⟩ := (p064_l16 _ hc x).mp hx
    rcases i with _ | (_ | _) <;> simp [intervalCells] at hi ⊢ <;> grind
  · intro x hx
    refine mem_iUnion₂.mpr ⟨none,mem_univ _,?_⟩
    change x ∈ closure (Ioo (-1 : ℝ) 1)
    rwa [closure_Ioo (by norm_num)]
abbrev SegmentWithItsTwoEndpointCells := figure_4_1_segment

theorem p064_l20_counterexample :
    CellComplex intervalCells univ ∧
    ¬ FaceClosed intervalCells (ExactSkeleton intervalCells univ 1) ∧
    some false ∉ ⋃ k : ℕ, ExactSkeleton intervalCells univ (k+1) := by
  have h := layer_obstruction intervalCells figure_4_1_segment.1
    (i := none) (j := some false) (mem_univ _) (Or.inl rfl)
  exact ⟨figure_4_1_segment.1,h.1,h.2 rfl⟩
abbrev ExactLayersLoseFacesAndZero := p064_l20_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter04
