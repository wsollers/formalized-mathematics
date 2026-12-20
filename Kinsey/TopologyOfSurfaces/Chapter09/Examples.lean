import Kinsey.TopologyOfSurfaces.Chapter09.Invariance
import Kinsey.TopologyOfSurfaces.Chapter07.Band
import Kinsey.TopologyOfSurfaces.Chapter05.Moves
import Kinsey.TopologyOfSurfaces.Chapter06.Examples
import Mathlib.Analysis.Normed.Module.Connected

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Set unitInterval Chapter03 Chapter06 CategoryTheory
open scoped ContinuousMap
noncomputable section

open Chapter05 in
theorem p190_l07 :
    (squareCensus ![0,1,2,1] ![0,0,2,2]).chi = (squareCensus ![0,1,2,1] ![0,1,0,1]).chi ∧
    Answer cylinderEdge cylinderFace Null ℤ ℤ ∧ Answer bandEdge bandFace Null ℤ ℤ :=
  ⟨exercise_5_7_cylinder.2.2.trans exercise_5_7_band.2.2.symm,exercise_6_10_4,exercise_6_10_5⟩
abbrev SameEulerAndCellularGroups := p190_l07

section Trees

/-- First coordinates measure distance on a trunk, remaining coordinates
distance on one of the two branches attached to each of four tips. -/
abbrev Trunks := Fin 6 → ℝ
abbrev Twigs := Fin 4 × Bool → ℝ

def axis {J : Type} (j : J) (s : ℝ) : J → ℝ := by
  classical
  exact fun k => if k = j then s else 0

def tree : Set (Trunks × Twigs) := {p |
  (∃ i t, t ∈ I ∧ p = (axis i t,0)) ∨
  ∃ j : Fin 4 × Bool, ∃ t ∈ I, p = (axis (Fin.castLE (by decide : 4 ≤ 6) j.1) 1,axis j t)}

private lemma scaleAxis {J : Type} (j : J) (s t : ℝ) :
    s • axis j t = axis j (s*t) := by
  classical
  ext k
  by_cases h : k = j <;> simp [axis,h]

private def branchStage (p : I × ↥tree) : ↥tree :=
  ⟨(p.2.val.1,p.1.val • p.2.val.2),by
    rcases p.2.property with ⟨i,t,ht,e⟩ | ⟨j,t,ht,e⟩
    · exact Or.inl ⟨i,t,ht,by simp [e]⟩
    · exact Or.inr ⟨j,_,unitInterval.mul_mem p.1.property ht,by simp [e,scaleAxis]⟩⟩

private def trunkStage (p : I × ↥tree) : ↥tree :=
  ⟨(p.1.val • p.2.val.1,0),by
    left
    rcases p.2.property with ⟨i,t,ht,e⟩ | ⟨j,t,ht,e⟩
    · exact ⟨i,_,unitInterval.mul_mem p.1.property ht,by simp [e,scaleAxis]⟩
    · exact ⟨Fin.castLE (by decide : 4 ≤ 6) j.1,_,p.1.property,by simp [e,scaleAxis]⟩⟩

theorem figure_9_3 : ContractibleSpace ↥tree ∧ PointGroups ↥tree := by
  let root : ↥tree := ⟨(0,0),Or.inl ⟨0,0,⟨le_rfl,zero_le_one⟩,by
    classical
    simp [show axis (0 : Fin 6) 0 = 0 by ext; simp [axis]]⟩⟩
  let bare : C(↥tree,↥tree) := ⟨fun x => trunkStage (1,x),by unfold trunkStage; fun_prop⟩
  have a : (ContinuousMap.const _ root).Homotopy bare := {
    toFun := trunkStage
    continuous_toFun := by unfold trunkStage; fun_prop
    map_zero_left := fun x => Subtype.ext (by simp [trunkStage,root])
    map_one_left := fun _ => rfl }
  have b : bare.Homotopy (ContinuousMap.id _) := {
    toFun := branchStage
    continuous_toFun := by unfold branchStage; fun_prop
    map_zero_left := fun x => Subtype.ext (by simp [branchStage,bare,trunkStage])
    map_one_left := fun x => Subtype.ext (by simp [branchStage]) }
  letI : ContractibleSpace ↥tree :=
    (contractible_iff_id_nullhomotopic _).2 ⟨root,⟨(a.trans b).symm⟩⟩
  exact ⟨inferInstance,p193_l26 _⟩
abbrev PruneFourForksThenSixArms := figure_9_3

end Trees

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def p193_l28 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousMap.const (↥(Metric.ball (0 : E) 1))
      (⟨0,Metric.mem_ball_self zero_lt_one⟩ : ↥(Metric.ball (0 : E) 1))).Homotopy
      (ContinuousMap.id _) where
  toFun p := ⟨p.1.val • p.2.val,by
    have h := Metric.mem_ball.mp p.2.property
    rw [dist_zero_right] at h
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans_lt h⟩
  continuous_toFun := by fun_prop
  map_zero_left := fun x => Subtype.ext (by simp)
  map_one_left := fun x => Subtype.ext (by simp)
abbrev RadialContraction := p193_l28

theorem p194_l02 (x : E) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace ↥(Metric.ball x r) ∧ PointGroups ↥(Metric.ball x r) := by
  letI := Metric.contractibleSpace_ball (x := x) hr
  exact ⟨inferInstance,p193_l26 _⟩
abbrev OpenBallGroups := @p194_l02

theorem p194_l03 (x : E) {r : ℝ} (hr : 0 ≤ r) :
    ContractibleSpace ↥(Metric.closedBall x r) ∧ PointGroups ↥(Metric.closedBall x r) := by
  letI := Metric.contractibleSpace_closedBall (x := x) hr
  exact ⟨inferInstance,p193_l26 _⟩
abbrev ClosedBallGroups := @p194_l03

variable (B : Type) [TopologicalSpace B]

def flatten {F : Type} [TopologicalSpace F] (c : F)
    (h : (ContinuousMap.const F c).Homotopic (ContinuousMap.id F)) :
    (B × F) ≃ₕ B where
  toFun := ContinuousMap.fst
  invFun := ⟨fun x => (x,c),continuous_id.prodMk continuous_const⟩
  left_inv := (ContinuousMap.Homotopic.refl (ContinuousMap.id B)).prodMap h
  right_inv := .refl _

abbrev Side := ↥(Icc (-1 : ℝ) 1)
def mid : Side := ⟨0,by constructor <;> norm_num⟩

def figure_9_4 : (Side × Side) ≃ₕ Side :=
  flatten Side mid ⟨{
    toFun := fun p => Icc.convexComb mid p.2 p.1
    continuous_toFun := by unfold Icc.convexComb; fun_prop
    map_zero_left := by simp
    map_one_left := by simp }⟩
abbrev HorizontalMidline := figure_9_4

theorem p194_l08 (p : Side × Side) (t : I) :
    figure_9_4 p = p.1 ∧ figure_9_4.symm (figure_9_4 p) = (p.1,mid) ∧
    (Icc.convexComb mid p.2 t).val = t.val * p.2.val := by
  exact ⟨rfl,rfl,by simp [mid]⟩
abbrev VerticalScalingFormula := p194_l08

def half : I := ⟨1/2,by constructor <;> norm_num⟩

def figure_9_5 : Cylinder ≃ₕ Circle :=
  flatten Circle half ⟨{
    toFun := fun p => Icc.convexComb half p.2 p.1
    continuous_toFun := by unfold Icc.convexComb; fun_prop
    map_zero_left := by simp
    map_one_left := by simp }⟩
abbrev CylinderMidCircle := figure_9_5

def bandCore (z : Circle) : MobiusBand :=
  ⟨(z,0),by
    obtain ⟨s,rfl⟩ := loop_surj z
    exact ⟨(s,half),by simp [sweep,height,half] <;> norm_num⟩⟩

def bandScale (p : I × MobiusBand) : MobiusBand :=
  ⟨(p.2.val.1,(p.1.val : ℂ) * p.2.val.2),by
    obtain ⟨⟨s,y⟩,he⟩ := p.2.property
    refine ⟨(s,Icc.convexComb half y p.1),?_⟩
    rw [← he]
    refine Prod.ext rfl ?_
    simp only [sweep,height,Icc.coe_convexComb,half]
    push_cast
    ring⟩

def figure_9_6 : MobiusBand ≃ₕ Circle where
  toFun := ⟨Chapter07.retract,Chapter07.figure_7_14.1⟩
  invFun := ⟨bandCore,by unfold bandCore; fun_prop⟩
  left_inv := ⟨{
    toFun := bandScale
    continuous_toFun := by unfold bandScale; fun_prop
    map_zero_left := fun p => Subtype.ext (by simp [bandScale,bandCore,Chapter07.retract])
    map_one_left := fun p => Subtype.ext (by simp [bandScale]) }⟩
  right_inv := .refl _
abbrev ShrinkTwistedFibers := figure_9_6

def p194_l13 (k : ℕ) : singular Cylinder k ≅ singular Circle k :=
  homologyIso figure_9_5 k
abbrev CylinderHasCircleGroups := p194_l13

def p194_l16 (k : ℕ) : singular MobiusBand k ≅ singular Circle k :=
  homologyIso figure_9_6 k
abbrev BandHasCircleGroups := p194_l16

def p194_l17 (k : ℕ) : singular Cylinder k ≅ singular MobiusBand k :=
  (p194_l13 k).trans (p194_l16 k).symm
abbrev BandAndCylinderGroups := p194_l17

def p194_l18 : Cylinder ≃ₕ MobiusBand := figure_9_5.trans figure_9_6.symm
abbrev SameHomotopyType := p194_l18

end
end Kinsey.TopologyOfSurfaces.Chapter09
