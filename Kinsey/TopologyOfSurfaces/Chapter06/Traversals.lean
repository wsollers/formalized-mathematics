import Kinsey.TopologyOfSurfaces.Chapter06.Homology

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

open Chapter05
namespace CutBottle

abbrev Edge := Fin 5
abbrev Tile := Fin 3
abbrev P := false
abbrev Q := true
def ports : Links Bool Edge := ![fun _ => P,fun _ => P,id,Bool.not,id]
def words : Tile → List (Edge × Bool) :=
  ![[(0,true),(4,true),(2,false)],
    [(1,true),(3,false),(4,false)],
    [(1,false),(0,true),(3,false),(2,false)]]

theorem figure_6_9 (x : Chain Tile) : incidence ports (faces words x) = 0 := by
  apply theorem_6_10_polygon
  intro i
  refine ⟨P,?_⟩
  fin_cases i <;> simp [Walk,ports,words,P,Q]
abbrev BottleFacesClose := figure_6_9

theorem exercise_6_2_1 :
    Walk ports P [(0,true),(0,true),(1,true)] P ∧
    incidence ports (rim [(0,true),(0,true),(1,true)]) = 0 := by
  simp [Walk,rim,signed,incidence,ends,ports]
abbrev TwiceVerticalThenHorizontal := exercise_6_2_1

theorem exercise_6_2_2 :
    Walk ports Q [(3,true),(0,false)] P ∧
    incidence ports (rim [(3,true),(0,false)]) = atom P - atom Q := by
  simp [Walk,rim,signed,incidence,ends,ports,P,Q]
abbrev DiagonalThenBackwards := exercise_6_2_2

theorem exercise_6_2_3 :
    Walk ports P [(1,true),(1,true),(3,false),(2,false)] P ∧
    incidence ports (rim [(1,true),(1,true),(3,false),(2,false)]) = 0 := by
  simp [Walk,rim,signed,incidence,ends,ports,P,Q] <;> abel
abbrev DoubleHorizontalMinusDiagonal := exercise_6_2_3

theorem exercise_6_2_4 :
    faces words (atom 0 + atom 1) = atom 0 + atom 1 - atom 2 - atom 3 := by
  simp [faces,words,rim,signed] <;> abel
abbrev AddUpperFaces := exercise_6_2_4

theorem exercise_6_2_5 :
    faces words (atom 1 - atom 2) = (2 : ℤ) • atom 1 - atom 4 - atom 0 + atom 2 := by
  simp [faces,words,rim,signed] <;> abel
abbrev SubtractLowerFace := exercise_6_2_5

theorem exercise_6_2_6 :
    (0 : Chain Bool →ₗ[ℤ] Chain Empty) (atom P + (2 : ℤ) • atom Q) = 0 := rfl
abbrev VertexChainBoundary := exercise_6_2_6

/-- Coordinates ordered P,Q; a,b,c,d,e; σ,τ,ρ. -/
abbrev Pair := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ
abbrev Five := ℤ × ℤ × ℤ × ℤ × ℤ
def d : Five →ₗ[ℤ] Pair :=
  integral (fun x => let z := x.2.2.1 - x.2.2.2.1 + x.2.2.2.2; (-z,z))
    (by intros; ext <;> simp <;> omega)
def b : Triple →ₗ[ℤ] Five :=
  integral (fun x => (x.1+x.2.2,x.2.1-x.2.2,-x.1-x.2.2,-x.2.1-x.2.2,x.1-x.2.1))
    (by intros; ext <;> simp <;> omega)

-- the complex of Figure 6.9 used because of Errata Kinsey-023
theorem exercise_6_6_0_repair (p q : ℤ) :
    IsCycle (0 : Pair →ₗ[ℤ] Null) (p,q) ∧ ((p,q) ∈ LinearMap.range d ↔ p + q = 0) := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨x,h⟩
    simp [d,Prod.mk.injEq] at h
    omega
  · intro h
    exact ⟨(0,0,q,0,0),by simp [d]; omega⟩
abbrev BottleZeroGroups := exercise_6_6_0_repair

-- the complex of Figure 6.9 used because of Errata Kinsey-023
theorem exercise_6_6_1_repair (a h c j e : ℤ) :
    (IsCycle d (a,h,c,j,e) ↔ c - j + e = 0) ∧
    ((a,h,c,j,e) ∈ LinearMap.range b ↔
      c = -a ∧ j = -a + e ∧ ∃ r : ℤ, h = a - e - 2*r) := by
  constructor
  · simp [IsCycle,definition_6_8,d,Prod.ext_iff] <;> omega
  · constructor
    · rintro ⟨⟨s,t,r⟩,h'⟩
      simp [b] at h'
      exact ⟨by omega,by omega,r,by omega⟩
    · rintro ⟨ha,hj,r,hr⟩
      exact ⟨(a-r,a-r-e,r),by simp [b]; omega⟩
abbrev BottleOneGroups := exercise_6_6_1_repair

-- the complex of Figure 6.9 used because of Errata Kinsey-023
theorem exercise_6_6_2_repair :
    LinearMap.ker b = ⊥ ∧ LinearMap.range (0 : Null →ₗ[ℤ] Triple) = ⊥ := by
  refine ⟨eq_bot_iff.mpr ?_,computation_6_15_4a _⟩
  rintro ⟨s,t,r⟩ h
  simp [LinearMap.mem_ker,b,Prod.ext_iff] at h
  simp [Prod.ext_iff] <;> omega
abbrev BottleTwoGroups := exercise_6_6_2_repair

end CutBottle

abbrev Pair := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ

def splitTorus : Pair →ₗ[ℤ] Triple :=
  integral (fun x => (x.1+x.2,-(x.1+x.2),-(x.1+x.2))) (by intros; ext <;> simp <;> omega)

theorem figure_6_13 :
    splitTorus (1,0) = (1,-1,-1) ∧ splitTorus (0,1) = (1,-1,-1) ∧
    (∀ x : Pair, IsCycle splitTorus x ↔ x = (x.1,-x.1)) ∧
    LinearMap.range (0 : Null →ₗ[ℤ] Pair) = ⊥ := by
  refine ⟨by norm_num [splitTorus],by norm_num [splitTorus],?_,computation_6_15_4a _⟩
  intro x
  simp [IsCycle,definition_6_8,splitTorus,Prod.ext_iff] <;> omega
abbrev TwoTrianglesOneTopCycle := figure_6_13

theorem p131_l09 (x : Triple) :
    IsCycle (0 : Triple →ₗ[ℤ] ℤ) x ∧
    (x ∈ LinearMap.range splitTorus ↔ ∃ t : ℤ, x = (t,-t,-t)) := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.1+y.2,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(t,0),by simp [splitTorus]⟩
abbrev DiagonalTorusEdgeGroups := p131_l09

theorem p131_l16 (x : ℤ) :
    IsCycle (0 : ℤ →ₗ[ℤ] Null) x ∧ (x ∈ LinearMap.range (0 : Triple →ₗ[ℤ] ℤ) ↔ x = 0) :=
  ⟨rfl,by simp⟩
abbrev DiagonalTorusVertexGroups := p131_l16

theorem figure_6_15 :
    let L : Links Bool (Fin 4) := ![fun _ => false,fun _ => false,id,Bool.not]
    let w : Bool → List (Fin 4 × Bool) := fun t => if t then [(2,true),(3,true),(1,false)]
      else [(0,true),(2,true),(3,true),(0,false),(1,false)]
    (∀ t, faces w (atom t) = atom 2 + atom 3 - atom 1) ∧
    Homologous (faces w) (atom 2 + atom 3) (atom 1) ∧
    Homologous (incidence L) (atom true) (atom false) ∧
    Homologous (incidence L) (atom false) (atom true) := by
  dsimp only
  refine ⟨?_,⟨atom true,?_⟩,⟨atom 2,?_⟩,⟨atom 3,?_⟩⟩
  · intro t; cases t <;> simp [faces,rim,signed] <;> abel
  · simp [faces,rim,signed] <;> abel
  · simp [incidence,ends]
  · simp [incidence,ends]
abbrev ReplaceBrokenPath := figure_6_15

theorem figure_6_17 : ¬ Homologous (0 : Null →ₗ[ℤ] ℤ) 1 0 := by
  simp [Homologous,definition_6_12]
abbrev BareLoopSurvives := figure_6_17

theorem figure_6_18 : Homologous (LinearMap.id : ℤ →ₗ[ℤ] ℤ) 1 0 :=
  ⟨1,by simp⟩
abbrev FilledLoopVanishes := figure_6_18

theorem figure_6_19 {E : Type} (a b c : E) :
    Homologous (faces (fun _ : Unit => [(a,true),(c,true),(b,false),(c,false)]))
      (atom a) (atom b) :=
  ⟨atom (),by simp [faces,rim,signed] <;> abel⟩
abbrev AnnulusRimsAgree := @figure_6_19

end
end Kinsey.TopologyOfSurfaces.Chapter06
