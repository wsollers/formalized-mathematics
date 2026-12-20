import Kinsey.TopologyOfSurfaces.Chapter04.Cells

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set

/-- A tetrahedral face is specified by the nonzero barycentric coordinates
at a point in its relative interior. -/
abbrev Support := Finset (Fin 4)
def tetra : Set Support := {s | s.Nonempty}
def tetraDim (s : Support) := s.card - 1

theorem tetraLayer (k : ℕ) :
    layer tetraDim tetra k = {s | s.card = k+1} ∧
    skeleton tetraDim tetra k = {s | 0 < s.card ∧ s.card ≤ k+1} := by
  constructor <;> ext s <;>
    simp only [layer,skeleton,mem_setOf_eq,tetra,tetraDim,← Finset.card_pos] <;> omega

theorem exercise_4_1_tetra_0 :
    layer tetraDim tetra 0 = {s | s.card = 1} := (tetraLayer 0).1
abbrev TetraVertices := exercise_4_1_tetra_0

theorem exercise_4_1_tetra_1 :
    layer tetraDim tetra 1 = {s | s.card = 2} := (tetraLayer 1).1
abbrev TetraEdges := exercise_4_1_tetra_1

theorem exercise_4_1_tetra_2 :
    layer tetraDim tetra 2 = {s | s.card = 3} := (tetraLayer 2).1
abbrev TetraFaces := exercise_4_1_tetra_2

theorem exercise_4_1_tetra_3 :
    layer tetraDim tetra 3 = {Finset.univ} := by
  rw [(tetraLayer 3).1]
  ext s
  change s.card = 4 ↔ s = Finset.univ
  simpa using (Finset.card_eq_iff_eq_univ (s := s))
abbrev SolidTetrahedron := exercise_4_1_tetra_3

/-- The three entries describe coordinates fixed to an endpoint or free.
The sphere has two marked points, two equatorial arcs and two caps.
The extra segment shares existing endpoints and adds only its interior. -/
abbrev BoxFace := Option Bool × Option Bool × Option Bool
inductive Joined
  | cube (face : BoxFace)
  | pole (side : Bool)
  | arc (side : Bool)
  | cap (side : Bool)
  | bridge
  deriving DecidableEq

def free : Option Bool → ℕ
  | none => 1
  | some _ => 0

def joinedDim : Joined → ℕ
  | .cube (a,b,c) => free a + free b + free c
  | .pole _ => 0
  | .arc _ | .bridge => 1
  | .cap _ => 2

def boxLayer (k : ℕ) : Set Joined :=
  {j | ∃ a b c, j = .cube (a,b,c) ∧ free a + free b + free c = k}

theorem exercise_4_1_joined_0 :
    layer joinedDim univ 0 = boxLayer 0 ∪ range Joined.pole := by
  ext j; cases j <;> simp [layer,boxLayer,joinedDim,Prod.ext_iff]
abbrev BoxCornersAndTwoPoles := exercise_4_1_joined_0

theorem exercise_4_1_joined_1 :
    layer joinedDim univ 1 = boxLayer 1 ∪ range Joined.arc ∪ {Joined.bridge} := by
  ext j; cases j <;> simp [layer,boxLayer,joinedDim,Prod.ext_iff]
abbrev BoxEdgesArcsAndBridge := exercise_4_1_joined_1

theorem exercise_4_1_joined_2 :
    layer joinedDim univ 2 = boxLayer 2 ∪ range Joined.cap := by
  ext j; cases j <;> simp [layer,boxLayer,joinedDim,Prod.ext_iff]
abbrev BoxSquaresAndHemispheres := exercise_4_1_joined_2

theorem exercise_4_1_joined_3 :
    layer joinedDim univ 3 = {Joined.cube (none,none,none)} := by
  ext j
  cases j with
  | cube f =>
    obtain ⟨a,b,c⟩ := f
    cases a <;> cases b <;> cases c <;> simp [layer,joinedDim,free]
  | _ => simp [layer,joinedDim]
abbrev OnlyBoxSolid := exercise_4_1_joined_3

theorem p065_l02 (I : Type*) (d : I → ℕ) (K : Set I) (k : ℕ) :
    skeleton d K k = ⋃ j ≤ k, layer d K j := by
  ext i
  simp only [mem_iUnion]
  exact ⟨fun h => ⟨d i,h.2,h.1,rfl⟩,fun ⟨j,hj,hi,e⟩ => ⟨hi,e.le.trans hj⟩⟩
abbrev RecoverAllLowerFaces := p065_l02

theorem figure_4_33 :
    ∃ labeling : (Bool × Bool) ≃ Fin 4,
      Finset.univ.image labeling = Finset.univ ∧
      joinedDim (.cube (none,none,some false)) = 2 ∧ tetraDim Finset.univ = 3 := by
  let e : (Bool × Bool) ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
  refine ⟨e,?_,rfl,by simp [tetraDim]⟩
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  simp
abbrev SameFourLabelsDifferentCellDimensions := figure_4_33

end Kinsey.TopologyOfSurfaces.Chapter04
