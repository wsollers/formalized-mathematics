import Laures.ABasicCourseInTopology.Chapter08.Golden
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The rotation groups of the icosahedron and dodecahedron are alternating on five letters:
the letters are five triples of mutually orthogonal axes. -/

namespace Laures.ABasicCourseInTopology.Chapter08
open Matrix Gold

def icosahedronVertices : List GoldPoint :=
  [((0,0),(1,0),(0,1)),((0,1),(0,0),(1,0)),((1,0),(0,1),(0,0)),
   ((0,0),(1,0),(0,-1)),((0,-1),(0,0),(1,0)),((1,0),(0,-1),(0,0)),
   ((0,0),(-1,0),(0,1)),((0,1),(0,0),(-1,0)),((-1,0),(0,1),(0,0)),
   ((0,0),(-1,0),(0,-1)),((0,-1),(0,0),(-1,0)),((-1,0),(0,-1),(0,0))]

def dodecahedronVertices : List GoldPoint :=
  [((1,0),(1,0),(1,0)),((1,0),(1,0),(-1,0)),((1,0),(-1,0),(1,0)),
   ((1,0),(-1,0),(-1,0)),((-1,0),(1,0),(1,0)),((-1,0),(1,0),(-1,0)),
   ((-1,0),(-1,0),(1,0)),((-1,0),(-1,0),(-1,0)),((0,0),(0,1),(-1,1)),
   ((-1,1),(0,0),(0,1)),((0,1),(-1,1),(0,0)),((0,0),(0,1),(1,-1)),
   ((1,-1),(0,0),(0,1)),((0,1),(1,-1),(0,0)),((0,0),(0,-1),(-1,1)),
   ((-1,1),(0,0),(0,-1)),((0,-1),(-1,1),(0,0)),((0,0),(0,-1),(1,-1)),
   ((1,-1),(0,0),(0,-1)),((0,-1),(1,-1),(0,0))]

def icosahedron : Set (Fin 3 → ℝ) := convexHull ℝ (pointSet icosahedronVertices)
def dodecahedron : Set (Fin 3 → ℝ) := convexHull ℝ (pointSet dodecahedronVertices)

/-- Both vertices of each of three orthogonal axes, in five ways. -/
def axes : Fin 5 → List GoldPoint
  | 0 => [((2,0),(0,0),(0,0)),((-2,0),(0,0),(0,0)),((0,0),(2,0),(0,0)),
        ((0,0),(-2,0),(0,0)),((0,0),(0,0),(2,0)),((0,0),(0,0),(-2,0))]
  | 1 => [((1,0),(-1,1),(0,1)),((-1,0),(1,-1),(0,-1)),((0,-1),(1,0),(-1,1)),
        ((0,1),(-1,0),(1,-1)),((1,-1),(0,-1),(1,0)),((-1,1),(0,1),(-1,0))]
  | 2 => [((0,1),(1,0),(-1,1)),((0,-1),(-1,0),(1,-1)),((-1,1),(0,-1),(1,0)),
        ((1,-1),(0,1),(-1,0)),((1,0),(1,-1),(0,-1)),((-1,0),(-1,1),(0,1))]
  | 3 => [((-1,1),(0,1),(1,0)),((1,-1),(0,-1),(-1,0)),((1,0),(-1,1),(0,-1)),
        ((-1,0),(1,-1),(0,1)),((0,-1),(1,0),(1,-1)),((0,1),(-1,0),(-1,1))]
  | 4 => [((1,0),(1,-1),(0,1)),((-1,0),(-1,1),(0,-1)),((0,1),(1,0),(1,-1)),
        ((0,-1),(-1,0),(-1,1)),((1,-1),(0,1),(1,0)),((-1,1),(0,-1),(-1,0))]

/-- One face of the icosahedron, and twice the dual coordinates. -/
def face : GoldFrame := (((0,0),(1,0),(0,1)),
   ((0,1),(0,0),(1,0)),
   ((1,0),(0,1),(0,0)))
def faceDual : GoldFrame := (((1,-1),(2,-1),(1,0)),
   ((1,0),(1,-1),(2,-1)),
   ((2,-1),(1,0),(1,-1)))
/-- The neighbours of one dodecahedral vertex, and ten times the dual coordinates. -/
def corner : GoldFrame := (((0,0),(0,1),(-1,1)),
   ((-1,1),(0,0),(0,1)),
   ((0,1),(-1,1),(0,0)))
def cornerDual : GoldFrame := (((1,-2),(1,3),(-4,3)),
   ((-4,3),(1,-2),(1,3)),
   ((1,3),(-4,3),(1,-2)))

/-- The ordered frames from a list with the inner products and orientation of a given frame. -/
def congruent (S : List GoldPoint) (b : GoldFrame) : List GoldFrame :=
  S.flatMap fun x => (S.filter fun y => dot x y = dot b.1 b.2.1).flatMap fun y =>
    (S.filter fun z => dot y z = dot b.2.1 b.2.2 ∧ dot x z = dot b.1 b.2.2 ∧
      volume (x,y,z) = volume b).map fun z => (x,y,z)

def faces : List GoldFrame := congruent icosahedronVertices face
def corners : List GoldFrame := congruent dodecahedronVertices corner

theorem mem_congruent {S : List GoldPoint} {b t : GoldFrame} : t ∈ congruent S b ↔
    t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ dot t.1 t.2.1 = dot b.1 b.2.1 ∧
      dot t.2.1 t.2.2 = dot b.2.1 b.2.2 ∧ dot t.1 t.2.2 = dot b.1 b.2.2 ∧ volume t = volume b := by
  obtain ⟨x,y,z⟩ := t
  simp only [congruent,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨x',hx,y',⟨hy,first⟩,z',⟨hz,second,third,fourth⟩,rfl,rfl,rfl⟩
    exact ⟨hx,hy,hz,first,second,third,fourth⟩
  · rintro ⟨hx,hy,hz,first,second,third,fourth⟩
    exact ⟨x,hx,y,⟨hy,first⟩,z,⟨hz,second,third,fourth⟩,rfl,rfl,rfl⟩

/-- Twice the image of a point under the rotation carrying the standard face to `t`. -/
def turn (t : GoldFrame) (v : GoldPoint) : GoldPoint := apply faceDual t v
def double (v : GoldPoint) : GoldPoint := scale (2,0) v
def unitPoints : List GoldPoint := [((1,0),(0,0),(0,0)),((0,0),(1,0),(0,0)),((0,0),(0,0),(1,0))]

instance goldFrameEquality : DecidableEq GoldFrame := instDecidableEqProd

theorem faces_distinct : faces.Nodup := by decide +kernel
theorem faces_length : faces.length = 60 := by decide +kernel
theorem icosahedron_round : ∀ v ∈ icosahedronVertices,dot v v = (2,1) := by decide +kernel
theorem dodecahedron_round : ∀ v ∈ dodecahedronVertices,dot v v = (3,0) := by decide +kernel
theorem face_members : face.1 ∈ icosahedronVertices ∧ face.2.1 ∈ icosahedronVertices ∧
    face.2.2 ∈ icosahedronVertices := by decide +kernel
theorem corner_members : corner.1 ∈ dodecahedronVertices ∧ corner.2.1 ∈ dodecahedronVertices ∧
    corner.2.2 ∈ dodecahedronVertices := by decide +kernel
theorem turn_face : ∀ v ∈ icosahedronVertices ++ dodecahedronVertices ++ unitPoints ++
    (List.finRange 5).flatMap axes,turn face v = double v := by decide +kernel
theorem turn_marks : ∀ t ∈ faces,turn t face.1 = double t.1 ∧ turn t face.2.1 = double t.2.1 ∧
    turn t face.2.2 = double t.2.2 := by decide +kernel
theorem turn_vertices : ∀ t ∈ faces,∀ v ∈ icosahedronVertices,
    ∃ w ∈ icosahedronVertices,turn t v = double w := by decide +kernel
theorem turn_dodecahedron : ∀ t ∈ faces,∀ v ∈ dodecahedronVertices,
    ∃ w ∈ dodecahedronVertices,turn t v = double w := by decide +kernel
theorem turn_axes : ∀ t ∈ faces,∀ i,∃ j,∀ v ∈ axes i,∃ w ∈ axes j,turn t v = double w := by
  decide +kernel
theorem turn_trivial : ∀ t ∈ faces,(∀ i,∀ v ∈ axes i,∃ w ∈ axes i,turn t v = double w) → t = face := by
  decide +kernel
theorem axes_disjoint : ∀ i j,∀ v ∈ axes i,v ∈ axes j → i = j := by decide +kernel
theorem turn_rigid : ∀ t ∈ faces,
    (∀ u ∈ unitPoints,∀ v ∈ unitPoints,dot (turn t u) (turn t v) = if u = v then (4,0) else (0,0)) ∧
      volume (turn t ((1,0),(0,0),(0,0)),turn t ((0,0),(1,0),(0,0)),turn t ((0,0),(0,0),(1,0))) =
        (8,0) := by decide +kernel
theorem corner_dual : ∀ v ∈ icosahedronVertices,apply cornerDual corner v = scale (10,0) v := by
  decide +kernel
theorem corner_vertices : ∀ t ∈ corners,∀ v ∈ icosahedronVertices,
    ∃ w ∈ icosahedronVertices,apply cornerDual t v = scale (10,0) w := by decide +kernel

end Laures.ABasicCourseInTopology.Chapter08
