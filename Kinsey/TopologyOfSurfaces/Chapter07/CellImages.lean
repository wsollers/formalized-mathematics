import Kinsey.TopologyOfSurfaces.Chapter07.Cellular
import Kinsey.TopologyOfSurfaces.Chapter06.Examples
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Sign

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Chapter06 Matrix
noncomputable section

abbrev Rim := {p : ℝ × ℝ // p.1^2 + p.2^2 = 1}

def quarter : Rim ≃ₜ Rim where
  toFun p := ⟨(-p.val.2,p.val.1),by simpa [add_comm] using p.property⟩
  invFun p := ⟨(p.val.2,-p.val.1),by simpa [add_comm] using p.property⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem figure_7_2 :
    let Q : Rim := ⟨(1,0),by norm_num⟩
    (quarter Q).val = (0,1) ∧ (quarter Q).val.2 ≠ 0 ∧
    quarter '' {p | 0 < p.val.2} = {p | p.val.1 < 0} ∧
    quarter '' {p | p.val.2 < 0} = {p | 0 < p.val.1} := by
  refine ⟨by simp [quarter],one_ne_zero,?_,?_⟩ <;>
    ext p <;> rw [Homeomorph.image_eq_preimage_symm] <;> simp [quarter]
abbrev HalfCirclesTurnIntoSideArcs := figure_7_2

def axisPiece (a b : ℝ) : Set Rim :=
  {p | Real.sign p.val.1 = a ∧ Real.sign p.val.2 = b}

theorem figure_7_4 (a b : ℝ) :
    quarter '' axisPiece a b = axisPiece (-b) a := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext p
  change (Real.sign p.val.2 = a ∧ Real.sign (-p.val.1) = b) ↔ _
  simp [axisPiece,Real.sign_neg,neg_eq_iff_eq_neg,and_comm]
abbrev QuarterCirclePartitionPermuted := figure_7_4

abbrev Plane := ℝ × ℝ
def side (a b : Plane) := (fun t : ℝ => ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)) '' Ioo 0 1
def D : Plane := (1,0)
def E : Plane := (0,1)
def F : Plane := (0,0)
def flatten (p : Plane) := p.1-p.2

theorem figure_7_5 :
    Continuous flatten ∧ flatten D = 1 ∧ flatten E = -1 ∧ flatten F = 0 ∧
    flatten '' side F D = Ioo 0 1 ∧ flatten '' side E F = Ioo (-1) 0 ∧
    flatten '' side E D = Ioo (-1) 1 ∧
    ¬ (flatten '' side E D ⊆ Icc (-1) 0 ∨ flatten '' side E D ⊆ Icc 0 1) := by
  have e : flatten '' side E D = Ioo (-1) 1 := by
    rw [side,image_image]
    ext t
    simp only [mem_image,mem_Ioo,flatten,D,E]
    constructor
    · rintro ⟨s,⟨a,b⟩,rfl⟩; constructor <;> linarith
    · rintro ⟨a,b⟩; exact ⟨(1+t)/2,⟨by linarith,by linarith⟩,by ring⟩
  refine ⟨by unfold flatten; fun_prop,by norm_num [flatten,D],by norm_num [flatten,E],
    by norm_num [flatten,F],?_,?_,e,?_⟩
  · simp [side,flatten,F,D,image_image]
  · rw [side,image_image]
    ext t
    simp only [mem_image,mem_Ioo,flatten,E,F]
    constructor
    · rintro ⟨s,⟨a,b⟩,rfl⟩; constructor <;> linarith
    · rintro ⟨a,b⟩; exact ⟨1+t,⟨by linarith,by linarith⟩,by ring⟩
  · rw [e]
    rintro (h|h)
    · exact (by norm_num : ¬ (1/2 : ℝ) ≤ 0) (h (show (1/2 : ℝ) ∈ Ioo (-1) 1 by norm_num)).2
    · exact (by norm_num : ¬ (0 : ℝ) ≤ -1/2) (h (show (-1/2 : ℝ) ∈ Ioo (-1) 1 by norm_num)).1
abbrev TwoTargetEdgesNeeded := figure_7_5

theorem figure_7_6 :
    Continuous (Prod.fst : Plane → ℝ) ∧ D.1 = 1 ∧ E.1 = 0 ∧ F.1 = 0 ∧
    Prod.fst '' side F D = Ioo 0 1 ∧ Prod.fst '' side E D = Ioo 0 1 ∧
    Prod.fst '' side E F = {0} ∧
    Prod.fst '' {p : Plane | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1} = Ioo 0 1 := by
  refine ⟨continuous_fst,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · simp [side,F,D,image_image]
  · simp [side,E,D,image_image]
  · rw [side,image_image]
    simpa [E,F] using (Set.nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1)).image_const (0:ℝ)
  · ext t
    constructor
    · rintro ⟨⟨x,y⟩,⟨a,b,c⟩,rfl⟩
      exact ⟨a,lt_of_le_of_lt (le_add_of_nonneg_right b.le) c⟩
    · rintro ⟨a,b⟩
      exact ⟨(t,(1-t)/2),⟨a,by dsimp; linarith,by dsimp; linarith⟩,rfl⟩
abbrev OneTargetEdgeSuffices := figure_7_6

def squashEdges : Triple →ₗ[ℤ] ℤ :=
  integral (fun x => x.2.1-x.2.2) (by intros; simp; omega)
def squashCorners : Triple →ₗ[ℤ] Pair :=
  integral (fun x => (x.1+x.2.1,x.2.2)) (by intros; simp; omega)

theorem example_7_4 (l m n : ℤ) :
    (0 : ℤ →ₗ[ℤ] Null) n = 0 ∧
    squashEdges (l,m,n) = m-n ∧ squashCorners (l,m,n) = (l+m,n) ∧
    squashEdges (l,m,n) = l * 0 + m * 1 + n * (-1) ∧
    (squashCorners (l,m,n) = l • ((1,0) : Pair) + m • ((1,0) : Pair) + n • ((0,1) : Pair)) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;> simp [squashEdges,squashCorners,Prod.ext_iff] <;> ring
abbrev ProjectTriangleChains := example_7_4

theorem p156_l17 (l m n : ℤ) :
    (!![0,1,-1] : Matrix (Fin 1) (Fin 3) ℤ) *ᵥ ![l,m,n] = ![squashEdges (l,m,n)] ∧
    (!![1,1,0;0,0,1] : Matrix (Fin 2) (Fin 3) ℤ) *ᵥ ![l,m,n] = ![l+m,n] ∧
    (!![0,0,1;1,1,0] : Matrix (Fin 2) (Fin 3) ℤ) *ᵥ ![l,m,n] = ![n,l+m] := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [Matrix.mulVec,Matrix.vec3_dotProduct,squashEdges] <;> ring
abbrev MatricesAndOrderOfEndpoints := p156_l17

def turn (x : Four) : Four := ((x.2.2,x.1.1),(x.1.2,x.2.1))
def clockwise : Four →ₗ[ℤ] Four := integral turn (by intros; rfl)

theorem exercise_7_1_0 (a b c d : ℤ) :
    clockwise ((a,b),(c,d)) = ((d,a),(b,c)) ∧
    clockwise (clockwise (clockwise (clockwise ((a,b),(c,d))))) = ((a,b),(c,d)) := ⟨rfl,rfl⟩
abbrev SquareVertexRotation := exercise_7_1_0

def squareEnds : Four →ₗ[ℤ] Four := clockwise - LinearMap.id

theorem exercise_7_1_1 (a b c d : ℤ) :
    let x : Four := ((a,b),(c,d))
    clockwise x = ((d,a),(b,c)) ∧ squareEnds (clockwise x) = clockwise (squareEnds x) := by
  refine ⟨rfl,?_⟩
  simp [squareEnds]
abbrev SquareDirectedEdgeRotation := exercise_7_1_1

theorem exercise_7_1_2 (n : ℤ) :
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ) n = n ∧ clockwise ((n,n),(n,n)) = ((n,n),(n,n)) := ⟨rfl,rfl⟩
abbrev SquareFaceRotation := exercise_7_1_2

abbrev sumPair := total
def squeeze : Triple →ₗ[ℤ] ℤ := integral (fun x => x.1+x.2.1) (by intros; simp; omega)

theorem exercise_7_2_0 (p q : ℤ) :
    sumPair (p,q) = p+q ∧ sumPair (cylinderEdge (0,0,q)) = 0 := by
  simp [sumPair,total,cylinderEdge]
abbrev CylinderVertexProjection := exercise_7_2_0

theorem exercise_7_2_1 (a b c : ℤ) :
    squeeze (b,c,a) = b+c ∧ sumPair (cylinderEdge (b,c,a)) = 0 := by
  simp [sumPair,total,cylinderEdge,squeeze]
abbrev CylinderEdgeProjection := exercise_7_2_1

theorem exercise_7_2_2 (n : ℤ) :
    (0 : ℤ →ₗ[ℤ] Null) n = 0 ∧ squeeze (cylinderFace n) = 0 := by
  simp [squeeze,cylinderFace]
abbrev CylinderFaceProjection := exercise_7_2_2

end
end Kinsey.TopologyOfSurfaces.Chapter07
