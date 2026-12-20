import Kinsey.TopologyOfSurfaces.Chapter07.DoubleCovers

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06
noncomputable section

abbrev Six := Pair × Pair × Pair

def shortEdge : Triple →ₗ[ℤ] Pair :=
  integral (fun x => (x.1-x.2.1-x.2.2,x.2.1+x.2.2-x.1))
    (by intros; ext <;> simp <;> omega)
def shortFace : ℤ →ₗ[ℤ] Triple :=
  integral (fun n => (2*n,n,n)) (by intros; simp [mul_add])
def shortRead : Triple →ₗ[ℤ] ℤ :=
  integral (fun x => x.2.1-x.2.2) (by intros; simp; omega)

/-- Pair the two lifts of each letter, in order a, b, c. -/
def longEdge : Six →ₗ[ℤ] Four :=
  integral (fun x => ((x.1.1-x.2.1.1-x.2.2.2,x.2.1.2+x.2.2.1-x.1.1),
    x.1.2-x.2.1.2-x.2.2.1,x.2.1.1+x.2.2.2-x.1.2))
    (by intros; ext <;> simp <;> omega)
def longFace : Pair →ₗ[ℤ] Six :=
  integral (fun x => ((x.1+x.2,x.1+x.2),x,x)) (by intros; simp; omega)
def longRead : Six →ₗ[ℤ] ℤ :=
  integral (fun x => x.2.1.1-x.2.2.1) (by intros; simp; omega)
def lowerEdges : Six →ₗ[ℤ] Triple :=
  integral (fun x => (total x.1,total x.2.1,total x.2.2)) (by intros; simp)
def lowerPoints : Four →ₗ[ℤ] Pair :=
  integral (fun x => x.1+x.2) (by intros; ext <;> simp <;> omega)

theorem figure_7_22 (x : Six) (z : Pair) :
    shortEdge (lowerEdges x) = lowerPoints (longEdge x) ∧
    shortFace (total z) = lowerEdges (longFace z) := by
  constructor <;> ext <;>
    simp [shortEdge,lowerEdges,lowerPoints,longEdge,shortFace,longFace,total] <;> omega
abbrev BandCoverChainSquares := figure_7_22

theorem exercise_7_9_2 :
    Carries longFace (0 : Null →ₗ[ℤ] Pair) (0 : Pair →ₗ[ℤ] Null)
      shortFace (0 : Null →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Null) total 0 := by
  refine ⟨vanishRead _ (fun _ h => congrArg (fun x : Six => x.2.1) h),
    vanishRead _ (fun _ h => congrArg (fun x : Triple => x.2.1) h),fun x h => ⟨?_,rfl⟩⟩
  rw [(figure_7_22 0 _).2,h,map_zero]
abbrev BandCoverNoTopClasses := exercise_7_9_2

theorem exercise_7_9_1 :
    Carries longEdge longFace longRead shortEdge shortFace shortRead lowerEdges (winding 2) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x; ext <;> simp [longEdge,longFace] <;> omega
  · intro n
    exact ⟨((n,n),(n,n),0,0),by ext <;> simp [longEdge],by simp [longRead]⟩
  · intro x h
    simp [longEdge,Prod.ext_iff] at h
    constructor
    · intro hz
      simp [longRead] at hz
      exact ⟨x.2.1,by ext <;> simp [longFace] <;> omega⟩
    · rintro ⟨z,rfl⟩; simp [longRead,longFace]
  · intro x; ext <;> simp [shortEdge,shortFace] <;> omega
  · intro n
    exact ⟨(n,n,0),by ext <;> simp [shortEdge],by simp [shortRead]⟩
  · intro x h
    simp [shortEdge,Prod.ext_iff] at h
    constructor
    · intro hz
      simp [shortRead] at hz
      exact ⟨x.2.1,by ext <;> simp [shortFace] <;> omega⟩
    · rintro ⟨z,rfl⟩; simp [shortRead,shortFace]
  · intro x h
    refine ⟨by rw [(figure_7_22 x 0).1,h,map_zero],?_⟩
    simp [longEdge,Prod.ext_iff] at h
    simp [shortRead,lowerEdges,total,winding,longRead]
    omega
abbrev BandCoverDoublesLoops := exercise_7_9_1

theorem exercise_7_9_0 :
    Carries (0 : Four →ₗ[ℤ] Null) longEdge sumFour
      (0 : Pair →ₗ[ℤ] Null) shortEdge total lowerPoints LinearMap.id := by
  refine ⟨⟨fun _ => rfl,fun n => ⟨((n,0),0,0),rfl,by simp [sumFour]⟩,?_⟩,
    vertexRead (by intro x; simp [shortEdge]; omega)
      (fun n => ⟨(0,n,0),by simp [shortEdge]⟩),?_⟩
  · rintro ⟨⟨p,q⟩,r,s⟩ _
    constructor
    · intro h
      change p+q+r+s = 0 at h
      exact ⟨((-q,r),(-p-q,0),0,0),by simp [longEdge] <;> omega⟩
    · rintro ⟨x,h⟩; rw [← h]; simp [sumFour,longEdge]; omega
  · intro x _
    simp [sumFour,total,lowerPoints]; omega
abbrev BandCoverComponent := exercise_7_9_0

end
end Kinsey.TopologyOfSurfaces.Chapter07
