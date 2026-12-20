import Kinsey.TopologyOfSurfaces.Chapter07.Coordinates
import Kinsey.TopologyOfSurfaces.Chapter03.Products

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06
noncomputable section

theorem figure_7_11 :
    Continuous (Prod.fst : Chapter03.Cylinder → Circle) ∧
    Function.RightInverse (fun z : Circle => (z,(0 : unitInterval))) Prod.fst ∧
    ¬ Function.Injective (Prod.fst : Chapter03.Cylinder → Circle) := by
  refine ⟨continuous_fst,fun z => rfl,fun h => ?_⟩
  exact zero_ne_one (congrArg Prod.snd (h (show ((1 : Circle),(0 : unitInterval)).1 =
    ((1 : Circle),(1 : unitInterval)).1 from rfl)))
abbrev ProjectionNotHomeomorphic := figure_7_11

theorem example_7_12_2 :
    Carries cylinderFace (0 : Null →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Null)
      (0 : Null →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] Null) LinearMap.id 0 LinearMap.id :=
  ⟨vanishRead _ (fun _ h => congrArg Prod.fst h),freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
abbrev CylinderTrivialTopAction := example_7_12_2

theorem example_7_12_1 :
    Carries cylinderEdge cylinderFace squeeze (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ)
      LinearMap.id squeeze LinearMap.id := by
  refine ⟨⟨?_,?_,?_⟩,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
  · simp [cylinderEdge,cylinderFace,Prod.ext_iff]
  · exact fun t => ⟨(t,0,0),by simp [cylinderEdge,Prod.ext_iff],by simp [squeeze]⟩
  · rintro ⟨b,c,a⟩ ha
    have h : a = 0 := congrArg Prod.snd ha
    constructor
    · intro k
      change b+c = 0 at k
      exact ⟨b,by simp [cylinderFace]; omega⟩
    · rintro ⟨t,ht⟩
      rw [← ht]; simp [squeeze,cylinderFace]
abbrev CylinderRetainsLoop := example_7_12_1

theorem example_7_12_0 :
    Carries (0 : Pair →ₗ[ℤ] Null) cylinderEdge total
      (0 : ℤ →ₗ[ℤ] Null) (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id total LinearMap.id :=
  ⟨vertexRead (fun _ => rfl) (fun t => ⟨(0,0,t),rfl⟩),freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
abbrev CylinderRetainsComponent := example_7_12_0

theorem p162_l07 :
    ¬ Function.Injective (Prod.fst : Chapter03.Cylinder → Circle) ∧
    Carries cylinderFace (0 : Null →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Null)
      (0 : Null →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] Null) LinearMap.id 0 LinearMap.id ∧
    Carries cylinderEdge cylinderFace squeeze (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ)
      LinearMap.id squeeze LinearMap.id ∧
    Carries (0 : Pair →ₗ[ℤ] Null) cylinderEdge total
      (0 : ℤ →ₗ[ℤ] Null) (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id total LinearMap.id ∧
    Function.Bijective (LinearMap.id : Null →ₗ[ℤ] Null) ∧
    Function.Bijective (LinearMap.id : ℤ →ₗ[ℤ] ℤ) :=
  ⟨figure_7_11.2.2,example_7_12_2,example_7_12_1,example_7_12_0,
    Function.bijective_id,Function.bijective_id⟩
abbrev ConverseFailsForCylinder := p162_l07

def sumFour : Four →ₗ[ℤ] ℤ := integral (fun x => x.1.1+x.1.2+x.2.1+x.2.2)
  (by intros; simp; omega)
def firstFour : Four →ₗ[ℤ] ℤ := integral (fun x => x.1.1) (by intros; rfl)

theorem figure_7_12 (a b c d : ℤ) :
    squareEnds ((a,b),(c,d)) = ((d-a,a-b),(b-c,c-d)) ∧
    (squareEnds ((a,b),(c,d)) = 0 ↔ a = b ∧ b = c ∧ c = d) := by
  simp [squareEnds,clockwise,turn,Prod.ext_iff] <;> omega
abbrev FourArcsCycleTest := figure_7_12

theorem example_7_13_1 :
    Carries squareEnds (0 : Null →ₗ[ℤ] Four) firstFour
      (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ) LinearMap.id sumFour (winding 4) := by
  refine ⟨topRead _ _ ?_ ?_,freeRead _ _ _,?_⟩
  · exact fun t => ⟨((t,t),(t,t)),(figure_7_12 _ _ _ _).2.mpr ⟨rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h ha
    have he := (figure_7_12 _ _ _ _).2.mp h
    change a = 0 at ha
    simp [Prod.ext_iff] <;> omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    have he := (figure_7_12 _ _ _ _).2.mp h
    simp [sumFour,winding,firstFour] <;> omega
abbrev FourTurnsOnLoops := example_7_13_1

theorem example_7_13_0 :
    Carries (0 : Four →ₗ[ℤ] Null) squareEnds sumFour
      (0 : ℤ →ₗ[ℤ] Null) (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id sumFour LinearMap.id := by
  refine ⟨⟨fun _ => rfl,fun x => ⟨((x,0),(0,0)),rfl,by simp [sumFour]⟩,?_⟩,
    freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
  rintro ⟨⟨a,b⟩,c,d⟩ _
  constructor
  · intro h
    change a+b+c+d = 0 at h
    exact ⟨((-a,-a-b),(d,0)),by rw [(figure_7_12 _ _ _ _).1]; simp; omega⟩
  · rintro ⟨⟨⟨p,q⟩,r,s⟩,h⟩
    rw [← h,(figure_7_12 _ _ _ _).1]
    simp [sumFour]; ring
abbrev FourTurnsOnComponents := example_7_13_0

def pinch : Pair →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ

theorem example_7_14_2 :
    Carries (0 : ℤ →ₗ[ℤ] Pair) (0 : Null →ₗ[ℤ] ℤ) LinearMap.id
      (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ) LinearMap.id LinearMap.id LinearMap.id :=
  ⟨freeRead _ _ _,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
abbrev PinchRetainsFace := example_7_14_2

theorem example_7_14_1 :
    Carries (0 : Pair →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Pair) LinearMap.id
      (0 : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id pinch pinch ∧
    ∀ a b : ℤ, pinch (a,b) = b :=
  ⟨⟨freeRead _ _ _,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => rfl⟩
abbrev PinchKillsMeridian := example_7_14_1

theorem example_7_14_0 :
    Carries (0 : ℤ →ₗ[ℤ] Null) (0 : Pair →ₗ[ℤ] ℤ) LinearMap.id
      (0 : ℤ →ₗ[ℤ] Null) (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id LinearMap.id LinearMap.id :=
  ⟨freeRead _ _ _,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
abbrev PinchComponentMap := example_7_14_0

theorem p167_l02_counterexample : Function.Injective (fun n : ℕ => winding n) := by
  intro n m h
  have := LinearMap.congr_fun h 1
  simpa [winding] using this
abbrev InfinitelyManyIntegerEndomorphisms := p167_l02_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter07
