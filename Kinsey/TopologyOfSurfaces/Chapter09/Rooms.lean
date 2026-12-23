import Kinsey.TopologyOfSurfaces.Chapter09.Examples

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter06 unitInterval CategoryTheory
open scoped ContinuousMap
noncomputable section

abbrev Seven := Triple × Pair × Pair

/-- Face coefficients: two outside walls, two passage walls, then
roof, partition, floor. Cycle coordinates: three outside circles
and the two ends of each of the passages. -/
def houseMatrix : Seven →ₗ[ℤ] Seven :=
  integral (fun x =>
    let (a,b,c) := x.1
    let (d,e) := x.2.1
    let (f,g) := x.2.2
    ((a+e,-a+b+f,-b+g),(c-e,-c-f),(d-f,-d-g)))
    (by
      rintro ⟨⟨a,b,c⟩,⟨d,e⟩,f,g⟩ ⟨⟨a',b',c'⟩,⟨d',e'⟩,f',g'⟩
      ext <;> simp <;> omega)

def houseFill (x : Seven) : Seven :=
  let (t,m,b) := x.1
  let (u,v) := x.2.1
  let (w,z) := x.2.2
  let s := t+m+b
  let e := s+w+z
  let f := -(s+u+v+w+z)
  let g := s+u+v
  ((t-e,g-b,u+e),(w+f,e),(f,g))

theorem figure_9_7 :
    Function.LeftInverse houseFill houseMatrix ∧ Function.RightInverse houseFill houseMatrix := by
  constructor <;> rintro ⟨⟨a,b,c⟩,⟨d,e⟩,f,g⟩ <;>
    ext <;> simp [houseMatrix,houseFill] <;> omega
abbrev IntegralFillingOfRoomCircuits := figure_9_7

def houseFace : Seven →ₗ[ℤ] Seven × Triple := houseMatrix.prod 0

theorem exercise_9_3 : Answer (rooted Seven Triple) houseFace Null Null ℤ := by
  refine ⟨injectiveTop _ (fun x e => ?_),exactResult _ _ (fun _ => rfl) ?_,
    (rootedResult Null Seven Triple).2.2⟩
  · apply figure_9_7.1.injective
    rw [map_zero]
    exact congrArg Prod.fst e
  · rintro ⟨x,v⟩ h
    have e : v = 0 := congrArg Prod.snd h
    exact ⟨houseFill x,Prod.ext (figure_9_7.2 x) e.symm⟩
abbrev TwoRoomHouseHomology := exercise_9_3

def solidTorusCore : (Circle × Chapter01.Disc) ≃ₕ Circle :=
  flatten Circle (⟨0,Metric.mem_closedBall_self zero_le_one⟩ : Chapter01.Disc) ⟨{
    toFun := fun p => ⟨p.1.val • p.2.val,by
      have h := Metric.mem_closedBall.mp p.2.property
      rw [dist_zero_right] at h
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg p.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans h⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (by simp)
    map_one_left := fun x => Subtype.ext (by simp) }⟩

/-- Product cells: the meridian disc and the boundary torus; orient
the volume by its boundary torus. -/
def meridian : Pair →ₗ[ℤ] Pair := (LinearMap.fst ℤ ℤ ℤ).prod 0
def volume : ℤ →ₗ[ℤ] Pair := (0 : ℤ →ₗ[ℤ] ℤ).prod LinearMap.id

theorem exercise_9_4 :
    (∀ j, Nonempty (singular (Circle × Chapter01.Disc) j ≅ singular Circle j)) ∧
    Computes volume (0 : Null →ₗ[ℤ] ℤ) Null ∧ Computes meridian volume Null ∧
    Computes (0 : Pair →ₗ[ℤ] ℤ) meridian ℤ ∧
    Computes (0 : ℤ →ₗ[ℤ] Null) (0 : Pair →ₗ[ℤ] ℤ) ℤ := by
  refine ⟨fun j => ⟨homologyIso solidTorusCore j⟩,injectiveTop _ (fun x h => congrArg Prod.snd h),
    exactResult _ _ (fun _ => rfl) ?_,?_,freeResult _ _ _⟩
  · exact fun x h => ⟨x.2,Prod.ext (congrArg Prod.fst h).symm rfl⟩
  · apply computation_6_15 _ _ (fun _ => rfl) (LinearMap.snd ℤ ℤ ℤ)
    · exact fun x => ⟨(0,x),rfl,rfl⟩
    · intro x _
      exact ⟨fun h => ⟨x,Prod.ext rfl h.symm⟩,fun ⟨_,h⟩ => (congrArg Prod.snd h).symm⟩
abbrev FilledTorusGroups := exercise_9_4

end
end Kinsey.TopologyOfSurfaces.Chapter09
