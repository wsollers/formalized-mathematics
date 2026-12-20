import Kinsey.TopologyOfSurfaces.Chapter07.Examples
import Kinsey.TopologyOfSurfaces.Chapter04.Bands

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06 Chapter04 Chapter03 Set
noncomputable section

abbrev Five := Pair × Triple

/-- Coordinates ((a,b),c,d,e); a and b go up the left seam, c,d,e to the right. -/
def stripEdge : Five →ₗ[ℤ] Triple :=
  integral (fun x => ((-x.1.1+x.2.1-x.2.2.2),x.1.1-x.1.2,x.1.2-x.2.1+x.2.2.2))
    (by intros; ext <;> simp <;> omega)
def stripFace : Pair →ₗ[ℤ] Five :=
  integral (fun p => ((p.1+p.2,p.1+p.2),p.1,p.2-p.1,-p.2))
    (by intros; ext <;> simp <;> omega)
def coreCount : Five →ₗ[ℤ] ℤ :=
  integral (fun x => x.2.1+x.2.2.1+x.2.2.2) (by intros; simp; omega)
def sumThree : Triple →ₗ[ℤ] ℤ :=
  integral (fun x => x.1+x.2.1+x.2.2) (by intros; simp; omega)

lemma stripZero : Reads (0 : Triple →ₗ[ℤ] Null) stripEdge sumThree := by
  refine ⟨fun _ => rfl,fun z => ⟨(z,0,0),rfl,by simp [sumThree]⟩,?_⟩
  rintro ⟨p,q,r⟩ _
  constructor
  · intro h
    change p+q+r = 0 at h
    exact ⟨((-p,r),0,0,0),by simp [stripEdge]; omega⟩
  · rintro ⟨x,h⟩
    rw [← h]; simp [sumThree,stripEdge]; omega

lemma stripOne : Reads stripEdge stripFace coreCount := by
  refine ⟨?_,?_,?_⟩
  · intro y; ext <;> simp [stripEdge,stripFace] <;> omega
  · exact fun z => ⟨((0,0),0,z,0),by ext <;> simp [stripEdge],by simp [coreCount]⟩
  · rintro ⟨⟨a,b⟩,c,d,e⟩ h
    simp [stripEdge,Prod.ext_iff] at h
    constructor
    · intro hz
      change c+d+e = 0 at hz
      exact ⟨(c,-e),by simp [stripFace] <;> omega⟩
    · rintro ⟨y,hy⟩; rw [← hy]; simp [coreCount,stripFace]; omega

lemma stripTwo : Reads stripFace (0 : Null →ₗ[ℤ] Pair) (0 : Pair →ₗ[ℤ] Null) := by
  apply vanishRead
  rintro ⟨s,t⟩ h
  simp [stripFace,Prod.ext_iff] at h
  simp [Prod.ext_iff]; omega

def retract (p : MobiusBand) : Circle := p.val.1

theorem figure_7_14 :
    Continuous retract ∧ (∀ z t, retract (band (z,t)) = z^2) ∧
    (∀ z, ∃ p : MobiusBand, retract p = z ∧ p.val.2 = 0) := by
  refine ⟨continuous_subtype_val.fst,fun _ _ => rfl,fun z => ?_⟩
  obtain ⟨⟨s,t⟩,h⟩ := band_surj (show MobiusBand from
    ⟨(z,0),by
      obtain ⟨s,hs⟩ := loop_surj z
      refine ⟨(s,⟨1/2,by constructor <;> norm_num⟩),?_⟩
      simp [sweep,height,hs] <;> norm_num⟩)
  exact ⟨band (s,t),by rw [h]; rfl,by rw [h]; rfl⟩
abbrev MeridianProjection := figure_7_14

theorem exercise_7_4 :
    Carries stripFace (0 : Null →ₗ[ℤ] Pair) (0 : Pair →ₗ[ℤ] Null)
      (0 : Null →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] Null) LinearMap.id 0 LinearMap.id ∧
    Carries stripEdge stripFace coreCount (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ)
      LinearMap.id coreCount LinearMap.id ∧
    Carries (0 : Triple →ₗ[ℤ] Null) stripEdge sumThree (0 : ℤ →ₗ[ℤ] Null)
      (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id sumThree LinearMap.id :=
  ⟨⟨stripTwo,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩,
    ⟨stripOne,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩,
    ⟨stripZero,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩⟩
abbrev BandRetractsWithIdentityAction := exercise_7_4

def oppositeEnds : Pair →ₗ[ℤ] Pair :=
  integral (fun x => (x.2-x.1,x.1-x.2)) (by intros; ext <;> simp <;> omega)
def rimInclude : Pair →ₗ[ℤ] Five :=
  integral (fun x => ((0,0),x.1,0,x.2)) (by intros; simp)
def pointInclude : Pair →ₗ[ℤ] Triple :=
  integral (fun x => (x.2,0,x.1)) (by intros; simp)

lemma twoPoints : Reads (0 : Pair →ₗ[ℤ] Null) oppositeEnds total :=
  vertexRead (by intro x; simp [oppositeEnds]) (fun z => ⟨(z,0),by simp [oppositeEnds]⟩)

theorem figure_7_15 :
    Topology.IsEmbedding freeEdge ∧ range freeEdge =
      mobiusMap '' {p | p.2 = 0 ∨ p.2 = 1} ∧
    (∀ z, retract (freeEdge z) = z^2) ∧
    ∀ x, stripEdge (rimInclude x) = pointInclude (oppositeEnds x) :=
  ⟨p072_l15.1,p072_l15.2,fun _ => rfl,by
    intro x; ext <;> simp [stripEdge,rimInclude,pointInclude,oppositeEnds] <;> omega⟩
abbrev FreeRimRunsTwice := figure_7_15

theorem exercise_7_5 :
    Carries (0 : Null →ₗ[ℤ] Pair) (0 : Null →ₗ[ℤ] Null) LinearMap.id
      stripFace (0 : Null →ₗ[ℤ] Pair) (0 : Pair →ₗ[ℤ] Null) 0 0 ∧
    Carries oppositeEnds (0 : Null →ₗ[ℤ] Pair) (LinearMap.fst ℤ ℤ ℤ)
      stripEdge stripFace coreCount rimInclude (winding 2) ∧
    Carries (0 : Pair →ₗ[ℤ] Null) oppositeEnds total
      (0 : Triple →ₗ[ℤ] Null) stripEdge sumThree pointInclude LinearMap.id := by
  refine ⟨⟨freeRead _ _ _,stripTwo,fun _ _ => ⟨map_zero _,rfl⟩⟩,
    ⟨topRead _ _ ?_ ?_,stripOne,?_⟩,⟨twoPoints,stripZero,?_⟩⟩
  · exact fun z => ⟨(z,z),by simp [oppositeEnds,Prod.ext_iff],rfl⟩
  · rintro ⟨a,b⟩ h ha
    change a = 0 at ha
    simp [oppositeEnds,Prod.ext_iff,ha] at h
    simp [ha,h,Prod.ext_iff]
  · intro x h
    rw [figure_7_15.2.2.2,h,map_zero]
    simp [oppositeEnds,Prod.ext_iff] at h
    simp [coreCount,rimInclude,winding]; omega
  · intro x _
    simp [sumThree,pointInclude,total,add_comm]
abbrev BoundaryDoublesMeridianClass := exercise_7_5

def capped : Triple →ₗ[ℤ] Five :=
  integral (fun x => ((x.1+x.2.1,x.1+x.2.1),x.1+x.2.2,x.2.1-x.1,x.2.2-x.2.1))
    (by intros; ext <;> simp <;> omega)

theorem exercise_7_7 :
    Carries stripFace (0 : Null →ₗ[ℤ] Pair) (0 : Pair →ₗ[ℤ] Null)
      capped (0 : Null →ₗ[ℤ] Triple) (0 : Triple →ₗ[ℤ] Null)
      (integral (fun x : Pair => (x.1,x.2,(0:ℤ))) (by intros; simp)) 0 ∧
    Carries stripEdge stripFace coreCount stripEdge capped ((residue 2).comp coreCount)
      LinearMap.id (residue 2) ∧
    Carries (0 : Triple →ₗ[ℤ] Null) stripEdge sumThree
      (0 : Triple →ₗ[ℤ] Null) stripEdge sumThree LinearMap.id LinearMap.id := by
  refine ⟨⟨stripTwo,vanishRead _ ?_,?_⟩,⟨stripOne,⟨?_,?_,?_⟩,fun _ h => ⟨h,rfl⟩⟩,
    ⟨stripZero,stripZero,fun _ h => ⟨h,rfl⟩⟩⟩
  · intro x h
    simp [capped,Prod.ext_iff] at h
    ext <;> simp <;> omega
  · intro x h
    simp [stripFace,Prod.ext_iff] at h
    simp [capped,Prod.ext_iff] <;> omega
  · intro y; ext <;> simp [stripEdge,capped] <;> omega
  · intro a
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective a
    obtain ⟨x,hx,h⟩ := stripOne.onto z
    exact ⟨x,hx,by rw [LinearMap.comp_apply,h]; exact hz⟩
  · rintro ⟨⟨a,b⟩,c,d,e⟩ h
    simp [stripEdge,Prod.ext_iff] at h
    change ((↑(c+d+e) : ZMod 2) = 0) ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (2 : ℤ) ∣ c+d+e ↔ _
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(c-z,z-e,z),by simp [capped] <;> omega⟩
    · rintro ⟨⟨s,t,z⟩,hs⟩
      simp [capped] at hs
      exact ⟨z,by omega⟩
abbrev CappingReducesModuloTwo := exercise_7_7

end
end Kinsey.TopologyOfSurfaces.Chapter07
