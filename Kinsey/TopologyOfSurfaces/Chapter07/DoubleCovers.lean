import Kinsey.TopologyOfSurfaces.Chapter07.Band

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06
noncomputable section

def doubleEdge : Four →ₗ[ℤ] Pair := oppositeEnds.comp (LinearMap.fst ℤ Pair Pair)
def doubleFace : Pair →ₗ[ℤ] Four :=
  integral (fun z => ((0,0),z.1-z.2,z.2-z.1)) (by intros; ext <;> simp <;> omega)
def torusLoops : Four →ₗ[ℤ] Pair :=
  integral (fun x => (x.1.1,x.2.1+x.2.2)) (by intros; simp; omega)
def torusProjection : Four →ₗ[ℤ] Pair :=
  integral (fun x => (x.1.1+x.1.2,x.2.1+x.2.2)) (by intros; ext <;> simp <;> omega)
def firstTwice : Pair →ₗ[ℤ] Pair :=
  integral (fun x => (2*x.1,x.2)) (by intros; simp [mul_add])

lemma doubleZero : Reads (0 : Pair →ₗ[ℤ] Null) doubleEdge total :=
  vertexRead (by intro x; simp [doubleEdge,oppositeEnds])
    (fun z => ⟨((z,0),0,0),by simp [doubleEdge,oppositeEnds]⟩)

lemma doubleOne : Reads doubleEdge doubleFace torusLoops := by
  refine ⟨?_,?_,?_⟩
  · intro x; ext <;> simp [doubleEdge,doubleFace,oppositeEnds]
  · rintro ⟨a,b⟩
    exact ⟨((a,a),b,0),by ext <;> simp [doubleEdge,oppositeEnds],by simp [torusLoops]⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [doubleEdge,oppositeEnds,Prod.ext_iff] at h
    constructor
    · intro hz
      simp [torusLoops,Prod.ext_iff] at hz
      exact ⟨(c,0),by simp [doubleFace] <;> omega⟩
    · rintro ⟨p,hp⟩; rw [← hp]; ext <;> simp [torusLoops,doubleFace]

lemma doubleTwo : Reads doubleFace (0 : Null →ₗ[ℤ] Pair) (LinearMap.fst ℤ ℤ ℤ) := by
  apply topRead
  · exact fun n => ⟨(n,n),by ext <;> simp [doubleFace],rfl⟩
  · intro x hx hz
    change x.1 = 0 at hz
    simp [doubleFace,Prod.ext_iff] at hx
    ext <;> simp <;> omega

theorem example_7_16_2 :
    Carries doubleFace (0 : Null →ₗ[ℤ] Pair) (LinearMap.fst ℤ ℤ ℤ)
      (0 : ℤ →ₗ[ℤ] Pair) (0 : Null →ₗ[ℤ] ℤ) LinearMap.id total (winding 2) := by
  refine ⟨doubleTwo,freeRead _ _ _,fun x h => ⟨rfl,?_⟩⟩
  simp [doubleFace,Prod.ext_iff] at h
  simp [total,winding]; omega
abbrev TorusDoubleDegree := example_7_16_2

theorem example_7_16_1 :
    Carries doubleEdge doubleFace torusLoops (0 : Pair →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Pair)
      LinearMap.id torusProjection firstTwice := by
  refine ⟨doubleOne,freeRead _ _ _,fun x h => ⟨rfl,?_⟩⟩
  simp [doubleEdge,oppositeEnds,Prod.ext_iff] at h
  simp [torusProjection,firstTwice,torusLoops]; omega
abbrev DoubleFirstTorusLoop := example_7_16_1

theorem example_7_16_0 :
    Carries (0 : Pair →ₗ[ℤ] Null) doubleEdge total (0 : ℤ →ₗ[ℤ] Null)
      (0 : Pair →ₗ[ℤ] ℤ) LinearMap.id total LinearMap.id :=
  ⟨doubleZero,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
abbrev TorusCoverComponent := example_7_16_0

def hemispheres : Pair →ₗ[ℤ] Pair :=
  integral (fun x => (x.1+x.2,x.1+x.2)) (by intros; ext <;> simp <;> omega)

theorem figure_7_21 (z : Pair) :
    total (hemispheres z) = winding 2 (total z) ∧ total (oppositeEnds z) = 0 ∧
    hemispheres (1,-1) = 0 ∧ total (1,-1) = 0 := by
  simp [total,hemispheres,winding,oppositeEnds,Prod.ext_iff] <;> ring
abbrev AntipodalChainSquares := figure_7_21

theorem example_7_17_2 :
    Carries hemispheres (0 : Null →ₗ[ℤ] Pair) (LinearMap.fst ℤ ℤ ℤ)
      (winding 2) (0 : Null →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Null) total 0 := by
  refine ⟨topRead _ _ (fun n => ⟨(n,-n),by ext <;> simp [hemispheres],rfl⟩) ?_,
    vanishRead _ (by simp [winding]),fun x h => ⟨?_,rfl⟩⟩
  · intro x hx hz
    change x.1 = 0 at hz
    simp [hemispheres,Prod.ext_iff] at hx
    ext <;> simp <;> omega
  · rw [← (figure_7_21 _).1,h,map_zero]
abbrev AntipodesCancelTopClass := example_7_17_2

theorem example_7_17_1 :
    Carries oppositeEnds hemispheres (0 : Pair →ₗ[ℤ] Null)
      (0 : ℤ →ₗ[ℤ] ℤ) (winding 2) (residue 2) total 0 := by
  refine ⟨⟨?_,fun _ => ⟨0,map_zero _,Subsingleton.elim _ _⟩,?_⟩,cyclicRead,?_⟩
  · intro x; ext <;> simp [oppositeEnds,hemispheres]
  · intro x h
    simp [oppositeEnds,Prod.ext_iff] at h
    exact ⟨fun _ => ⟨(x.1,0),by ext <;> simp [hemispheres] <;> omega⟩,fun _ => rfl⟩
  · intro x h
    simp [oppositeEnds,Prod.ext_iff] at h
    exact ⟨rfl,(cyclicRead.kernel _ rfl).mpr ⟨x.1,by simp [total,winding]; omega⟩⟩
abbrev ProjectiveLoopNotFromSphere := example_7_17_1

theorem p172_l13_counterexample :
    IsCycle (0 : ℤ →ₗ[ℤ] Null) 2 ∧ (2 : ℤ) ≠ 1 := ⟨rfl,by decide⟩
abbrev TwiceTheVertexIsAlsoACycle := p172_l13_counterexample

-- A generator, not the only cycle: changed because of Errata Kinsey-040.
theorem p172_l13_corrected (x y : ℤ) :
    IsCycle (0 : ℤ →ₗ[ℤ] Null) x ∧ x = x • (1 : ℤ) ∧
      (Homologous (0 : ℤ →ₗ[ℤ] ℤ) x y ↔ x = y) := by
  refine ⟨rfl,by simp,?_⟩
  change (∃ z : ℤ, (0 : ℤ) = x - y) ↔ _
  exact ⟨fun ⟨_,h⟩ => sub_eq_zero.mp h.symm,fun h => ⟨0,(sub_eq_zero.mpr h).symm⟩⟩
abbrev OneVertexGeneratesAllComponentClasses := p172_l13_corrected

theorem example_7_17_0 :
    Carries (0 : Pair →ₗ[ℤ] Null) oppositeEnds total (0 : ℤ →ₗ[ℤ] Null)
      (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id total LinearMap.id :=
  ⟨twoPoints,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩
abbrev AntipodalComponent := example_7_17_0

def reverseSecond : Four →ₗ[ℤ] Pair :=
  integral (fun x => (x.1.1+x.1.2,x.2.1-x.2.2)) (by intros; ext <;> simp <;> omega)
def difference : Pair →ₗ[ℤ] ℤ :=
  integral (fun x => x.1-x.2) (by intros; simp; omega)
def bottleLoops : Pair →ₗ[ℤ] ℤ × ZMod 2 :=
  integral (fun z => (2*z.1,(z.2 : ZMod 2))) (by intros; simp [mul_add])

theorem exercise_7_10_action :
    Carries doubleFace (0 : Null →ₗ[ℤ] Pair) (LinearMap.fst ℤ ℤ ℤ)
      (klein 0) (0 : Null →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Null) difference 0 ∧
    Carries doubleEdge doubleFace torusLoops (0 : Pair →ₗ[ℤ] ℤ) (klein 0)
      (readKlein 0) reverseSecond bottleLoops ∧
    ∀ x, reverseSecond (doubleFace x) = klein 0 (difference x) := by
  have commute (x) : reverseSecond (doubleFace x) = klein 0 (difference x) := by
    ext <;> simp [reverseSecond,doubleFace,klein,difference] <;> omega
  refine ⟨⟨doubleTwo,vanishRead _ ?_,fun x hx => ⟨by rw [← commute,hx,map_zero],rfl⟩⟩,
    ⟨doubleOne,⟨fun _ => rfl,?_,?_⟩,?_⟩,commute⟩
  · intro x h; have : 2*x = 0 := congrArg Prod.snd h; omega
  · rintro ⟨a,t⟩
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective t
    exact ⟨(a,n),rfl,by simp [readKlein,hn]⟩
  · rintro ⟨a,t⟩ _
    change (a-0*t,(t : ZMod 2)) = (0,0) ↔ ∃ k : ℤ, (0*(2*k),2*k) = (a,t)
    simp only [Prod.mk.injEq,zero_mul,sub_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨h,k,hk⟩ => ⟨k,h.symm,hk.symm⟩,
      fun ⟨k,h,hk⟩ => ⟨h.symm,k,hk.symm⟩⟩
  · intro x h
    simp [doubleEdge,oppositeEnds,Prod.ext_iff] at h
    refine ⟨rfl,Prod.ext ?_ ?_⟩
    · simp [readKlein,reverseSecond,bottleLoops,torusLoops]; omega
    · change ((↑(x.2.1-x.2.2) : ZMod 2)) = ↑(x.2.1+x.2.2)
      rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-x.2.2,by norm_num; ring⟩
abbrev KleinCoverReversesSecondSheet := exercise_7_10_action

theorem exercise_7_10_0 :
    Carries (0 : Pair →ₗ[ℤ] Null) doubleEdge total (0 : ℤ →ₗ[ℤ] Null)
      (0 : Pair →ₗ[ℤ] ℤ) LinearMap.id total LinearMap.id := example_7_16_0
abbrev KleinCoverComponent := exercise_7_10_0

end
end Kinsey.TopologyOfSurfaces.Chapter07
