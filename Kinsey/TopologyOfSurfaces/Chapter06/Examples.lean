import Kinsey.TopologyOfSurfaces.Chapter06.Torsion

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

theorem exercise_6_10_2 : Answer (0 : Pair →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Pair) ℤ Pair ℤ :=
  ⟨freeResult _ _ _,freeResult _ _ _,freeResult _ _ _⟩
abbrev SquareTorusHomology := exercise_6_10_2

theorem exercise_6_10_3 :
    Answer (0 : ℤ →ₗ[ℤ] ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) Null Null ℤ :=
  ⟨injectiveTop _ (fun _ h => h),exactResult _ _ (fun _ => rfl) (fun x _ => ⟨x,rfl⟩),
    freeResult _ _ _⟩
abbrev DiscHomology := exercise_6_10_3

def cylinderEdge : Triple →ₗ[ℤ] Pair := integral (fun x => (-x.2.2,x.2.2))
  (by intros; simp [add_comm])
def cylinderFace : ℤ →ₗ[ℤ] Triple := integral (fun z => (z,-z,0))
  (by intros; simp [add_comm])

theorem exercise_6_10_4 : Answer cylinderEdge cylinderFace Null ℤ ℤ := by
  refine ⟨injectiveTop _ (fun _ h => congrArg Prod.fst h),?_,
    oneComponent (fun x : Triple => x.2.2) (fun _ => rfl) (fun z => ⟨(0,0,z),rfl⟩)⟩
  apply computation_6_15 _ _ (by simp [cylinderEdge,cylinderFace,Prod.ext_iff])
    (integral (fun x : Triple => x.1 + x.2.1) (by intros; simp; omega))
  · exact fun k => ⟨(k,0,0),by simp [cylinderEdge,Prod.ext_iff],by simp⟩
  · rintro ⟨u,v,t⟩ h
    have ht : t = 0 := congrArg Prod.snd h
    constructor
    · intro a
      change u+v = 0 at a
      exact ⟨u,by simp [cylinderFace]; omega⟩
    · rintro ⟨k,hk⟩
      simp [cylinderFace] at hk
      simp; omega
abbrev CylinderHomology := exercise_6_10_4

def bandEdge : Triple →ₗ[ℤ] Pair :=
  integral (fun x => let s := x.1+x.2.1+x.2.2; (-s,s)) (by intros; ext <;> simp <;> omega)
def bandFace : ℤ →ₗ[ℤ] Triple :=
  integral (fun z => (z,z,-2*z)) (by intros; simp [mul_add])

theorem exercise_6_10_5 : Answer bandEdge bandFace Null ℤ ℤ := by
  refine ⟨injectiveTop _ (fun _ h => congrArg Prod.fst h),?_,
    oneComponent (fun x : Triple => x.1+x.2.1+x.2.2) (fun _ => rfl)
      (fun z => ⟨(z,0,0),by simp⟩)⟩
  apply computation_6_15 _ _ (by intro z; ext <;> simp [bandEdge,bandFace] <;> omega)
    (integral (fun x : Triple => x.1-x.2.1) (by intros; simp; omega))
  · exact fun k => ⟨(k,0,-k),by simp [bandEdge,Prod.ext_iff],by simp⟩
  · rintro ⟨u,v,t⟩ h
    have ht : u+v+t = 0 := congrArg Prod.snd h
    constructor
    · intro a
      change u-v = 0 at a
      exact ⟨u,by simp [bandFace]; omega⟩
    · rintro ⟨k,hk⟩
      simp [bandFace] at hk
      simp; omega
abbrev TwistedBandHomology := exercise_6_10_5

theorem exercise_6_10_6 : Answer (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ) Null ℤ ℤ :=
  ⟨noCells _ _,freeResult _ _ _,freeResult _ _ _⟩
abbrev CircleHomology := exercise_6_10_6

theorem exercise_6_10_7 : Answer segment (0 : Null →ₗ[ℤ] ℤ) Null Null ℤ := p140_l24
abbrev OneEdgeTreeHomology := exercise_6_10_7

abbrev Four := Pair × Pair
def bananaEdge : Four →ₗ[ℤ] Pair :=
  integral (fun x => let s := x.1.1+x.1.2+x.2.1+x.2.2; (-s,s))
    (by intros; ext <;> simp <;> omega)
def bananaFace : Four →ₗ[ℤ] Four :=
  integral (fun x => ((x.1.1-x.1.2,x.1.2-x.1.1),(x.2.1-x.2.2,x.2.2-x.2.1)))
    (by intros; ext <;> simp <;> omega)

theorem exercise_6_10_8 : Answer bananaEdge bananaFace Pair ℤ ℤ := by
  refine ⟨?_,?_,oneComponent (fun x : Four => x.1.1+x.1.2+x.2.1+x.2.2)
    (fun _ => rfl) (fun z => ⟨((z,0),(0,0)),by simp⟩)⟩
  · apply computation_6_15 _ _ (by simp)
      (integral (fun x : Four => (x.1.1,x.2.1)) (by intros; rfl))
    · rintro ⟨a,b⟩
      exact ⟨((a,a),(b,b)),by simp [bananaFace,Prod.ext_iff],rfl⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
      simp [bananaFace,Prod.ext_iff] at h ⊢
      omega
  · apply computation_6_15 _ _ (by intro x; ext <;> simp [bananaEdge,bananaFace] <;> omega)
      (integral (fun x : Four => x.1.1+x.1.2) (by intros; simp; omega))
    · exact fun z => ⟨((z,0),(-z,0)),by simp [bananaEdge,Prod.ext_iff],by simp⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
      have ht : a+b+c+d = 0 := congrArg Prod.snd h
      constructor
      · intro e
        change a+b = 0 at e
        exact ⟨((a,0),(c,0)),by simp [bananaFace]; omega⟩
      · rintro ⟨y,hy⟩
        simp [bananaFace] at hy
        simp; omega
abbrev TwoShellsSharingTips := exercise_6_10_8

/-- In vertex coordinates (total, nonroot coefficients), the rooted
tree edges are directed away from the root and expressed in path basis. -/
def rooted (R T : Type) [AddCommGroup R] [AddCommGroup T] : R × T →ₗ[ℤ] ℤ × T :=
  integral (fun x => (0,x.2)) (by intros; simp)

lemma rootedResult (F R T : Type) [AddCommGroup F] [AddCommGroup R] [AddCommGroup T] :
    Answer (rooted R T) (0 : F →ₗ[ℤ] R × T) F R ℤ := by
  refine ⟨freeResult _ _ _,?_,?_⟩
  · apply computation_6_15 _ _ (by simp) (LinearMap.fst ℤ R T)
    · exact fun r => ⟨(r,0),rfl,rfl⟩
    · rintro ⟨r,t⟩ h
      have ht : t = 0 := congrArg Prod.snd h
      subst t
      simp [Prod.ext_iff,eq_comm]
  · apply computation_6_15 _ _ (fun _ => rfl) (LinearMap.fst ℤ ℤ T)
    · exact fun z => ⟨(z,0),rfl,rfl⟩
    · rintro ⟨z,t⟩ _
      exact ⟨fun h => ⟨(0,t),Prod.ext (Eq.symm h) rfl⟩,
        fun ⟨_,h⟩ => (congrArg Prod.fst h).symm⟩

theorem exercise_6_10_9 :
    Answer (rooted Null Pair) (0 : ℤ →ₗ[ℤ] Null × Pair) ℤ Null ℤ :=
  rootedResult _ _ _
abbrev SphereWithTwoWhiskers := exercise_6_10_9

theorem p142_l15 :
    ¬ Nonempty (Homology (0 : ℤ →ₗ[ℤ] Pair) (0 : Null →ₗ[ℤ] ℤ) ≃ₗ[ℤ]
      Homology (klein 0) (0 : Null →ₗ[ℤ] ℤ)) := by
  obtain ⟨e⟩ := exercise_6_10_2.1.2
  obtain ⟨f⟩ := example_6_19.1.2
  rintro ⟨g⟩
  let h := (e.symm.trans g).trans f
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (h.injective (Subsingleton.elim _ _))
abbrev TopGroupsDistinguishSquares := p142_l15

theorem exercise_6_14_31 :
    Answer (rooted Four CutBottle.Five) (0 : Pair →ₗ[ℤ] Four × CutBottle.Five) Pair Four ℤ :=
  rootedResult _ _ _
abbrev SphereTorusTwoLoopsAndTree := exercise_6_14_31

theorem exercise_6_14_32 (a : ℤ) :
    a+a-a = a ∧ Answer (0 : ℤ →ₗ[ℤ] ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) Null Null ℤ :=
  ⟨by omega,exercise_6_10_3⟩
abbrev OpposingTriangleSide := exercise_6_14_32

end
end Kinsey.TopologyOfSurfaces.Chapter06
