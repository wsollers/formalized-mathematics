import Laures.ABasicCourseInTopology.Chapter07.Radial
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.FiniteAbelian.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 CategoryTheory ContinuousMap Set Subgroup

private theorem changeCorner {A B C D A' B' D' : Type}
    [Group A] [Group B] [Group C] [Subsingleton C] [Group D]
    [Group A'] [Group B'] [Group D']
    {a : A →* B} {b : A →* C} {i : B →* D} {j : C →* D}
    {a' : A' →* B'} {i' : B' →* D'} (P : GroupPushout a b i j)
    (w : A' ≃* A) (u : B' ≃* B) (x : D' ≃* D)
    (h : ∀ t, a (w t) = u (a' t)) (k : ∀ t, i (u t) = x (i' t)) :
    GroupPushout a' (1 : A' →* PUnit) i' 1 := by
  constructor
  · apply MonoidHom.ext
    intro t
    change i' (a' t) = 1
    apply x.injective
    rw [map_one,← k,← h]
    exact (DFunLike.congr_fun P.comm (w t)).trans
      (by change j (b (w t)) = 1; rw [Subsingleton.elim (b (w t)) 1,map_one])
  intro T _ f g he
  have eq : (f.comp u.symm.toMonoidHom).comp a = (1 : C →* T).comp b := by
    apply MonoidHom.ext
    intro t
    obtain ⟨t,rfl⟩ := w.surjective t
    change f (u.symm (a (w t))) = 1
    rw [h,u.symm_apply_apply]
    exact (DFunLike.congr_fun he t).trans (map_one g)
  obtain ⟨d,⟨l,r⟩,uniq⟩ := P.desc _ _ eq
  refine ⟨d.comp x.toMonoidHom,⟨?_,?_⟩,?_⟩
  · apply MonoidHom.ext
    intro t
    change d (x (i' t)) = f t
    rw [← k]
    exact (DFunLike.congr_fun l (u t)).trans (congrArg f (u.symm_apply_apply t))
  · exact Subsingleton.elim _ _
  rintro q ⟨ql,_⟩
  have e : q.comp x.symm.toMonoidHom = d := by
    apply uniq
    constructor
    · apply MonoidHom.ext
      intro t
      obtain ⟨t,rfl⟩ := u.surjective t
      change q (x.symm (i (u t))) = f (u.symm (u t))
      rw [k,x.symm_apply_apply,u.symm_apply_apply]
      exact DFunLike.congr_fun ql t
    · exact Subsingleton.elim _ _
  apply MonoidHom.ext
  intro t
  exact (congrArg q (x.symm_apply_apply t)).symm.trans (DFunLike.congr_fun e (x t))

variable {X : Type} [TopologicalSpace X]

private lemma mapPair {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    (g : C(Y,T)) (f : C(X,Y)) (x : X) (v : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x v =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x v) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
  rfl

theorem p153_l06_boundary {m : ℕ} (hm : 1 ≤ m)
    (f : C(↥(Rim (m+1)),X)) (p : Rim (m+1)) :
    GroupPushout (FundamentalGroup.map f p) (1 : _ →* PUnit)
      (FundamentalGroup.map (pushLeft f (rimIn (m+1))) (f p)) 1 := by
  let s := (p153_l04 f).invFun
  let z := s p
  let L := inc (show exterior f ∩ interiorCell f ⊆ exterior f from inter_subset_left)
  let J := into (exterior f)
  let E := theorem_7_1_10 (rimTrack f)
  let γ : FundamentalGroupoid.mk (old f (f p)) ≅ FundamentalGroupoid.mk (L z) :=
    E.app ⟨p⟩
  have bij : Function.Bijective (FundamentalGroup.map (old f) (f p)) := by
    obtain ⟨e,he⟩ := figure_7_10 f p
    rw [← he]
    exact (corollary_7_1_17 e (f p)).bijective
  let u := MulEquiv.ofBijective (FundamentalGroup.map (old f) (f p)) bij
  letI := p152_l18_contract f
  apply changeCorner (p153_l06 hm f z) (corollary_7_1_17 (p153_l04 f).symm p)
    (u.trans γ.conj) ((FundamentalGroupoid.map J).mapIso γ).conj
  · intro t
    change FundamentalGroup.map L (s p) (FundamentalGroup.map s p t) =
      γ.conj (FundamentalGroup.map (old f) (f p) (FundamentalGroup.map f p t))
    rw [← mapPair,← mapPair,Iso.conj_apply]
    have naturality : FundamentalGroup.map ((old f).comp f) p t ≫ γ.hom =
        γ.hom ≫ FundamentalGroup.map (L.comp s) p t := E.hom.naturality t
    exact γ.eq_inv_comp.mpr naturality.symm
  · intro t
    change FundamentalGroup.map J _ (γ.conj (FundamentalGroup.map (old f) (f p) t)) =
      ((FundamentalGroupoid.map J).mapIso γ).conj (FundamentalGroup.map (J.comp (old f)) (f p) t)
    rw [mapPair]
    exact (FundamentalGroupoid.map J).map_conj γ _
abbrev AttachingMapPushout := @p153_l06_boundary

def planeRim : Circle ≃ₜ ↥(Rim 2) :=
  toRound.trans (Homeomorph.setCongr
    (show UnitSphere 1 = Rim 2 by ext; simp [UnitSphere,p032_l11,Rim,Metric.mem_sphere]))

def p153_l17 (f : C(↥(Rim 2),X)) (z : Circle) :
    FundamentalGroup (AttachCell f) (pushLeft f (rimIn 2) (f (planeRim z))) ≃*
      (FundamentalGroup X (f (planeRim z)) ⧸ normalClosure
        ({FundamentalGroup.map (f.comp (toContinuousMap planeRim)) z ⟦turnAt z⟧} :
          Set (FundamentalGroup X (f (planeRim z))))) := by
  let g := f.comp (toContinuousMap planeRim)
  let i := FundamentalGroup.map (pushLeft f (rimIn 2)) (f (planeRim z))
  have P : GroupPushout (FundamentalGroup.map g z) (1 : _ →* PUnit) i 1 :=
    changeCorner (p153_l06_boundary (m := 1) le_rfl f (planeRim z))
      (corollary_7_1_17 planeRim.toHomotopyEquiv z) (MulEquiv.refl _) (MulEquiv.refl _)
      (fun t => (mapPair f (toContinuousMap planeRim) z t).symm) (fun _ => rfl)
  let attachingLoop := FundamentalGroup.map g z ⟦turnAt z⟧
  have sameRelations : normalClosure ((FundamentalGroup.map g z).range : Set _) =
      normalClosure {attachingLoop} := by
    rw [p153_l11]
    apply le_antisymm
    · exact normalClosure_le_normal (zpowers_le.mpr (subset_normalClosure (mem_singleton attachingLoop)))
    exact normalClosure_mono (singleton_subset_iff.mpr (mem_zpowers attachingLoop))
  let quotientIdentification := QuotientGroup.quotientMulEquivOfEq sameRelations
  exact (P.iso (p153_l15 _ _)).trans quotientIdentification
abbrev TwoCellRelation := @p153_l17

def degreeAttachment (f : C(↥(Rim 2),X)) (e : X ≃ₜ Circle) (z : Circle) :
    FundamentalGroup (AttachCell f) (pushLeft f (rimIn 2) (f (planeRim z))) ≃*
      Multiplicative (ZMod (Degree ((toContinuousMap e).comp (f.comp (toContinuousMap planeRim)))).natAbs) := by
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap planeRim))
  let rimLoops := (exercise_7_1_111 z).trans (corollary_7_1_17 planeRim.toHomotopyEquiv z)
  let circleEquiv := corollary_7_1_17 e.toHomotopyEquiv (f (planeRim z))
  let targetLoops := (exercise_7_1_111 (g z)).trans circleEquiv.symm
  let inclusion := FundamentalGroup.map (pushLeft f (rimIn 2)) (f (planeRim z))
  have degreePushout : GroupPushout (multiple (Degree g)) (1 : Z →* PUnit)
      (inclusion.comp targetLoops.toMonoidHom) 1 := by
    apply changeCorner (p153_l06_boundary (m := 1) le_rfl f (planeRim z))
      rimLoops targetLoops (MulEquiv.refl _)
    · intro t
      apply circleEquiv.injective
      have cancelInverse := circleEquiv.apply_symm_apply
        (exercise_7_1_111 (g z) (multiple (Degree g) t))
      have degreeAction := exercise_7_1_111_natural g z t.toAdd
      refine Eq.trans ?_ (degreeAction.trans cancelInverse.symm)
      let loopClass := exercise_7_1_111 z t
      have throughRim := mapPair f (toContinuousMap planeRim) z loopClass
      have throughCircle := mapPair (toContinuousMap e) (f.comp (toContinuousMap planeRim)) z loopClass
      exact (congrArg (FundamentalGroup.map (toContinuousMap e) (f (planeRim z)))
        throughRim.symm).trans throughCircle.symm
    · exact fun _ => rfl
  exact (degreePushout.iso (p153_l15 _ _)).trans (p153_l25 (Degree g))

def powerRim (n : ℕ) := (PowerMap (n : ℤ)).comp (toContinuousMap planeRim.symm)
abbrev Cap (n : ℕ) := AttachCell (powerRim n)
def capPoint (n : ℕ) : Cap n := pushLeft (powerRim n) (rimIn 2) (powerRim n (planeRim 1))

def p153_l24 (n : ℕ) : FundamentalGroup (Cap n) (capPoint n) ≃* Multiplicative (ZMod n) := by
  have e : (toContinuousMap (Homeomorph.refl Circle)).comp
      ((powerRim n).comp (toContinuousMap planeRim)) = PowerMap n := by
    apply ContinuousMap.ext
    intro z
    change PowerMap n (planeRim.symm (planeRim z)) = PowerMap n z
    rw [planeRim.symm_apply_apply]
  have h := degreeAttachment (powerRim n) (Homeomorph.refl Circle) 1
  rw [e,example_6_4_3_degree,Int.natAbs_natCast] at h
  exact h
abbrev DegreeAttachmentGroup := p153_l24

private def vertexFamily {ι : Type} (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
    (y : ∀ i, Y i) : FundamentalGroup (∀ i, Y i) y ≃* (∀ i, FundamentalGroup (Y i) (y i)) where
  toFun p i := Path.Homotopic.proj i p
  invFun a := Path.Homotopic.pi a
  left_inv p := Path.Homotopic.pi_proj p
  right_inv a := funext fun i => Path.Homotopic.proj_pi i a
  map_mul' p q := funext fun i =>
    let evaluate : C((∀ j, Y j),Y i) := ⟨fun x => x i,continuous_apply i⟩
    (FundamentalGroup.map evaluate y).map_mul p q

theorem p153_l27 (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (Y : TopCat.{0}) (y : Y), Nonempty (FundamentalGroup Y y ≃* G) := by
  obtain ⟨ι,j,fi,fj,p,_,k,⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let n := fun i => p i ^ k i
  let a : j → Circle := fun _ => 1
  let b : ∀ i, Cap (n i) := fun i => capPoint (n i)
  let A := (vertexFamily (fun _ : j => Circle) a).trans
    (MulEquiv.piCongrRight (fun _ => (exercise_7_1_111 1).symm))
  let B := (vertexFamily (fun i => Cap (n i)) b).trans
    (MulEquiv.piCongrRight (fun i => p153_l24 (n i)))
  exact ⟨TopCat.of ((j → Circle) × (∀ i, Cap (n i))),(a,b),
    ⟨((p155_l11 a b).trans (A.prodCongr B)).trans e.symm⟩⟩
abbrev RealizeFiniteTypeAbelian := @p153_l27

theorem p157_l31 (x : RealProjective 2) :
    Nonempty (FundamentalGroup (RealProjective 2) x ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨e,h⟩ := exercise_7_3_123_cell 1
  let f := rimLines 1
  let g := projectivePhase.choose
  have deg : Degree ((toContinuousMap g).comp (f.comp (toContinuousMap planeRim))) = 2 := by
    rw [show (toContinuousMap g).comp (f.comp (toContinuousMap planeRim)) = PowerMap 2 from
      ContinuousMap.ext fun z => by
        change g (direction z) = z ^ (2 : ℤ)
        exact (projectivePhase.choose_spec z).trans (zpow_natCast z 2).symm]
    exact example_6_4_3_degree _
  let p := pushLeft f (rimIn 2) (f (planeRim 1))
  letI := theorem_7_2_8 2 (by decide)
  obtain ⟨a,ha⟩ := (example_2_4_12 2).2.surjective x
  obtain ⟨b,hb⟩ := (example_2_4_12 2).2.surjective (e p)
  have c : Joined x (e p) := by
    rw [← ha,← hb]
    exact ⟨(PathConnectedSpace.somePath a b).map (example_2_4_12 2).2.continuous⟩
  have E := degreeAttachment f g 1
  rw [deg] at E
  exact ⟨((p138_l07 c.somePath).trans (corollary_7_1_17 e.toHomotopyEquiv p).symm).trans E⟩
abbrev ProjectivePlaneGroup := p157_l31

end Laures.ABasicCourseInTopology.Chapter07
