import Laures.ABasicCourseInTopology.Chapter07.SurfaceGroups
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

/-- The open unit interval, as radii, is a line. -/
def radii : ℝ ≃ₜ {r : I // 0 < r ∧ r < 1} := by
  let A : ℝ ≃ₜ ↥(Ioo (-1:ℝ) 1) := (orderIsoIooNegOneOne ℝ).toHomeomorph
  refine A.trans {
    toFun := fun s => ⟨⟨(1+s.val)/2,by linarith [s.property.1],by linarith [s.property.2]⟩,
      (show (0:ℝ) < (1+s.val)/2 by linarith [s.property.1]),
      (show (1+s.val)/2 < (1:ℝ) by linarith [s.property.2])⟩
    invFun := fun r => ⟨2*r.val.val-1,
      by have : (0:ℝ) < r.val.val := r.property.1
         linarith,
      by have : r.val.val < (1:ℝ) := r.property.2
         linarith⟩
    left_inv := fun s => Subtype.ext (by ring)
    right_inv := fun r => Subtype.ext (Subtype.ext (by ring))
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }

section
variable {X Y N : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
variable {e : C(PlaneDisk,X)} {d : C(PlaneDisk,Y)} (J : Joined e d N)
namespace Joined

/-- The two sides of a neck meet in an open cylinder. -/
theorem cylinder [T2Space X] (i : Function.Injective e) (j : Function.Injective d) :
    ∃ H : ↥(range J.a ∩ range J.b) ≃ₜ Circle × ℝ, ∀ (z : Circle) (s : ℝ),
      J.toX (H.symm (z,s)).val = e (spot ((radii s).val,z)) := by
  have nx (n : ↥(range J.a ∩ range J.b)) : J.toX n.val ≠ e middle :=
    J.range_a.subset n.property.1
  have ny (n : ↥(range J.a ∩ range J.b)) : J.toY n.val ≠ d middle :=
    J.range_b.subset n.property.2
  have em : IsClosedEmbedding e := e.continuous.isClosedEmbedding i
  let B := em.isEmbedding.toHomeomorph
  have inr (n : ↥(range J.a ∩ range J.b)) : J.toX n.val ∈ range e := by
    obtain ⟨r,z,_,_,q⟩ := J.overlap _ (nx n) (ny n)
    exact ⟨_,q.symm⟩
  let c : ↥(range J.a ∩ range J.b) → PlaneDisk := fun n => B.symm ⟨J.toX n.val,inr n⟩
  have cc : Continuous c := B.symm.continuous.comp
    ((J.toX.continuous.comp continuous_subtype_val).subtype_mk _)
  have ec (n : ↥(range J.a ∩ range J.b)) : e (c n) = J.toX n.val :=
    congrArg Subtype.val (B.apply_symm_apply ⟨J.toX n.val,inr n⟩)
  have cm (n : ↥(range J.a ∩ range J.b)) : c n ≠ middle := fun k => nx n (by rw [← ec,k])
  have polar (n : ↥(range J.a ∩ range J.b)) :
      e (spot (size (c n),aim ⟨c n,cm n⟩)) = J.toX n.val := by
    rw [spot_aim ⟨c n,cm n⟩,ec]
  have rad (n : ↥(range J.a ∩ range J.b)) : 0 < size (c n) ∧ size (c n) < 1 :=
    ⟨size_pos (cm n),(J.toY_tube i j (size_pos (cm n)) (polar n).symm (ny n)).1⟩
  let u (w : Circle × ℝ) : I := (radii w.2).val
  have uc : Continuous u := continuous_subtype_val.comp (radii.continuous.comp continuous_snd)
  have u0 (w : Circle × ℝ) : 0 < u w := (radii w.2).property.1
  have u1 (w : Circle × ℝ) : u w < 1 := (radii w.2).property.2
  have ux (w : Circle × ℝ) : e (spot (u w,w.1)) ≠ e middle := fun k => spot_middle (u0 w) (i k)
  have uy (w : Circle × ℝ) : d (spot (unitInterval.symm (u w),w.1)) ≠ d middle := fun k =>
    spot_middle (show (0:ℝ) < 1 - (u w).val from sub_pos.mpr (u1 w)) (j k)
  let H : ↥(range J.a ∩ range J.b) ≃ₜ Circle × ℝ :=
    { toFun := fun n => (aim ⟨c n,cm n⟩,radii.symm ⟨size (c n),rad n⟩)
      invFun := fun w => ⟨J.a ⟨e (spot (u w,w.1)),ux w⟩,mem_range_self _,
        ⟨⟨_,uy w⟩,(J.neck (u w) w.1 (u0 w) (u1 w) (ux w) (uy w)).symm⟩⟩
      left_inv := fun n => by
        refine Subtype.ext ?_
        have r : u (aim ⟨c n,cm n⟩,radii.symm ⟨size (c n),rad n⟩) = size (c n) :=
          congrArg Subtype.val (radii.apply_symm_apply _)
        refine Eq.trans (congrArg J.a (Subtype.ext ?_)) (J.a_toX n.val (nx n))
        change e (spot (u _,_)) = _
        rw [r]
        exact polar n
      right_inv := fun w => by
        have q : spot (size (c ⟨J.a ⟨e (spot (u w,w.1)),ux w⟩,mem_range_self _,
            ⟨⟨_,uy w⟩,(J.neck (u w) w.1 (u0 w) (u1 w) (ux w) (uy w)).symm⟩⟩),
            aim ⟨_,cm _⟩) = spot (u w,w.1) := i ((polar _).trans (J.backX _))
        obtain ⟨h1,h2⟩ := spot_injective (rad _).1 q
        exact Prod.ext h2 ((Homeomorph.symm_apply_eq _).mpr (Subtype.ext h1))
      continuous_toFun := (aim.continuous.comp (cc.subtype_mk _)).prodMk
        (radii.symm.continuous.comp ((size_continuous.comp cc).subtype_mk _))
      continuous_invFun := (J.a.continuous.comp ((e.continuous.comp (spot.continuous.comp
        (uc.prodMk continuous_fst))).subtype_mk _)).subtype_mk _ }
  exact ⟨H,fun z s => J.backX _⟩

/-- Each side of the neck reads its rim word along the same core circle. -/
theorem core_left [T2Space X] {F : Type} [Group F] {w : F} (i : Function.Injective e)
    (R : Reads (rimAt e i rfl) w) (r : I) (h : 0 < r) (γ : C(Circle,↥(range J.a)))
    (hγ : ∀ z, J.toX (γ z).val = e (spot (r,z))) : Reads γ w := by
  let A : Without (e middle) ≃ₜ ↥(range J.a) := J.a_open.isEmbedding.toHomeomorph
  have pos (t : I) : (0:ℝ) < 1 - t.val + t.val * r.val := by
    have h' : (0:ℝ) < r.val := h
    rcases t.property.1.eq_or_lt with q|q
    · rw [← q]; norm_num
    · have := mul_pos q h'
      linarith [t.property.2]
  let m (t : I) : I := ⟨1 - t.val + t.val * r.val,(pos t).le,by
    nlinarith [t.property.1,r.property.2]⟩
  have mc : Continuous m := Continuous.subtype_mk (by fun_prop) _
  have H : (rimAt e i rfl : C(Circle,Without (e middle))).Homotopic
      ((toContinuousMap A.symm).comp γ) := by
    refine ⟨⟨⟨fun q => ⟨e (spot (m q.1,q.2)),fun k => spot_middle (pos q.1) (i k)⟩,
      (e.continuous.comp (spot.continuous.comp
        ((mc.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩,fun z => ?_,fun z => ?_⟩⟩
    · refine Subtype.ext ?_
      have : m 0 = 1 := Subtype.ext (by change (1:ℝ) - 0 + 0 * _ = 1; ring)
      change e (spot (m 0,z)) = e (boundaryIn z)
      rw [this,spot_one]
    · refine Subtype.ext ?_
      have : m 1 = r := Subtype.ext (by change (1:ℝ) - 1 + 1 * r.val = r.val; ring)
      change e (spot (m 1,z)) = (A.symm (γ z)).val
      rw [this,← hγ,← J.backX]
      exact congrArg (fun q : ↥(range J.a) => J.toX q.val) (A.apply_symm_apply (γ z)).symm
  have Q := (R.homotopic H).comp (toContinuousMap A)
    (corollary_7_1_17 A.toHomotopyEquiv _).bijective
  rwa [show (toContinuousMap A).comp ((toContinuousMap A.symm).comp γ) = γ from
    ContinuousMap.ext fun z => A.apply_symm_apply (γ z)] at Q
end Joined
end

/-- The two punctured tori meet along the relation of the genus two group. -/
def handleLeg (i : Fin 2) : FreeGroup Bool →* HandleGroup 2 :=
  (PresentedGroup.mk {handles 2}).comp (FreeGroup.map fun b => (i,b))

lemma handles_two : handles 2 =
    FreeGroup.map (fun b => ((0 : Fin 2),b)) (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) *
    FreeGroup.map (fun b => ((1 : Fin 2),b)) (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) := by
  simp [handles,List.ofFn_succ,BoundaryWord,p155_l25]

theorem handlePushout {W : Type} [Group W] {a b : W →* FreeGroup Bool} {g : W}
    (gen : ∀ x, x ∈ Subgroup.zpowers g)
    (ha : a g = BoundaryWord (FreeGroup.of false) (FreeGroup.of true))
    (hb : b g = (BoundaryWord (FreeGroup.of false) (FreeGroup.of true))⁻¹) :
    GroupPushout a b (handleLeg 0) (handleLeg 1) := by
  have rel : handleLeg 0 (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) *
      handleLeg 1 (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) = 1 :=
    ((PresentedGroup.mk {handles 2}).map_mul _ _).symm.trans
      ((congrArg (PresentedGroup.mk {handles 2}) handles_two.symm).trans
        (PresentedGroup.one_of_mem (mem_singleton _)))
  refine ⟨MonoidHom.ext fun x => ?_,fun {T} _ f k h => ?_⟩
  · obtain ⟨n,rfl⟩ := gen x
    change handleLeg 0 (a (g^n)) = handleLeg 1 (b (g^n))
    rw [map_zpow,map_zpow,map_zpow,map_zpow,ha,hb,map_inv,eq_inv_of_mul_eq_one_left rel]
  · let v (p : Pairs 2) : T := if p.1 = 0 then f (FreeGroup.of p.2) else k (FreeGroup.of p.2)
    have v0 : (FreeGroup.lift v).comp (FreeGroup.map fun b => ((0 : Fin 2),b)) = f :=
      FreeGroup.ext_hom _ _ fun b => by simp [v]
    have v1 : (FreeGroup.lift v).comp (FreeGroup.map fun b => ((1 : Fin 2),b)) = k :=
      FreeGroup.ext_hom _ _ fun b => by simp [v]
    have hg := DFunLike.congr_fun h g
    change f (a g) = k (b g) at hg
    rw [ha,hb,map_inv] at hg
    let D : HandleGroup 2 →* T := PresentedGroup.toGroup (f := v) (by
      intro r hr
      rw [mem_singleton_iff.mp hr,handles_two,map_mul]
      have l := DFunLike.congr_fun v0 (BoundaryWord (FreeGroup.of false) (FreeGroup.of true))
      have m := DFunLike.congr_fun v1 (BoundaryWord (FreeGroup.of false) (FreeGroup.of true))
      refine Eq.trans (congrArg₂ (· * ·) l m) ?_
      exact mul_eq_one_iff_eq_inv.mpr hg)
    refine ⟨D,⟨MonoidHom.ext fun x => DFunLike.congr_fun v0 x,
      MonoidHom.ext fun x => DFunLike.congr_fun v1 x⟩,fun E ⟨h0,h1⟩ => ?_⟩
    refine PresentedGroup.ext fun p => ?_
    obtain ⟨s,b⟩ := p
    refine Eq.trans ?_ (PresentedGroup.toGroup.of _).symm
    fin_cases s
    · refine Eq.trans ?_ (DFunLike.congr_fun h0 (FreeGroup.of b))
      change E _ = E (PresentedGroup.mk _ (FreeGroup.map _ (FreeGroup.of b)))
      rw [FreeGroup.map.of]; rfl
    · refine Eq.trans ?_ (DFunLike.congr_fun h1 (FreeGroup.of b))
      change E _ = E (PresentedGroup.mk _ (FreeGroup.map _ (FreeGroup.of b)))
      rw [FreeGroup.map.of]; rfl

/-- The circle around an open cylinder generates its fundamental group. -/
theorem cylinderCore {K : Type} [TopologicalSpace K] (H : K ≃ₜ Circle × ℝ) :
    ∃ κ : C(Circle,K), (∀ z, κ z = H.symm (z,0)) ∧ PathConnectedSpace K ∧
      ∀ q : FundamentalGroup K (κ 1), q ∈ Subgroup.zpowers
        (show FundamentalGroup K (κ 1) from ⟦rope κ⟧) := by
  let E : Circle ≃ₕ Circle × ℝ :=
    { toFun := ⟨fun z => (z,0),by fun_prop⟩
      invFun := ⟨Prod.fst,continuous_fst⟩
      left_inv := .refl _
      right_inv := ⟨⟨⟨fun w => (w.2.1,w.1.val*w.2.2),by fun_prop⟩,
        fun w => Prod.ext rfl (zero_mul _),fun w => Prod.ext rfl (one_mul _)⟩⟩ }
  let k : Circle ≃ₕ K := E.trans H.symm.toHomotopyEquiv
  refine ⟨k.toFun,fun _ => rfl,joinedAcross k.symm,fun q => ?_⟩
  have gen : corollary_7_1_17 k 1 ⟦turnAt 1⟧ =
      (show FundamentalGroup K (k.toFun 1) from ⟦rope k.toFun⟧) := by
    change (⟦_⟧ : FundamentalGroup K _) = ⟦_⟧
    congr 1
    refine Path.ext (funext fun t => ?_)
    change k (turn t * (1:Circle)) = k (turn t)
    rw [mul_one]
  obtain ⟨m,rfl⟩ := (corollary_7_1_17 k 1).surjective q
  obtain ⟨n,rfl⟩ := (exercise_7_1_111 1).surjective m
  have : n = Multiplicative.ofAdd 1 ^ n.toAdd := by
    rw [← ofAdd_zsmul]; simp
  rw [this,map_zpow,map_zpow,exercise_7_1_111_generator,gen]
  exact Subgroup.zpow_mem_zpowers _ _

/-- The connected sum is a union of two punctured tori meeting in an open cylinder, whose
core is the two rims. The amalgamated union of the two free groups is the genus two group. -/
theorem exercise_7_3_125_double (n : Neck Torus Torus) :
    (∃ (U V : Set (DoubleTorus n)) (_ : TwoOpen U V) (_ : ↥(U ∩ V) ≃ₜ Circle × ℝ)
      (x : ↥(U ∩ V)) (g : FundamentalGroup ↥(U ∩ V) x)
      (φ : FundamentalGroup ↥U (inc inter_subset_left x) ≃* FreeGroup Bool)
      (ψ : FundamentalGroup ↥V (inc inter_subset_right x) ≃* FreeGroup Bool)
      (E : FundamentalGroup (DoubleTorus n) x.val ≃* HandleGroup 2),
      (∃ p : Torus, Nonempty (↥U ≃ₜ {z : Torus // z ≠ p})) ∧
      (∃ p : Torus, Nonempty (↥V ≃ₜ {z : Torus // z ≠ p})) ∧
      (∀ q, q ∈ Subgroup.zpowers g) ∧
      φ (FundamentalGroup.map (inc inter_subset_left) x g) =
        BoundaryWord (FreeGroup.of false) (FreeGroup.of true) ∧
      ψ (FundamentalGroup.map (inc inter_subset_right) x g) =
        (BoundaryWord (FreeGroup.of false) (FreeGroup.of true))⁻¹ ∧
      (∀ b, E (FundamentalGroup.map (into U) _ (φ.symm (FreeGroup.of b))) =
        PresentedGroup.of (0,b)) ∧
      ∀ b, E (FundamentalGroup.map (into V) _ (ψ.symm (FreeGroup.of b))) =
        PresentedGroup.of (1,b)) ∧
    ∀ x : DoubleTorus n, Nonempty (FundamentalGroup (DoubleTorus n) x ≃* HandleGroup 2) := by
  refine ⟨?_,(doubleTorusShape n).closing⟩
  letI := torusShape.t2
  obtain ⟨e,i,d,j,⟨J⟩⟩ := neckJoined torusShape.charts torusShape.charts n
  let U := range J.a
  let V := range J.b
  have o : TwoOpen U V := ⟨J.a_open.isOpen_range,J.b_open.isOpen_range,
    eq_univ_of_forall fun m => (J.either m).imp (J.rangeA m) (J.rangeB m)⟩
  obtain ⟨H,hH⟩ := J.cylinder i j
  obtain ⟨κ,hκ,joined,gen⟩ := cylinderCore H
  letI := joined
  have x0 (z : Circle) : J.toX (κ z).val = e (spot ((radii 0).val,z)) := by rw [hκ,hH]
  have y0 (z : Circle) : J.toY (κ z).val =
      d (spot (unitInterval.symm (radii 0).val,z)) :=
    (J.toY_tube i j (radii 0).property.1 (x0 z) (J.range_b.subset (κ z).property.2)).2
  obtain ⟨φ,hφ⟩ : Reads ((inc inter_subset_left : C(↥(U ∩ V),↥U)).comp κ) _ :=
    J.core_left i (torusShape.rims e i) _ (radii 0).property.1 _ x0
  obtain ⟨χ,hχ⟩ : Reads ((inc inter_subset_right : C(↥(U ∩ V),↥V)).comp κ) _ :=
    (J.symm j).core_left j (torusShape.rims d j) (unitInterval.symm (radii 0).val)
      (show (0:ℝ) < 1 - (radii 0).val.val from sub_pos.mpr (radii 0).property.2) _ y0
  obtain ⟨τ,hτ⟩ := commutatorTurnable
  let ψ := χ.trans τ
  let g : FundamentalGroup ↥(U ∩ V) (κ 1) := ⟦rope κ⟧
  have hφ' : φ (FundamentalGroup.map (inc inter_subset_left) (κ 1) g) =
      BoundaryWord (FreeGroup.of false) (FreeGroup.of true) := hφ
  have hψ' : ψ (FundamentalGroup.map (inc inter_subset_right) (κ 1) g) =
      (BoundaryWord (FreeGroup.of false) (FreeGroup.of true))⁻¹ := (congrArg τ hχ).trans hτ
  have P := (exercise_7_3_125_cover o H (κ 1)).2
  have Q := handlePushout (a := φ.toMonoidHom.comp (FundamentalGroup.map (inc inter_subset_left) (κ 1)))
    (b := ψ.toMonoidHom.comp (FundamentalGroup.map (inc inter_subset_right) (κ 1))) gen hφ' hψ'
  have P' : GroupPushout (φ.toMonoidHom.comp (FundamentalGroup.map (inc inter_subset_left) (κ 1)))
      (ψ.toMonoidHom.comp (FundamentalGroup.map (inc inter_subset_right) (κ 1)))
      ((FundamentalGroup.map (into U) _).comp φ.symm.toMonoidHom)
      ((FundamentalGroup.map (into V) _).comp ψ.symm.toMonoidHom) := by
    refine ⟨MonoidHom.ext fun q => ?_,fun {T} _ f k h => ?_⟩
    · have := DFunLike.congr_fun P.comm q
      exact (congrArg (FundamentalGroup.map (into U) _) (φ.symm_apply_apply _)).trans
        (this.trans (congrArg (FundamentalGroup.map (into V) _) (ψ.symm_apply_apply _)).symm)
    · obtain ⟨D,⟨h0,h1⟩,u⟩ := P.desc (f.comp φ.toMonoidHom) (k.comp ψ.toMonoidHom) h
      refine ⟨D,⟨MonoidHom.ext fun q => ?_,MonoidHom.ext fun q => ?_⟩,fun D' ⟨l,r⟩ => u D' ⟨?_,?_⟩⟩
      · exact (DFunLike.congr_fun h0 (φ.symm q)).trans (congrArg f (φ.apply_symm_apply q))
      · exact (DFunLike.congr_fun h1 (ψ.symm q)).trans (congrArg k (ψ.apply_symm_apply q))
      · refine MonoidHom.ext fun q => Eq.trans ?_ (DFunLike.congr_fun l (φ q))
        exact congrArg (fun s => D' (FundamentalGroup.map (into U) _ s)) (φ.symm_apply_apply q).symm
      · refine MonoidHom.ext fun q => Eq.trans ?_ (DFunLike.congr_fun r (ψ q))
        exact congrArg (fun s => D' (FundamentalGroup.map (into V) _ s)) (ψ.symm_apply_apply q).symm
  obtain ⟨E,E0,E1⟩ := P'.agree Q
  refine ⟨U,V,o,H,κ 1,g,φ,ψ,E,⟨e middle,⟨J.a_open.isEmbedding.toHomeomorph.symm⟩⟩,
    ⟨d middle,⟨J.b_open.isEmbedding.toHomeomorph.symm⟩⟩,gen,hφ',hψ',fun b => ?_,fun b => ?_⟩
  · exact (E0 (FreeGroup.of b)).trans (congrArg (PresentedGroup.mk _) (FreeGroup.map.of ..))
  · exact (E1 (FreeGroup.of b)).trans (congrArg (PresentedGroup.mk _) (FreeGroup.map.of ..))
abbrev PretzelByAmalgamation := @exercise_7_3_125_double
end Laures.ABasicCourseInTopology.Chapter07
