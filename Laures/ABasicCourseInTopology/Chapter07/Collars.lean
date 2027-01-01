import Laures.ABasicCourseInTopology.Chapter07.Joined
import Laures.ABasicCourseInTopology.Chapter07.WordSum
import Laures.ABasicCourseInTopology.Chapter07.Cells

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

/-- A neighborhood of the image of `j` which slides back onto it. -/
structure Collar {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] (j : C(A,Y)) where
  height : C(Y,ℝ)
  rim : ∀ a, height (j a) = 1
  back : C({y // 0 < height y},A)
  back_rim : ∀ a h, back ⟨j a,h⟩ = a
  slide : C(I × {y // 0 < height y},{y // 0 < height y})
  slide_zero : ∀ y, slide (0,y) = y
  slide_one : ∀ y, (slide (1,y)).val = j (back y)
  slide_rim : ∀ t a h, (slide (t,⟨j a,h⟩)).val = j a

section
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y]

def Collar.move {j : C(A,Y)} (c : Collar j) (f : B ≃ₜ A) (g : Y ≃ₜ X) (k : C(B,X))
    (h : ∀ b, k b = g (j (f b))) : Collar k where
  height := c.height.comp g.symm
  rim b := by
    change c.height (g.symm (k b)) = 1
    rw [h,g.symm_apply_apply,c.rim]
  back := ⟨fun x => f.symm (c.back ⟨g.symm x.val,x.property⟩),f.symm.continuous.comp
    (c.back.continuous.comp ((g.symm.continuous.comp continuous_subtype_val).subtype_mk _))⟩
  back_rim b q := by
    refine f.symm_apply_eq.mpr ?_
    exact (congrArg c.back (Subtype.ext (by
      change g.symm (k b) = _; rw [h,g.symm_apply_apply]))).trans
      (c.back_rim (f b) (by rw [c.rim]; exact one_pos))
  slide := ⟨fun w => ⟨g (c.slide (w.1,⟨g.symm w.2.val,w.2.property⟩)).val,by
      change 0 < c.height (g.symm (g _))
      rw [g.symm_apply_apply]
      exact (c.slide _).property⟩,by
    refine Continuous.subtype_mk (g.continuous.comp (continuous_subtype_val.comp
      (c.slide.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk ?_ _))))) _
    exact g.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)⟩
  slide_zero y := Subtype.ext (by
    change g (c.slide (0,_)).val = _
    rw [c.slide_zero]; exact g.apply_symm_apply _)
  slide_one y := by
    change g (c.slide (1,_)).val = k (f.symm _)
    rw [c.slide_one,h,f.apply_symm_apply]
  slide_rim t b q := by
    have e : (⟨g.symm (k b),q⟩ : {y // 0 < c.height y}) =
        ⟨j (f b),by rw [c.rim]; exact one_pos⟩ :=
      Subtype.ext (by change g.symm (k b) = _; rw [h,g.symm_apply_apply])
    change g (c.slide (t,⟨g.symm (k b),q⟩)).val = k b
    rw [e,c.slide_rim,h]

/-- The radial collar of the boundary of a solid torus. -/
def solidCollar (K : Type*) [TopologicalSpace K] :
    Collar (⟨fun z : Circle × K => (boundaryIn z.1,z.2),by fun_prop⟩ : C(_,PlaneDisk × K)) where
  height := ⟨fun z => (size z.1).val,
    continuous_subtype_val.comp (size_continuous.comp continuous_fst)⟩
  rim a := by change ‖(a.1:ℂ)‖ = 1; exact Circle.norm_coe _
  back := ⟨fun z => (aim ⟨z.val.1,fun h => z.property.ne' (by
      change ‖z.val.1.val‖ = 0; rw [h]; exact norm_zero)⟩,z.val.2),
    (aim.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩
  back_rim a h := Prod.ext (by
    refine (spot_injective (r := 1) (s := 1) (by exact zero_lt_one) ?_).2
    have e := spot_aim ⟨boundaryIn a.1,fun h => by
      have := congrArg (fun z : PlaneDisk => ‖z.val‖) h
      change ‖(a.1:ℂ)‖ = ‖(0:ℂ)‖ at this
      rw [Circle.norm_coe,norm_zero] at this; exact one_ne_zero this⟩
    have s : size (boundaryIn a.1) = 1 := Subtype.ext (Circle.norm_coe _)
    change spot (size (boundaryIn a.1),_) = boundaryIn a.1 at e
    rw [s] at e
    exact e.trans (spot_one _).symm) rfl
  slide := ⟨fun w => ⟨(spot (⟨(1-w.1.val)*(size w.2.val.1).val+w.1.val,by
        have a := (size w.2.val.1).property
        have b := w.1.property
        constructor <;> nlinarith [a.1,a.2,b.1,b.2]⟩,
      aim ⟨w.2.val.1,fun h => w.2.property.ne' (by
        change ‖w.2.val.1.val‖ = 0; rw [h]; exact norm_zero)⟩),w.2.val.2),by
      change 0 < ‖(spot _).val‖
      rw [spot_norm]
      have p : 0 < (size w.2.val.1).val := w.2.property
      have b := w.1.property
      change 0 < (1-w.1.val)*(size w.2.val.1).val+w.1.val
      rcases b.1.eq_or_lt with h|h
      · rw [← h]; simpa using p
      · nlinarith [b.2]⟩,by
    refine Continuous.subtype_mk (Continuous.prodMk (spot.continuous.comp (Continuous.prodMk ?_ ?_))
      (by fun_prop)) _
    · refine Continuous.subtype_mk ?_ _
      have : Continuous fun w : I × {y : PlaneDisk × K // 0 < (size y.1).val} =>
          (size w.2.val.1).val := continuous_subtype_val.comp (size_continuous.comp (by fun_prop))
      exact ((continuous_const.sub (by fun_prop)).mul this).add (by fun_prop)
    · exact aim.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  slide_zero y := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    refine Eq.trans (congrArg (fun r => spot (r,_)) ?_) (spot_aim _)
    exact Subtype.ext (by change (1-(0:ℝ))*_+0 = _; ring)
  slide_one y := by
    refine Prod.ext ?_ rfl
    refine Eq.trans (congrArg (fun r => spot (r,_)) ?_) (spot_one _)
    exact Subtype.ext (by change (1-(1:ℝ))*_+1 = (1:ℝ); ring)
  slide_rim t a h := by
    refine Prod.ext ?_ rfl
    refine Eq.trans (congrArg (fun r => spot (r,_)) ?_) (spot_aim _)
    have s : (size (boundaryIn a.1)).val = 1 := Circle.norm_coe _
    exact Subtype.ext (by
      change (1-t.val)*(size (boundaryIn a.1)).val+t.val = (size (boundaryIn a.1)).val
      rw [s]; ring)
end

section
variable {A X Y T : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace T] (i : C(A,X)) (j : C(A,Y))

/-- Maps out of an open part of a pushout are given on the two pieces. -/
theorem pieceDesc {S : Set (Pushout i j)} (hS : IsOpen S)
    (p : C({x // pushLeft i j x ∈ S},T)) (q : C({y // pushRight i j y ∈ S},T))
    (seam : ∀ a h k, p ⟨i a,h⟩ = q ⟨j a,k⟩) :
    ∃ r : C(↥S,T), (∀ x h, r ⟨pushLeft i j x,h⟩ = p ⟨x,h⟩) ∧
      ∀ y h, r ⟨pushRight i j y,h⟩ = q ⟨y,h⟩ := by
  classical
  let Q : X ⊕ Y → Pushout i j := Quot.mk _
  have hQ : IsQuotientMap Q := isQuotientMap_quot_mk
  let g : Q ⁻¹' S → T := fun w => match w with
    | ⟨.inl x,h⟩ => p ⟨x,h⟩
    | ⟨.inr y,h⟩ => q ⟨y,h⟩
  have oS : IsOpen (Q ⁻¹' S) := hS.preimage hQ.continuous
  have cg : Continuous g := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x|y,h⟩
    · let k : {x // pushLeft i j x ∈ S} → Q ⁻¹' S := fun x => ⟨.inl x.val,x.property⟩
      have hk : IsOpenEmbedding k := oS.isOpenEmbedding_subtypeVal.of_comp k
        (IsOpenEmbedding.inl.comp
          (hS.preimage (pushLeft i j).continuous).isOpenEmbedding_subtypeVal)
      exact (hk.continuousAt_iff (g := g) (x := ⟨x,h⟩)).mp p.continuous.continuousAt
    · let k : {y // pushRight i j y ∈ S} → Q ⁻¹' S := fun y => ⟨.inr y.val,y.property⟩
      have hk : IsOpenEmbedding k := oS.isOpenEmbedding_subtypeVal.of_comp k
        (IsOpenEmbedding.inr.comp
          (hS.preimage (pushRight i j).continuous).isOpenEmbedding_subtypeVal)
      exact (hk.continuousAt_iff (g := g) (x := ⟨y,h⟩)).mp q.continuous.continuousAt
  let F : Pushout i j → Option T := Quot.lift
    (fun w => if h : Q w ∈ S then some (g ⟨w,h⟩) else none) (by
      intro _ _ r
      cases r with
      | glue a =>
        have e : Q (.inl (i a)) = Q (.inr (j a)) := pushCommutes i j a
        by_cases h : Q (.inl (i a)) ∈ S
        · have h' : Q (.inr (j a)) ∈ S := e ▸ h
          rw [dif_pos h,dif_pos h']
          exact congrArg some (seam a h h')
        · have h' : Q (.inr (j a)) ∉ S := e ▸ h
          rw [dif_neg h,dif_neg h'])
  have val (w : Q ⁻¹' S) : F (Q w.val) = some (g w) := dif_pos w.property
  have hR := hQ.restrictPreimage_isOpen hS
  let R : C(Q ⁻¹' S,↥S) := ⟨S.restrictPreimage Q,hR.continuous⟩
  have hR' : IsQuotientMap R := hR
  have wd : Function.FactorsThrough (⟨g,cg⟩ : C(Q ⁻¹' S,T)) R := by
    intro w v e
    have e' : Q w.val = Q v.val := congrArg Subtype.val e
    exact Option.some.inj ((val w).symm.trans ((congrArg F e').trans (val v)))
  have fact := hR'.lift_comp (⟨g,cg⟩ : C(Q ⁻¹' S,T)) wd
  exact ⟨hR'.lift ⟨g,cg⟩ wd,
    fun x h => DFunLike.congr_fun fact ⟨.inl x,h⟩,fun y h => DFunLike.congr_fun fact ⟨.inr y,h⟩⟩

/-- Compatible motions of the two pieces give a homotopy on an open part of a pushout. -/
theorem pieceMove {S : Set (Pushout i j)} (hS : IsOpen S)
    (m : C(I × {x // pushLeft i j x ∈ S},{x // pushLeft i j x ∈ S}))
    (n : C(I × {y // pushRight i j y ∈ S},{y // pushRight i j y ∈ S}))
    (fixm : ∀ t a h, (m (t,⟨i a,h⟩)).val = i a) (fixn : ∀ t a h, (n (t,⟨j a,h⟩)).val = j a)
    (m0 : ∀ x, m (0,x) = x) (n0 : ∀ y, n (0,y) = y) (r : C(↥S,↥S))
    (m1 : ∀ x h, (r ⟨pushLeft i j x,h⟩).val = pushLeft i j (m (1,⟨x,h⟩)).val)
    (n1 : ∀ y h, (r ⟨pushRight i j y,h⟩).val = pushRight i j (n (1,⟨y,h⟩)).val) :
    r.Homotopic (ContinuousMap.id _) := by
  let p : C({x // pushLeft i j x ∈ S},C(I,↥S)) := ContinuousMap.curry
    ⟨fun w => ⟨pushLeft i j (m (w.2,w.1)).val,(m (w.2,w.1)).property⟩,by fun_prop⟩
  let q : C({y // pushRight i j y ∈ S},C(I,↥S)) := ContinuousMap.curry
    ⟨fun w => ⟨pushRight i j (n (w.2,w.1)).val,(n (w.2,w.1)).property⟩,by fun_prop⟩
  obtain ⟨D,hl,hr⟩ := pieceDesc i j hS p q fun a h k => ContinuousMap.ext fun t =>
    Subtype.ext (by
      change pushLeft i j (m (t,⟨i a,h⟩)).val = pushRight i j (n (t,⟨j a,k⟩)).val
      rw [fixm,fixn]; exact pushCommutes i j a)
  refine Homotopic.symm ⟨⟨⟨fun w => D w.2 w.1,by fun_prop⟩,?_,?_⟩⟩
  · rintro ⟨z,h⟩
    induction z using Quot.ind with
    | _ w =>
      cases w with
      | inl x =>
        refine (DFunLike.congr_fun (hl x h) 0).trans (Subtype.ext ?_)
        exact congrArg (fun y => pushLeft i j (Subtype.val y)) (m0 ⟨x,h⟩)
      | inr x =>
        refine (DFunLike.congr_fun (hr x h) 0).trans (Subtype.ext ?_)
        exact congrArg (fun y => pushRight i j (Subtype.val y)) (n0 ⟨x,h⟩)
  · rintro ⟨z,h⟩
    induction z using Quot.ind with
    | _ w =>
      cases w with
      | inl x => exact (DFunLike.congr_fun (hl x h) 1).trans (Subtype.ext (m1 x h).symm)
      | inr x => exact (DFunLike.congr_fun (hr x h) 1).trans (Subtype.ext (n1 x h).symm)

variable {i j} (c : Collar i) (d : Collar j)

/-- The height of the right collar, extended by one over the left piece. -/
def levelR : C(Pushout i j,ℝ) := pushDesc i j (.const X 1) d.height
  (funext fun a => (d.rim a).symm)
def levelL : C(Pushout i j,ℝ) := pushDesc i j c.height (.const Y 1) (funext c.rim)

def openL : Set (Pushout i j) := {x | 0 < levelR d x}
def openR : Set (Pushout i j) := {x | 0 < levelL c x}

theorem collarCover : TwoOpen (openL d) (openR c) :=
  ⟨isOpen_lt continuous_const (levelR d).continuous,isOpen_lt continuous_const (levelL c).continuous,
    eq_univ_of_forall (Quot.ind fun w => by
      cases w with
      | inl x => exact .inl (show (0:ℝ) < 1 from one_pos)
      | inr y => exact .inr (show (0:ℝ) < 1 from one_pos))⟩

include c in
/-- The left piece is a deformation retract of its collared neighborhood. -/
theorem coreL : ∃ E : X ≃ₕ ↥(openL d), ∀ x, (E x).val = pushLeft i j x := by
  obtain ⟨r,hl,hr⟩ := pieceDesc i j (collarCover c d).left ⟨Subtype.val,continuous_subtype_val⟩
    (i.comp d.back) (fun a h k => congrArg i (d.back_rim a k).symm)
  let f : C(X,↥(openL d)) := ⟨fun x => ⟨pushLeft i j x,show (0:ℝ) < 1 from one_pos⟩,by fun_prop⟩
  refine ⟨⟨f,r,?_,?_⟩,fun _ => rfl⟩
  · rw [show r.comp f = .id _ from ContinuousMap.ext fun x => hl x _]
  · refine pieceMove i j (collarCover c d).left ⟨Prod.snd,continuous_snd⟩ d.slide
      (fun _ _ _ => rfl) d.slide_rim (fun _ => rfl) d.slide_zero _ (fun x h => ?_) fun y h => ?_
    · exact congrArg (pushLeft i j) (hl x h)
    · exact (congrArg (pushLeft i j) (hr y h)).trans ((pushCommutes i j _).trans
        (congrArg (pushRight i j) (d.slide_one ⟨y,h⟩).symm))

include d in
theorem coreR : ∃ E : Y ≃ₕ ↥(openR c), ∀ y, (E y).val = pushRight i j y := by
  obtain ⟨r,hl,hr⟩ := pieceDesc i j (collarCover c d).right (j.comp c.back)
    ⟨Subtype.val,continuous_subtype_val⟩ (fun a h k => congrArg j (c.back_rim a h))
  let f : C(Y,↥(openR c)) := ⟨fun x => ⟨pushRight i j x,show (0:ℝ) < 1 from one_pos⟩,by fun_prop⟩
  refine ⟨⟨f,r,?_,?_⟩,fun _ => rfl⟩
  · rw [show r.comp f = .id _ from ContinuousMap.ext fun x => hr x _]
  · refine pieceMove i j (collarCover c d).right c.slide ⟨Prod.snd,continuous_snd⟩
      c.slide_rim (fun _ _ _ => rfl) c.slide_zero (fun _ => rfl) _ (fun x h => ?_) fun y h => ?_
    · exact (congrArg (pushRight i j) (hl x h)).trans ((pushCommutes i j _).symm.trans
        (congrArg (pushLeft i j) (c.slide_one ⟨x,h⟩).symm))
    · exact congrArg (pushRight i j) (hr y h)

/-- The seam is a deformation retract of the overlap of the two collars. -/
theorem coreSeam : ∃ E : A ≃ₕ ↥(openL d ∩ openR c), ∀ a, (E a).val = pushLeft i j (i a) := by
  have hS := (collarCover c d).left.inter (collarCover c d).right
  obtain ⟨r,hl,hr⟩ := pieceDesc i j hS
    (c.back.comp ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩)
    (d.back.comp ⟨fun y => ⟨y.val,y.property.1⟩,continuous_subtype_val.subtype_mk _⟩)
    (fun a h k => (c.back_rim a _).trans (d.back_rim a _).symm)
  let f : C(A,↥(openL d ∩ openR c)) := ⟨fun a => ⟨pushLeft i j (i a),show (0:ℝ) < 1 from one_pos,
    show 0 < c.height (i a) by rw [c.rim]; exact one_pos⟩,by fun_prop⟩
  refine ⟨⟨f,r,?_,?_⟩,fun _ => rfl⟩
  · rw [show r.comp f = .id _ from ContinuousMap.ext fun a => (hl (i a) _).trans (c.back_rim a _)]
  · refine pieceMove i j hS
      ⟨fun w => ⟨(c.slide (w.1,⟨w.2.val,w.2.property.2⟩)).val,show (0:ℝ) < 1 from one_pos,
        (c.slide _).property⟩,by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (c.slide.continuous.comp
          (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)))) _⟩
      ⟨fun w => ⟨(d.slide (w.1,⟨w.2.val,w.2.property.1⟩)).val,(d.slide _).property,
        show (0:ℝ) < 1 from one_pos⟩,by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (d.slide.continuous.comp
          (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)))) _⟩
      (fun t a h => c.slide_rim t a h.2) (fun t a h => d.slide_rim t a h.1)
      (fun x => Subtype.ext (show (c.slide (0,⟨x.val,x.property.2⟩)).val = x.val by rw [c.slide_zero]))
      (fun x => Subtype.ext (show (d.slide (0,⟨x.val,x.property.1⟩)).val = x.val by rw [d.slide_zero]))
      _ (fun x h => ?_) fun y h => ?_
    · exact (congrArg (fun a => pushLeft i j (i a)) (hl x h)).trans
        (congrArg (pushLeft i j) (c.slide_one ⟨x,h.2⟩).symm)
    · exact (congrArg (fun a => pushLeft i j (i a)) (hr y h)).trans ((pushCommutes i j _).trans
        (congrArg (pushRight i j) (d.slide_one ⟨y,h.1⟩).symm))
end

section
variable {W U V X W' U' V' : Type} [Group W] [Group U] [Group V] [Group X]
  [Group W'] [Group U'] [Group V']

/-- A group pushout may be read through isomorphisms of its three corners. -/
theorem GroupPushout.read {a : W →* U} {b : W →* V} {i : U →* X} {j : V →* X}
    (P : GroupPushout a b i j) {a' : W' →* U'} {b' : W' →* V'} (α : W ≃* W') (φ : U ≃* U')
    (ψ : V ≃* V') (ha : ∀ w, φ (a w) = a' (α w)) (hb : ∀ w, ψ (b w) = b' (α w)) :
    GroupPushout a' b' (i.comp φ.symm.toMonoidHom) (j.comp ψ.symm.toMonoidHom) := by
  have ha' (w) : φ.symm (a' w) = a (α.symm w) :=
    φ.symm_apply_eq.mpr ((congrArg a' (α.apply_symm_apply w)).symm.trans (ha _).symm)
  have hb' (w) : ψ.symm (b' w) = b (α.symm w) :=
    ψ.symm_apply_eq.mpr ((congrArg b' (α.apply_symm_apply w)).symm.trans (hb _).symm)
  refine ⟨MonoidHom.ext fun w => ?_,fun {T} _ f k h => ?_⟩
  · exact (congrArg i (ha' w)).trans ((DFunLike.congr_fun P.comm _).trans (congrArg j (hb' w)).symm)
  · obtain ⟨D,⟨h0,h1⟩,u⟩ := P.desc (f.comp φ.toMonoidHom) (k.comp ψ.toMonoidHom)
      (MonoidHom.ext fun w => (congrArg f (ha w)).trans
        ((DFunLike.congr_fun h (α w)).trans (congrArg k (hb w)).symm))
    refine ⟨D,⟨MonoidHom.ext fun q => ?_,MonoidHom.ext fun q => ?_⟩,fun D' ⟨l,r⟩ => u D' ⟨?_,?_⟩⟩
    · exact (DFunLike.congr_fun h0 (φ.symm q)).trans (congrArg f (φ.apply_symm_apply q))
    · exact (DFunLike.congr_fun h1 (ψ.symm q)).trans (congrArg k (ψ.apply_symm_apply q))
    · refine MonoidHom.ext fun q => Eq.trans ?_ (DFunLike.congr_fun l (φ q))
      exact congrArg (fun s => D' (i s)) (φ.symm_apply_apply q).symm
    · refine MonoidHom.ext fun q => Eq.trans ?_ (DFunLike.congr_fun r (ψ q))
      exact congrArg (fun s => D' (j s)) (ψ.symm_apply_apply q).symm
end

section
variable {A X Y K : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K]

private theorem readThrough {H : Type} [Group H] (E : Y ≃ₕ K) (j : C(A,Y)) (f : C(A,K))
    (e : f = E.toFun.comp j) (a : A) (ψ : FundamentalGroup Y (j a) ≃* H) :
    ∃ χ : FundamentalGroup K (f a) ≃* H,
      ∀ w, χ (FundamentalGroup.map f a w) = ψ (FundamentalGroup.map j a w) := by
  subst e
  refine ⟨(corollary_7_1_17 E (j a)).symm.trans ψ,fun w => ?_⟩
  refine congrArg ψ ((MulEquiv.symm_apply_eq _).mpr ?_)
  induction w using Quotient.ind with | _ p => rfl

/-- Van Kampen for two spaces glued along a collared seam. -/
theorem collaredGroup [PathConnectedSpace A] {i : C(A,X)} {j : C(A,Y)} (c : Collar i)
    (d : Collar j) (a : A) {W G H T : Type} [Group W] [Group G] [Group H] [Group T]
    (α : FundamentalGroup A a ≃* W) (φ : FundamentalGroup X (i a) ≃* G)
    (ψ : FundamentalGroup Y (j a) ≃* H) {u : W →* G} {v : W →* H} {k : G →* T} {l : H →* T}
    (hu : ∀ w, φ (FundamentalGroup.map i a w) = u (α w))
    (hv : ∀ w, ψ (FundamentalGroup.map j a w) = v (α w)) (P : GroupPushout u v k l) :
    Nonempty (FundamentalGroup (Pushout i j) (pushLeft i j (i a)) ≃* T) := by
  obtain ⟨E,hE⟩ := coreSeam c d
  obtain ⟨F,hF⟩ := coreL c d
  obtain ⟨F',hF'⟩ := coreR c d
  have o := collarCover c d
  letI : PathConnectedSpace ↥(openL d ∩ openR c) := joinedAcross E.symm
  have Q := corollary_7_2_7 o (E a) PathConnectedSpace.joined
  obtain ⟨φ',h⟩ := readThrough F i ((inc inter_subset_left).comp E.toFun)
    (ContinuousMap.ext fun a => Subtype.ext ((hE a).trans (hF _).symm)) a φ
  obtain ⟨ψ',h'⟩ := readThrough F' j ((inc inter_subset_right).comp E.toFun)
    (ContinuousMap.ext fun a => Subtype.ext
      ((hE a).trans ((pushCommutes i j a).trans (hF' _).symm))) a ψ
  let β := corollary_7_1_17 E a
  have R := Q.read (a' := u) (b' := v) (β.symm.trans α) φ' ψ' (fun w => by
      obtain ⟨q,rfl⟩ := β.surjective w
      refine Eq.trans ?_ ((h q).trans ((hu q).trans
        (congrArg (fun s => u (α s)) (β.symm_apply_apply q).symm)))
      refine congrArg φ' ?_
      induction q using Quotient.ind with | _ p => rfl) (fun w => by
      obtain ⟨q,rfl⟩ := β.surjective w
      refine Eq.trans ?_ ((h' q).trans ((hv q).trans
        (congrArg (fun s => v (α s)) (β.symm_apply_apply q).symm)))
      refine congrArg ψ' ?_
      induction q using Quotient.ind with | _ p => rfl)
  obtain ⟨D,_,_⟩ := R.agree P
  exact hE a ▸ ⟨D⟩
end
end Laures.ABasicCourseInTopology.Chapter07
