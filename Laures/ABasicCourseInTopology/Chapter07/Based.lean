import Laures.ABasicCourseInTopology.Chapter07.Marks

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open CategoryTheory Chapter06 Set
universe u

structure GroupPushout {W U V X : Type u} [Group W] [Group U] [Group V] [Group X]
    (a : W →* U) (b : W →* V) (i : U →* X) (j : V →* X) : Prop where
  comm : i.comp a = j.comp b
  desc : ∀ {T : Type u} [Group T] (f : U →* T) (g : V →* T), f.comp a = g.comp b →
    ∃! d : X →* T, d.comp i = f ∧ d.comp j = g

lemma GroupPushout.ext {W U V X T : Type u} [Group W] [Group U] [Group V] [Group X] [Group T]
    {a : W →* U} {b : W →* V} {i : U →* X} {j : V →* X}
    (h : GroupPushout a b i j) {f g : X →* T}
    (l : f.comp i = g.comp i) (r : f.comp j = g.comp j) : f = g :=
  (h.desc (g.comp i) (g.comp j) (congrArg (g.comp ·) h.comm)).unique ⟨l,r⟩ ⟨rfl,rfl⟩

section Isolated
variable {C E : Type u} [Groupoid.{u} C] [Groupoid.{u} E] {G : Type u} [Group G]

-- The one-object target lives in the same universe as the marked groupoids.
structure Vertex (G : Type u) : Type u where

instance : Groupoid (Vertex G) where
  Hom _ _ := G
  comp f g := g * f
  id _ := 1
  inv f := f⁻¹
  comp_id := one_mul
  id_comp := mul_one
  assoc f g h := (mul_assoc h g f).symm
  inv_comp := mul_inv_cancel
  comp_inv := inv_mul_cancel

def Isolated (x : C) := ∀ y : C, (x ⟶ y) → x = y

open scoped Classical in
def isolate (x : C) (h : Isolated x) (f : End x →* G) : C ⥤ Vertex G where
  obj _ := ⟨⟩
  map {a b} p := if e : x = a then f (eqToHom e ≫ p ≫ eqToHom (h b (eqToHom e ≫ p)).symm) else 1
  map_id a := by
    split
    · subst a
      have identity : 𝟙 x ≫ 𝟙 x ≫ 𝟙 x = (1 : End x) := by simp [End.one_def]
      exact (congrArg f identity).trans f.map_one
    · rfl
  map_comp {a b c} p q := by
    by_cases e : x = a
    · subst a
      have d := h b p
      subst b
      have d := h c q
      subst c
      simp only [dif_pos rfl,eqToHom_refl,Category.id_comp,Category.comp_id]
      exact map_mul f (show End x from q) (show End x from p)
    · have d : x ≠ b := by
        rintro rfl
        exact e (h _ (inv p))
      simp only [dif_neg e,dif_neg d]
      exact (one_mul (1 : G)).symm

lemma isolate_end (x : C) (h : Isolated x) (f : End x →* G) (p : End x) :
    (isolate x h f).map p = f p := by simp [isolate]

lemma isolate_comp (F : C ⥤ E) (x : C) (h : Isolated x) (k : Isolated (F.obj x))
    (inj : Function.Injective F.obj) (g : End (F.obj x) →* G) :
    F ⋙ isolate _ k g = isolate x h (g.comp (F.mapEnd x)) := by
  refine Functor.hext ?_ ?_
  · exact fun _ => rfl
  intro a b p
  by_cases e : x = a
  · subst a
    have e := h b p
    subst b
    change HEq ((isolate _ k g).map (F.map p)) ((isolate _ h _).map p)
    rw [isolate_end,isolate_end]
    rfl
  · simp [isolate,e,show F.obj x ≠ F.obj a from inj.ne e]

def vertexMap (F : C ⥤ Vertex G) (x : C) : End x →* G where
  toFun p := F.map p
  map_one' := F.map_id x
  map_mul' a b := F.map_comp b a

private lemma identityConjugation (point : C) :
    (eqToIso (rfl : point = point)).conj.toMonoidHom = MonoidHom.id (End point) := by
  ext arrow
  simp [Iso.conj_apply]

theorem end_pushout {W U V X : Type u} [Groupoid.{u} W] [Groupoid.{u} U]
    [Groupoid.{u} V] [Groupoid.{u} X] (a : W ⥤ U) (b : W ⥤ V) (i : U ⥤ X) (j : V ⥤ X)
    (p : IsPushout (C := Grpd.{u,u}) (Z := Grpd.of W) (X := Grpd.of U) (Y := Grpd.of V)
      (P := Grpd.of X) a b i j) (x : W)
    (h : Isolated x) (u : Isolated (a.obj x)) (v : Isolated (b.obj x))
    (z : Isolated (i.obj (a.obj x))) (ha : Function.Injective a.obj) (hb : Function.Injective b.obj)
    (hi : Function.Injective i.obj) (hj : Function.Injective j.obj) :
    ∀ (y : X) (l : i.obj (a.obj x) = y) (r : j.obj (b.obj x) = y),
    GroupPushout (a.mapEnd x) (b.mapEnd x)
      ((eqToIso l).conj.toMonoidHom.comp (i.mapEnd _))
      ((eqToIso r).conj.toMonoidHom.comp (j.mapEnd _)) := by
  intro y l r
  have changePoint {D : Type u} [Groupoid.{u} D] (F : D ⥤ X) (a : D)
      (e : F.obj a = y) (k : Isolated a) (inj : Function.Injective F.obj)
      (hy : Isolated y) {T : Type u} [Group T] (g : End y →* T) :
      F ⋙ isolate y hy g =
        isolate a k (g.comp ((eqToIso e).conj.toMonoidHom.comp (F.mapEnd a))) := by
    cases e
    rw [identityConjugation]
    exact isolate_comp F a k hy inj g
  have hy : Isolated y := l ▸ z
  constructor
  · have c : a ⋙ i = b ⋙ j := p.w
    ext f
    let assign (F : W ⥤ X) (e : F.obj x = y) := (eqToIso e).conj (F.map f)
    change assign (a ⋙ i) l = assign (b ⋙ j) r
    exact (show ∀ (F K : W ⥤ X) (e : F.obj x = y) (d : K.obj x = y), F = K →
      assign F e = assign K d by rintro _ _ _ _ rfl; rfl) _ _ _ _ c
  · intro T _ f g e
    have compat : a ⋙ isolate _ u f = b ⋙ isolate _ v g := by
      rw [isolate_comp a x h u ha,isolate_comp b x h v hb,e]
    obtain ⟨F,hf,hg⟩ := p.exists_desc (W := Grpd.of (Vertex T)) (isolate _ u f) (isolate _ v g) compat
    have restrict {D : Type u} [Groupoid.{u} D] (K : D ⥤ X) (d : D)
        (e : K.obj d = y) (k : Isolated d) (m : End d →* T)
        (hm : K ⋙ F = isolate d k m) :
        (vertexMap F y).comp ((eqToIso e).conj.toMonoidHom.comp (K.mapEnd d)) = m := by
      cases e
      rw [identityConjugation]
      ext t
      have mapped := congrArg (fun A : D ⥤ Vertex T => vertexMap A d t) hm
      exact mapped.trans (isolate_end d k m t)
    refine ⟨vertexMap F y,⟨restrict i _ l u f hf,restrict j _ r v g hg⟩,?_⟩
    rintro d ⟨hd,kd⟩
    have eq : isolate y hy d = F := p.hom_ext (W := Grpd.of (Vertex T))
      ((changePoint i _ l u hi hy d).trans ((congrArg (isolate _ u) hd).trans hf.symm))
      ((changePoint j _ r v hj hy d).trans ((congrArg (isolate _ v) kd).trans hg.symm))
    rw [← eq]
    exact MonoidHom.ext fun t => (isolate_end y hy d t).symm
end Isolated

variable {X : Type u} [TopologicalSpace X] {U V : Set X}

theorem figure_7_9 (o : TwoOpen U V) (x : ↥(U ∩ V)) (c : PairwiseJoined ↥(U ∩ V))
    (y : U) (h : Joined x.val y.val) : Joined (inc inter_subset_left x) y := by
  let a : Components U → Prop := fun t => ZerothHomotopy.mk (inc inter_subset_left x) = t
  obtain ⟨d,⟨l,_⟩,_⟩ := theorem_6_2_12 o.left o.right o.cover a (fun _ => True) (by
    rintro ⟨z⟩
    exact eq_true (ZerothHomotopy.sound ((c x z).somePath.map (inc inter_subset_left).continuous)))
  have e : a (ZerothHomotopy.mk (inc inter_subset_left x)) = a (ZerothHomotopy.mk y) := by
    rw [← l]
    exact congrArg d (Quotient.sound h)
  exact Quotient.exact (e.mp rfl)
abbrev ComponentRestriction := @figure_7_9

def retained (x : X) := {y | Joined x y → x = y}

lemma retained_isolated {Y : Type u} [TopologicalSpace Y] (f : C(Y,X))
    (hf : Function.Injective f) (x : Y) :
    Isolated (⟨⟨x⟩,fun _ => rfl⟩ : Marked (fun y : PathGroupoid Y => f y.as ∈ retained (f x))) := by
  rintro ⟨⟨y⟩,hy⟩ ⟨p⟩
  have eq : x = y := hf (hy ⟨p.map f.continuous⟩)
  subst y; rfl

theorem corollary_7_2_7 (o : TwoOpen U V) (x : ↥(U ∩ V)) (c : PairwiseJoined ↥(U ∩ V)) :
    GroupPushout (FundamentalGroup.map (inc inter_subset_left) x)
      (FundamentalGroup.map (inc inter_subset_right) x)
      (FundamentalGroup.map (into U) (inc inter_subset_left x))
      (FundamentalGroup.map (into V) (inc inter_subset_right x)) := by
  let A := retained x.val
  have hu : Hits A U := by
    intro y
    by_cases e : Joined x.val y.val
    · exact ⟨_,fun _ => rfl,figure_7_9 o x c y e⟩
    exact ⟨y,fun h => (e h).elim,Joined.refl _⟩
  have hv : Hits A V := by
    intro y
    by_cases e : Joined x.val y.val
    · let t : C(↥(U ∩ V),↥(V ∩ U)) := inc (by rw [inter_comm])
      have k : PairwiseJoined ↥(V ∩ U) := by rw [inter_comm]; exact c
      exact ⟨_,fun _ => rfl,figure_7_9 ⟨o.right,o.left,by rw [union_comm,o.cover]⟩ (t x) k y e⟩
    exact ⟨y,fun h => (e h).elim,Joined.refl _⟩
  have hw : Hits A (U ∩ V) := fun y => ⟨x,fun _ => rfl,c x y⟩
  let z : Marked (over A (U ∩ V)) := ⟨⟨x⟩,fun _ => rfl⟩
  have inj {C E : Type u} [Groupoid.{u} C] [Groupoid.{u} E] (F : C ⥤ E) (P : E → Prop)
      (k : Function.Injective F.obj) : Function.Injective (onMarks F P).obj := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    have d : a = b := k (congrArg p149_l11.pt eq)
    subst b; rfl
  have q := end_pushout (mLeft A U V) (mRight A U V) (mInc A U) (mInc A V)
    (corollary_7_2_5 A o hu hv hw) z
    (retained_isolated (into _) Subtype.val_injective x)
    (retained_isolated (into _) Subtype.val_injective (inc inter_subset_left x))
    (retained_isolated (into _) Subtype.val_injective (inc inter_subset_right x))
    (retained_isolated (.id _) Function.injective_id x.val)
    (inj _ _ (by rintro ⟨a⟩ ⟨b⟩ h; exact FundamentalGroupoid.ext (Subtype.ext
      (congrArg (fun z => z.as.val) h))))
    (inj _ _ (by rintro ⟨a⟩ ⟨b⟩ h; exact FundamentalGroupoid.ext (Subtype.ext
      (congrArg (fun z => z.as.val) h))))
    (inj _ _ (by rintro ⟨a⟩ ⟨b⟩ h; exact FundamentalGroupoid.ext (Subtype.ext
      (congrArg FundamentalGroupoid.as h))))
    (inj _ _ (by rintro ⟨a⟩ ⟨b⟩ h; exact FundamentalGroupoid.ext (Subtype.ext
      (congrArg FundamentalGroupoid.as h)))) _ rfl rfl
  rw [identityConjugation] at q
  erw [identityConjugation] at q
  exact q
abbrev VanKampenBased := @corollary_7_2_7

theorem p152_l04 (o : TwoOpen U V) [SimplyConnectedSpace ↥U] [SimplyConnectedSpace ↥V]
    [PathConnectedSpace ↥(U ∩ V)] : SimplyConnectedSpace X := by
  let x := Classical.arbitrary ↥(U ∩ V)
  have t := corollary_7_2_7 o x PathConnectedSpace.joined
  have agree {G : Type u} [Group G] [Subsingleton G]
      (left right : G →* FundamentalGroup X x.val) : left = right := by
    refine MonoidHom.ext fun element => ?_
    rw [Subsingleton.elim element 1,left.map_one,right.map_one]
  have k : MonoidHom.id (FundamentalGroup X x.val) = 1 := t.ext (agree _ _) (agree _ _)
  have join (y : X) : Joined x.val y := by
    rcases o.mem y with h|h
    · exact ⟨(PathConnectedSpace.somePath (inc inter_subset_left x) (⟨y,h⟩ : U)).map (into U).continuous⟩
    exact ⟨(PathConnectedSpace.somePath (inc inter_subset_right x) (⟨y,h⟩ : V)).map (into V).continuous⟩
  exact p142_l20.mpr ⟨fun y z => (join y).symm.trans (join z),x.val,
    ⟨fun a b => (DFunLike.congr_fun k a).trans (DFunLike.congr_fun k b).symm⟩⟩
abbrev SimplyConnectedOpenUnion := @p152_l04

end Laures.ABasicCourseInTopology.Chapter07
