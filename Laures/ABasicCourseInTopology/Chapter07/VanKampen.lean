import Laures.ABasicCourseInTopology.Chapter07.Transport
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 CategoryTheory Set
open scoped unitInterval
universe u

section Pushouts
variable {C : Type*} [Category C] {A B E P Q : C}
  {a : A ⟶ B} {b : A ⟶ E} {i : B ⟶ P} {j : E ⟶ P}

abbrev definition_7_2_1 (a : A ⟶ B) (b : A ⟶ E) (i : B ⟶ P) (j : E ⟶ P) :=
  IsPushout a b i j
abbrev Cocartesian := @definition_7_2_1

theorem p144_l22 (w : a ≫ i = b ≫ j) :
    IsPushout a b i j ↔ ∀ (T : C) (f : B ⟶ T) (g : E ⟶ T), a ≫ f = b ≫ g →
      ∃! d : P ⟶ T, i ≫ d = f ∧ j ≫ d = g := by
  constructor
  · intro h T f g e
    exact ⟨h.desc f g e,⟨h.inl_desc ..,h.inr_desc ..⟩,fun k t =>
      h.hom_ext (t.1.trans (h.inl_desc ..).symm) (t.2.trans (h.inr_desc ..).symm)⟩
  · intro h
    refine IsPushout.mk' w ?_ (fun T f g e => (h T f g e).exists)
    intro T f g l r
    exact (h T (i ≫ g) (j ≫ g) (by rw [← Category.assoc,w,Category.assoc])).unique
      ⟨l,r⟩ ⟨rfl,rfl⟩
abbrev UniqueDescent := @p144_l22

def remark_7_2_2 {i' : B ⟶ Q} {j' : E ⟶ Q} (h : IsPushout a b i j)
    (k : IsPushout a b i' j') : P ≅ Q := h.isoIsPushout _ _ k
abbrev CanonicalPushoutIso := @remark_7_2_2

theorem p150_l06 {A' B' E' P' : C}
    {a' : A' ⟶ B'} {b' : A' ⟶ E'} {i' : B' ⟶ P'} {j' : E' ⟶ P'}
    (h : IsPushout a b i j) (w : a' ≫ i' = b' ≫ j')
    (rA : A ⟶ A') (rB : B ⟶ B') (rE : E ⟶ E') (rP : P ⟶ P')
    (sB : B' ⟶ B) (sE : E' ⟶ E) (sP : P' ⟶ P)
    (l : a ≫ rB = rA ≫ a') (r : b ≫ rE = rA ≫ b')
    (u : i ≫ rP = rB ≫ i') (v : j ≫ rP = rE ≫ j')
    (z : i' ≫ sP = sB ≫ i) (t : j' ≫ sP = sE ≫ j)
    (pB : sB ≫ rB = 𝟙 _) (pE : sE ≫ rE = 𝟙 _) (pP : sP ≫ rP = 𝟙 _) :
    IsPushout a' b' i' j' := by
  apply IsPushout.mk' w
  · intro T f g left right
    have e : rP ≫ f = rP ≫ g := h.hom_ext
      (by simp only [← Category.assoc,u]; rw [Category.assoc,left,Category.assoc])
      (by simp only [← Category.assoc,v]; rw [Category.assoc,right,Category.assoc])
    simpa only [← Category.assoc,pP,Category.id_comp] using congrArg (sP ≫ ·) e
  · intro T f g e
    obtain ⟨d,hd,kd⟩ := h.exists_desc (rB ≫ f) (rE ≫ g)
      (by rw [← Category.assoc,l,Category.assoc,e,← Category.assoc,← r,Category.assoc])
    exact ⟨sP ≫ d,by rw [← Category.assoc,z,Category.assoc,hd,← Category.assoc,pB,Category.id_comp],
      by rw [← Category.assoc,t,Category.assoc,kd,← Category.assoc,pE,Category.id_comp]⟩
abbrev RetractOfPushout := @p150_l06
end Pushouts

variable {X D : Type*} [TopologicalSpace X] [Groupoid D] {U V : Set X}

abbrev restrictLeft (U V : Set X) := FundamentalGroupoid.map
  (inc (inter_subset_left : U ∩ V ⊆ U))
abbrev restrictRight (U V : Set X) := FundamentalGroupoid.map
  (inc (inter_subset_right : U ∩ V ⊆ V))
abbrev inclusion (U : Set X) := FundamentalGroupoid.map (into U)

theorem p144_l15 (U V : Set X) :
    restrictLeft U V ⋙ inclusion U = restrictRight U V ⋙ inclusion V := by
  rw [restrictLeft,restrictRight,inclusion,inclusion,← FundamentalGroupoid.map_comp,
    ← FundamentalGroupoid.map_comp]
  rfl
abbrev InclusionSquare := @p144_l15

def imageArrow (F : PathGroupoid X ⥤ D) {x y : X} (p : Path x y) :=
  F.map (⟦p⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)

lemma image_eq {F G : PathGroupoid X ⥤ D} (e : F = G) {x y : X} (p : Path x y) :
    HEq (imageArrow F p) (imageArrow G p) := by cases e; rfl

lemma image_heq (F : PathGroupoid X ⥤ D) {x y x' y' : X} {p : Path x y} {q : Path x' y'}
    (h : ∀ t, p t = q t) : HEq (imageArrow F p) (imageArrow F q) := by
  have a : x = x' := p.source.symm.trans ((h 0).trans q.source)
  have b : y = y' := p.target.symm.trans ((h 1).trans q.target)
  subst x' y'
  cases Path.ext (funext h)
  rfl

def inside {x y : X} (p : Path x y) (U : Set X) (h : ∀ t, p t ∈ U) :
    Path (⟨p 0,h 0⟩ : U) ⟨p 1,h 1⟩ :=
  ⟨⟨fun t => ⟨p t,h t⟩,p.continuous.subtype_mk _⟩,rfl,rfl⟩

section Compatible
variable (F : PathGroupoid ↥U ⥤ D) (G : PathGroupoid ↥V ⥤ D)
  (e : restrictLeft U V ⋙ F = restrictRight U V ⋙ G)
include e

lemma overlap_obj (x : X) (hx : x ∈ U) (hy : x ∈ V) :
    F.obj ⟨⟨x,hx⟩⟩ = G.obj ⟨⟨x,hy⟩⟩ :=
  congrArg (fun R => R.obj ⟨⟨x,hx,hy⟩⟩) e

theorem p148_l12 {x y : X} (p : Path x y) (h : ∀ t, p t ∈ U) (k : ∀ t, p t ∈ V) :
    HEq (imageArrow F (inside p U h)) (imageArrow G (inside p V k)) :=
  image_eq e (inside p (U ∩ V) fun t => ⟨h t,k t⟩)

lemma compatible_data (o : TwoOpen U V) :
    ∃ (B : X → D) (L : LocalData U V B),
      inclusion U ⋙ L.p149_l04 = F ∧ inclusion V ⋙ L.p149_l04 = G := by
  classical
  let B (x : X) := if h : x ∈ U then F.obj ⟨⟨x,h⟩⟩ else
    G.obj ⟨⟨x,(o.mem x).resolve_left h⟩⟩
  have l (x : U) : B x = F.obj ⟨x⟩ := dif_pos x.property
  have r (x : V) : B x = G.obj ⟨x⟩ := by
    by_cases h : x.val ∈ U
    · exact (dif_pos h).trans (overlap_obj F G e x h x.property)
    exact dif_neg h
  have chooseLabel {x y : X} (p : Path x y) (s : Small U V p) :
      ∃ f : B x ⟶ B y,
        (∀ h, HEq f (imageArrow F (inside p U h))) ∧
        (∀ k, HEq f (imageArrow G (inside p V k))) := by
    by_cases h : ∀ t, p t ∈ U
    · let a := (congrArg B p.source.symm).trans (l ⟨_,h 0⟩)
      let b := (congrArg B p.target.symm).trans (l ⟨_,h 1⟩)
      let f := eqToHom a ≫ imageArrow F (inside p U h) ≫ eqToHom b.symm
      have w := (conj_eqToHom_iff_heq f (imageArrow F (inside p U h)) a b).mp rfl
      exact ⟨f,fun _ => w,fun k => w.trans (p148_l12 F G e p h k)⟩
    let k := Or.resolve_left s h
    let a := (congrArg B p.source.symm).trans (r ⟨_,k 0⟩)
    let b := (congrArg B p.target.symm).trans (r ⟨_,k 1⟩)
    let f := eqToHom a ≫ imageArrow G (inside p V k) ≫ eqToHom b.symm
    exact ⟨f,fun hh => (h hh).elim,fun _ =>
      (conj_eqToHom_iff_heq f (imageArrow G (inside p V k)) a b).mp rfl⟩
  have left {x y : U} (p : Path x y) (s : Small U V (p.map (into U).continuous)) :
      HEq (chooseLabel _ s).choose (imageArrow F p) :=
    ((chooseLabel _ s).choose_spec.1 (fun t => (p t).property)).trans
      (image_heq F (fun _ => rfl))
  have right {x y : V} (p : Path x y) (s : Small U V (p.map (into V).continuous)) :
      HEq (chooseLabel _ s).choose (imageArrow G p) :=
    ((chooseLabel _ s).choose_spec.2 (fun t => (p t).property)).trans
      (image_heq G (fun _ => rfl))
  let L : LocalData U V B := {
    cover := o
    read := fun p h => (chooseLabel p h).choose
    chart := by
      rintro W (rfl|rfl)
      · exact ⟨F,l,left⟩
      · exact ⟨G,r,right⟩ }
  refine ⟨B,L,Functor.hext (fun x => l x.as) ?_,Functor.hext (fun x => r x.as) ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
    have s : Small U V (p.map (into U).continuous) := .inl (fun t => (p t).property)
    exact (heq_of_eq (L.send_short _ s)).trans (left p s)
  · rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
    have s : Small U V (p.map (into V).continuous) := .inr (fun t => (p t).property)
    exact (heq_of_eq (L.send_short _ s)).trans (right p s)
end Compatible
abbrev SwitchChart := @p148_l12

theorem p147_l22 (o : TwoOpen U V) {F G : PathGroupoid X ⥤ D}
    (l : inclusion U ⋙ F = inclusion U ⋙ G) (r : inclusion V ⋙ F = inclusion V ⋙ G) :
    F = G := by
  have obj (x : X) : F.obj ⟨x⟩ = G.obj ⟨x⟩ := by
    rcases o.mem x with h|h
    · exact congrArg (fun R => R.obj ⟨⟨x,h⟩⟩) l
    · exact congrArg (fun R => R.obj ⟨⟨x,h⟩⟩) r
  apply Functor.hext (fun a => obj a.as)
  rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
  have loc {W : Set X} (e : inclusion W ⋙ F = inclusion W ⋙ G)
      {u v : X} (q : Path u v) (h : ∀ t, q t ∈ W) : HEq (imageArrow F q) (imageArrow G q) := by
    let w := (inside q W h).map (into W).continuous
    have eq (t : I) : q t = w t := rfl
    exact (image_heq F eq).trans ((image_eq e (inside q W h)).trans (image_heq G eq).symm)
  let P (a b : I) := HEq (imageArrow F (p.subpath a b)) (imageArrow G (p.subpath a b))
  have step (a b c : I) (_ : a ≤ b) (_ : b ≤ c) (h : P a b) (k : P b c) : P a c := by
    have law (R : PathGroupoid X ⥤ D) :
        imageArrow R (p.subpath a c) = imageArrow R (p.subpath a b) ≫ imageArrow R (p.subpath b c) := by
      unfold imageArrow
      rw [← R.map_comp]
      exact congrArg R.map (Path.Homotopic.Quotient.eq.mpr
        ⟨Path.Homotopy.subpathTransSubpath p a b c⟩).symm
    unfold P
    rw [law,law]
    exact compose_heq (obj _) (obj _) (obj _) h k
  have hp := interval_induction o p.toContinuousMap P step
    (fun a b _ h => h.elim (loc l (p.subpath a b)) (loc r (p.subpath a b))) zero_le_one
  have eq (t : I) : p t = p.subpath 0 1 t := by simp
  exact (image_heq F eq).trans (HEq.trans hp (image_heq G eq).symm)
abbrev UniquenessOnChartArrows := @p147_l22

theorem theorem_7_2_4 (o : TwoOpen U V)
    (F : PathGroupoid ↥U ⥤ D) (G : PathGroupoid ↥V ⥤ D)
    (e : restrictLeft U V ⋙ F = restrictRight U V ⋙ G) :
    ∃! H : PathGroupoid X ⥤ D, inclusion U ⋙ H = F ∧ inclusion V ⋙ H = G := by
  obtain ⟨B,L,h,k⟩ := compatible_data F G e o
  exact ⟨_,⟨h,k⟩,fun _ t => p147_l22 o (t.1.trans h.symm) (t.2.trans k.symm)⟩
abbrev VanKampenGroupoids := @theorem_7_2_4

theorem p146_l24 {X : Type u} [TopologicalSpace X] {U V : Set X} (o : TwoOpen U V) :
    IsPushout (C := Grpd.{u,u})
      (X := Grpd.of (PathGroupoid ↥U)) (Y := Grpd.of (PathGroupoid ↥V))
      (Z := Grpd.of (PathGroupoid ↥(U ∩ V))) (P := Grpd.of (PathGroupoid X))
      (restrictLeft U V) (restrictRight U V) (inclusion U) (inclusion V) :=
  IsPushout.mk' (p144_l15 U V) (fun _ _ _ => p147_l22 o)
    (fun _ F G e => (theorem_7_2_4 o F G e).exists)
abbrev GroupoidPushout := @p146_l24

end Laures.ABasicCourseInTopology.Chapter07
