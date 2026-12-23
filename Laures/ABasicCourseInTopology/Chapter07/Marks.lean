import Laures.ABasicCourseInTopology.Chapter07.VanKampen

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open CategoryTheory Chapter06 Set
universe u

section
variable {C E : Type*} [Groupoid C] [Groupoid E] {P : C → Prop} {Q : E → Prop}

structure p149_l11 (P : C → Prop) where
  pt : C
  mem : P pt
abbrev Marked (P : C → Prop) := p149_l11 P

instance (P : C → Prop) : Groupoid (Marked P) where
  Hom x y := x.pt ⟶ y.pt
  id x := 𝟙 x.pt
  comp f g := f ≫ g
  inv f := Groupoid.inv f
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  inv_comp := Groupoid.inv_comp
  comp_inv := Groupoid.comp_inv

def forget (P : C → Prop) : Marked P ⥤ C where
  obj a := a.pt
  map p := p
  map_id _ := rfl
  map_comp _ _ := rfl

def onMarks (F : C ⥤ E) (Q : E → Prop) : Marked (Q ∘ F.obj) ⥤ Marked Q where
  obj a := ⟨F.obj a.pt,a.mem⟩
  map p := F.map p
  map_id a := F.map_id a.pt
  map_comp p q := F.map_comp p q

structure Leg (P : C → Prop) (x : C) where
  start : Marked P
  arrow : start.pt ⟶ x

def stay (x : C) (h : P x) : Leg P x := ⟨⟨x,h⟩,𝟙 x⟩

def forward (F : C ⥤ E) (Q : E → Prop) {x : C} (l : Leg (Q ∘ F.obj) x) :
    Leg Q (F.obj x) := ⟨(onMarks F Q).obj l.start,F.map l.arrow⟩

lemma forward_stay (F : C ⥤ E) (Q : E → Prop) (x : C) (h : Q (F.obj x)) :
    forward F Q (stay x h) = stay _ h := by simp [forward,stay,onMarks]

def retractTo (L : ∀ x, Leg P x) : C ⥤ Marked P where
  obj x := (L x).start
  map {x y} f := show (L x).start.pt ⟶ (L y).start.pt from
    (L x).arrow ≫ f ≫ inv (L y).arrow
  map_id x := by
    change (L x).arrow ≫ 𝟙 x ≫ inv (L x).arrow = 𝟙 (L x).start.pt
    simp
  map_comp {x y z} f g := by
    change (L x).arrow ≫ (f ≫ g) ≫ inv (L z).arrow =
      ((L x).arrow ≫ f ≫ inv (L y).arrow) ≫ (L y).arrow ≫ g ≫ inv (L z).arrow
    simp

theorem figure_7_8 (L : ∀ x, Leg P x) (n : ∀ x h, L x = stay x h) :
    forget P ⋙ retractTo L = 𝟭 _ := by
  refine Functor.hext ?_ ?_
  · exact fun x => congrArg Leg.start (n x.pt x.mem)
  intro x y f
  let arrow : x.pt ⟶ y.pt := f
  change HEq ((L x.pt).arrow ≫ arrow ≫ inv (L y.pt).arrow) arrow
  rw [n x.pt x.mem,n y.pt y.mem]
  simp [stay]
abbrev RetractionByWhiskering := @figure_7_8

lemma retract_square (F : C ⥤ E) (L : ∀ x, Leg (Q ∘ F.obj) x) (K : ∀ y, Leg Q y)
    (h : ∀ x, K (F.obj x) = forward F Q (L x)) :
    F ⋙ retractTo K = retractTo L ⋙ onMarks F Q := by
  refine Functor.hext ?_ ?_
  · exact fun x => congrArg Leg.start (h x)
  intro x y f
  change HEq ((K (F.obj x)).arrow ≫ F.map f ≫ inv (K (F.obj y)).arrow)
    (F.map ((L x).arrow ≫ f ≫ inv (L y).arrow))
  rw [h x,h y]
  simp [forward]
  rfl
end

variable {X : Type u} [TopologicalSpace X] (A : Set X) {U V : Set X}
def mark (A : Set X) (x : PathGroupoid X) := x.as ∈ A
def over (A U : Set X) (x : PathGroupoid ↥U) := x.as.val ∈ A
def Hits (A U : Set X) := ∀ x : U, ∃ y : U, y.val ∈ A ∧ Joined y x

def connectors (h : Hits A U) (x : PathGroupoid ↥U) : Leg (over A U) x := by
  classical
  exact if a : x.as.val ∈ A then stay x a else
    ⟨⟨⟨(h x.as).choose⟩,(h x.as).choose_spec.1⟩,⟦(h x.as).choose_spec.2.somePath⟧⟩

lemma connectors_fixed (h : Hits A U) (x : PathGroupoid ↥U) (a : x.as.val ∈ A) :
    connectors A h x = stay x a := by simp [connectors,a]

abbrev mLeft (A U V : Set X) := onMarks (restrictLeft U V) (over A U)
abbrev mRight (A U V : Set X) := onMarks (restrictRight U V) (over A V)
abbrev mInc (A U : Set X) := onMarks (inclusion U) (mark A)

lemma marks_commute : mLeft A U V ⋙ mInc A U = mRight A U V ⋙ mInc A V := by
  refine Functor.hext ?_ ?_
  · exact fun _ => rfl
  rintro _ _ ⟨p⟩
  rfl

theorem corollary_7_2_5 (o : TwoOpen U V) (hu : Hits A U) (hv : Hits A V)
    (hw : Hits A (U ∩ V)) :
    IsPushout (C := Grpd.{u,u})
      (Z := Grpd.of (Marked (over A (U ∩ V)))) (X := Grpd.of (Marked (over A U)))
      (Y := Grpd.of (Marked (over A V))) (P := Grpd.of (Marked (mark A)))
      (mLeft A U V) (mRight A U V) (mInc A U) (mInc A V) := by
  classical
  let W := connectors A hw
  let L (x : PathGroupoid ↥U) : Leg (over A U) x :=
    if h : x.as.val ∈ V then forward (restrictLeft U V) (over A U)
      (W ⟨⟨_,x.as.property,h⟩⟩) else connectors A hu x
  let R (x : PathGroupoid ↥V) : Leg (over A V) x :=
    if h : x.as.val ∈ U then forward (restrictRight U V) (over A V)
      (W ⟨⟨_,h,x.as.property⟩⟩) else connectors A hv x
  let B (x : PathGroupoid X) : Leg (mark A) x :=
    if h : x.as ∈ U then forward (inclusion U) (mark A) (L ⟨⟨_,h⟩⟩)
    else forward (inclusion V) (mark A) (R ⟨⟨_,(o.mem x.as).resolve_left h⟩⟩)
  have l (x : PathGroupoid ↥(U ∩ V)) :
      L ((restrictLeft U V).obj x) = forward (restrictLeft U V) (over A U) (W x) :=
    dif_pos x.as.property.2
  have r (x : PathGroupoid ↥(U ∩ V)) :
      R ((restrictRight U V).obj x) = forward (restrictRight U V) (over A V) (W x) :=
    dif_pos x.as.property.1
  have u (x : PathGroupoid ↥U) :
      B ((inclusion U).obj x) = forward (inclusion U) (mark A) (L x) := dif_pos x.as.property
  have v (x : PathGroupoid ↥V) :
      B ((inclusion V).obj x) = forward (inclusion V) (mark A) (R x) := by
    by_cases h : x.as.val ∈ U
    · let z : PathGroupoid ↥(U ∩ V) := ⟨⟨_,h,x.as.property⟩⟩
      change B ((inclusion U).obj ((restrictLeft U V).obj z)) =
        forward (inclusion V) (mark A) (R ((restrictRight U V).obj z))
      rw [u,l,r]
      generalize W z = w
      rcases w with ⟨a,⟨p⟩⟩
      rfl
    exact dif_neg h
  have fl (x : PathGroupoid ↥U) (a : over A U x) : L x = stay x a := by
    unfold L
    split
    · rename_i h
      unfold W
      erw [connectors_fixed A hw ⟨⟨x.as.val,x.as.property,h⟩⟩ a,forward_stay]
      rfl
    exact connectors_fixed A hu x a
  have fr (x : PathGroupoid ↥V) (a : over A V x) : R x = stay x a := by
    unfold R
    split
    · rename_i h
      unfold W
      erw [connectors_fixed A hw ⟨⟨x.as.val,h,x.as.property⟩⟩ a,forward_stay]
      rfl
    exact connectors_fixed A hv x a
  have fb (x : PathGroupoid X) (a : mark A x) : B x = stay x a := by
    unfold B
    split
    · rename_i inside
      erw [fl ⟨⟨x.as,inside⟩⟩ a,forward_stay]
      rfl
    · rename_i outside
      erw [fr ⟨⟨x.as,(o.mem x.as).resolve_left outside⟩⟩ a,forward_stay]
      rfl
  exact p150_l06 (p146_l24 o) (marks_commute A (U := U) (V := V))
    (retractTo W) (retractTo L) (retractTo R) (retractTo B)
    (forget _) (forget _) (forget _)
    (retract_square (Q := over A U) (restrictLeft U V) W L l)
    (retract_square (Q := over A V) (restrictRight U V) W R r)
    (retract_square (Q := mark A) (inclusion U) L B u)
    (retract_square (Q := mark A) (inclusion V) R B v)
    rfl rfl (figure_7_8 L fl) (figure_7_8 R fr) (figure_7_8 B fb)
abbrev VanKampenOnRepresentatives := @corollary_7_2_5

end Laures.ABasicCourseInTopology.Chapter07
