import Laures.ABasicCourseInTopology.Chapter07.GraphPaths
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 CategoryTheory Set
open scoped unitInterval

universe u
namespace GraphPaths

section Labels

variable {V E : Type*} (Q : DirectedMultigraph V E) {X : Type*} [Group X] (g : E → X)

def label {C : Type*} [Category C] (F : C ⥤ SingleObj X) {x y : C} (p : x ⟶ y) : X := F.map p

lemma labelComp {C : Type*} [Category C] (F : C ⥤ SingleObj X) {x y z : C} (p : x ⟶ y) (q : y ⟶ z) :
    label F (p ≫ q) = label F q * label F p := F.map_comp p q

lemma labelId {C : Type*} [Category C] (F : C ⥤ SingleObj X) (x : C) : label F (𝟙 x) = 1 :=
  F.map_id x

lemma labelInv {C : Type*} [Groupoid C] (F : C ⥤ SingleObj X) {x y : C} (p : x ⟶ y) :
    label F (Groupoid.inv p) = (label F p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← labelComp, Groupoid.comp_inv, labelId]

-- The value assigned to a point past the middle of an edge is the label of that edge.
def potential : Graph Q → X := by
  classical
  exact descend (fun _ => 1) (fun e t => if 1 / 2 < t.val ∧ t.val < 1 then g e else 1)
    (fun _ => if_neg (by norm_num)) (fun _ => if_neg (by norm_num))

lemma potentialHigh {e : E} {t : I} (high : 1 / 2 < t.val ∧ t.val < 1) :
    potential Q g (edgeAt Q e t) = g e := by classical exact if_pos high
lemma potentialLow {e : E} {t : I} (low : ¬ (1 / 2 < t.val ∧ t.val < 1)) :
    potential Q g (edgeAt Q e t) = 1 := by classical exact if_neg low

def difference (f : Graph Q → X) (W : Set (Graph Q)) : PathGroupoid ↥W ⥤ SingleObj X where
  obj _ := SingleObj.star X
  map {a b} _ := f b.as.val * (f a.as.val)⁻¹
  map_id a := mul_inv_cancel (f a.as.val)
  map_comp {a b c} _ _ := by
    rw [SingleObj.comp_as_mul]
    group

def trivialLabel (W : Set (Graph Q)) : PathGroupoid ↥W ⥤ SingleObj X where
  obj _ := SingleObj.star X
  map _ := (1 : X)
  map_id _ := rfl
  map_comp _ _ := (mul_one (1 : X)).symm

lemma potentialSteady {x y : Graph Q} (path : Path x y) (small : ∀ t, path t ∈ near Q)
    (inside : ∀ t, path t ∈ inner Q) : potential Q g y = potential Q g x := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  have steady : ContinuousOn (potential Q g) (near Q ∩ inner Q) := by
    refine (continuousOn_open_iff ((twoOpen Q).left.inter (twoOpen Q).right)).mpr
      fun S _ => (graphOpen Q _).mpr fun e => ?_
    have high : IsOpen {t : I | 1 / 2 < t.val} := isOpen_lt continuous_const continuous_subtype_val
    have low : IsOpen {t : I | t.val < 1 / 2} := isOpen_lt continuous_subtype_val continuous_const
    have region : IsOpen (edgeAt Q e ⁻¹' (near Q ∩ inner Q)) :=
      ((twoOpen Q).left.inter (twoOpen Q).right).preimage (edgeAt Q e).continuous
    have first : IsOpen {t : I | 1 / 2 < t.val ∧ g e ∈ S} := high.and isOpen_const
    have second : IsOpen {t : I | t.val < 1 / 2 ∧ (1 : X) ∈ S} := low.and isOpen_const
    convert region.inter (first.union second) using 1
    ext t
    refine and_congr_right fun place => ?_
    have a : min t.val (1 - t.val) < 1 / 3 := place.1
    have b : 0 < min t.val (1 - t.val) := place.2
    have b' := lt_min_iff.mp b
    change potential Q g (edgeAt Q e t) ∈ S ↔ (1 / 2 < t.val ∧ g e ∈ S) ∨ (t.val < 1 / 2 ∧ (1 : X) ∈ S)
    rcases min_lt_iff.mp a with h | h
    · rw [potentialLow Q g (by rintro ⟨k,_⟩; linarith)]
      exact ⟨fun k => Or.inr ⟨by linarith,k⟩,fun k => k.elim (fun k => by linarith [k.1]) And.right⟩
    · rw [potentialHigh Q g ⟨by linarith,by linarith [b'.2]⟩]
      exact ⟨fun k => Or.inl ⟨by linarith,k⟩,fun k => k.elim And.right (fun k => by linarith [k.1])⟩
  have moving : Continuous fun t => potential Q g (path t) :=
    steady.comp_continuous path.continuous fun t => ⟨small t,inside t⟩
  have same := PreconnectedSpace.constant inferInstance moving (x := 1) (y := 0)
  rwa [path.source, path.target] at same

theorem labelsExtend : ∃ F : PathGroupoid (Graph Q) ⥤ SingleObj X,
    ∀ e, label F (edgeArrow Q e) = g e := by
  have agree : restrictLeft (near Q) (inner Q) ⋙ trivialLabel Q (near Q) =
      restrictRight (near Q) (inner Q) ⋙ difference Q (potential Q g) (inner Q) := by
    refine Functor.hext (fun _ => rfl) ?_
    rintro ⟨x⟩ ⟨y⟩ ⟨path⟩
    refine heq_of_eq (Eq.symm ?_)
    have same := potentialSteady Q g (path.map continuous_subtype_val)
      (fun t => (path t).property.1) (fun t => (path t).property.2)
    change potential Q g y.val * (potential Q g x.val)⁻¹ = 1
    rw [same, mul_inv_cancel]
  obtain ⟨F,⟨left,right⟩,_⟩ := theorem_7_2_4 (twoOpen Q) _ _ agree
  refine ⟨F,fun e => ?_⟩
  have transfer {C : Type _} [Category C] {A B : C ⥤ SingleObj X} (same : A = B) {x y : C}
      (p : x ⟶ y) : label A p = label B p := by rw [same]
  let whole : Path (0 : I) 1 := ⟨ContinuousMap.id I,rfl,rfl⟩
  have pass {s t : I} (le : s ≤ t) (W : Set (Graph Q))
      (within : ∀ r ∈ Icc s t, edgeAt Q e r ∈ W) :
      ∃ (hs : edgeAt Q e s ∈ W) (ht : edgeAt Q e t ∈ W)
        (p : (FundamentalGroupoid.mk (⟨_,hs⟩ : ↥W)) ⟶ .mk ⟨_,ht⟩),
        (FundamentalGroupoid.map (edgeAt Q e)).map (line s t) = (inclusion W).map p := by
    refine ⟨within s ⟨le_rfl,le⟩,within t ⟨le,le_rfl⟩,?_⟩
    have place (r : I) : edgeAt Q e (whole.subpath s t r) ∈ W := by
      refine within _ ?_
      have member : whole.subpath s t r ∈ range (whole.subpath s t) := mem_range_self r
      rw [Path.range_subpath_of_le _ _ _ le] at member
      obtain ⟨z,inside,same⟩ := member
      rw [← same]
      exact inside
    let lifted : Path (⟨_,within s ⟨le_rfl,le⟩⟩ : ↥W) ⟨_,within t ⟨le,le_rfl⟩⟩ :=
      { toFun := fun r => ⟨_,place r⟩
        continuous_toFun := ((edgeAt Q e).continuous.comp (whole.subpath s t).continuous).subtype_mk _
        source' := Subtype.ext (congrArg (edgeAt Q e) (whole.subpath s t).source)
        target' := Subtype.ext (congrArg (edgeAt Q e) (whole.subpath s t).target) }
    refine ⟨(⟦lifted⟧ : Path.Homotopic.Quotient _ _),?_⟩
    rw [lineUnique (line s t) (⟦whole.subpath s t⟧ : Path.Homotopic.Quotient (whole s) (whole t))]
    rfl
  let a : I := ⟨1 / 4,by norm_num,by norm_num⟩
  let b : I := ⟨3 / 4,by norm_num,by norm_num⟩
  have split : line 0 1 = line 0 a ≫ line a b ≫ line b 1 := lineUnique _ _
  obtain ⟨_,_,p,hp⟩ := pass (s := 0) (t := a) a.property.1 (near Q) (by
    intro r place
    have h : r.val ≤ 1 / 4 := place.2
    exact (show min r.val (1 - r.val) < 1 / 3 from min_lt_iff.mpr (Or.inl (by linarith))))
  obtain ⟨_,_,q,hq⟩ := pass (s := a) (t := b) (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) (inner Q) (by
    intro r place
    have h : 1 / 4 ≤ r.val := place.1
    have k : r.val ≤ 3 / 4 := place.2
    exact (show 0 < min r.val (1 - r.val) from lt_min_iff.mpr ⟨by linarith,by linarith⟩))
  obtain ⟨_,_,r,hr⟩ := pass (s := b) (t := 1) b.property.2 (near Q) (by
    intro r place
    have h : 3 / 4 ≤ r.val := place.1
    exact (show min r.val (1 - r.val) < 1 / 3 from min_lt_iff.mpr (Or.inr (by linarith))))
  have one : label F ((inclusion (near Q)).map p) = 1 := transfer left p
  have two : label F ((inclusion (inner Q)).map q) =
      potential Q g (edgeAt Q e b) * (potential Q g (edgeAt Q e a))⁻¹ := transfer right q
  have three : label F ((inclusion (near Q)).map r) = 1 := transfer left r
  let H := FundamentalGroupoid.map (edgeAt Q e) ⋙ F
  have total : label H (line 0 1) = label H (line b 1) * label H (line a b) * label H (line 0 a) := by
    rw [split, labelComp, labelComp]
  have first : label H (line 0 a) = 1 := (congrArg (label F) hp).trans one
  have middle : label H (line a b) = g e := by
    refine (congrArg (label F) hq).trans (two.trans ?_)
    rw [potentialHigh Q g (t := b) (by norm_num [b]), potentialLow Q g (t := a) (by norm_num [a])]
    simp
  have last : label H (line b 1) = 1 := (congrArg (label F) hr).trans three
  refine total.trans ?_
  rw [first, middle, last, one_mul, mul_one]

end Labels

section Freedom

variable {V E : Type u} (Q : DirectedMultigraph V E)

lemma generatedEnds {x y : PathGroupoid (Graph Q)} {p : x ⟶ y} (made : Generated p) :
    x.as ∈ range (vertexAt Q) ↔ y.as ∈ range (vertexAt Q) := by
  induction made with
  | refl => rfl
  | comp _ _ first second => exact first.trans second
  | inv _ same => exact same.symm
  | edge e => exact iff_of_true ⟨_,(edgeStart Q e).symm⟩ ⟨_,(edgeEnd Q e).symm⟩

-- The vertices in the path component of a chosen point.
structure Site (base : Graph Q) where
  val : Graph Q
  property : val ∈ range (vertexAt Q) ∧ Joined base val

variable {Q} {base : Graph Q}

abbrev Site.object (a : Site Q base) : PathGroupoid (Graph Q) := .mk a.val

instance : Groupoid (Site Q base) where
  Hom a b := a.object ⟶ b.object
  id a := 𝟙 a.object
  comp p q := CategoryStruct.comp (obj := PathGroupoid (Graph Q)) p q
  id_comp p := Category.id_comp (obj := PathGroupoid (Graph Q)) p
  comp_id p := Category.comp_id (obj := PathGroupoid (Graph Q)) p
  assoc p q r := Category.assoc (obj := PathGroupoid (Graph Q)) p q r
  inv p := Groupoid.inv (obj := PathGroupoid (Graph Q)) p
  inv_comp p := Groupoid.inv_comp (obj := PathGroupoid (Graph Q)) p
  comp_inv p := Groupoid.comp_inv (obj := PathGroupoid (Graph Q)) p

def includeSite : Site Q base ⥤ PathGroupoid (Graph Q) where
  obj a := a.object
  map p := p
  map_id _ := rfl
  map_comp _ _ := rfl

def edgeBetween {x y : Graph Q} (e : E) (first : edgeAt Q e 0 = x) (last : edgeAt Q e 1 = y) :
    (FundamentalGroupoid.mk x) ⟶ .mk y :=
  eqToHom (congrArg FundamentalGroupoid.mk first.symm) ≫ edgeArrow Q e ≫
    eqToHom (congrArg FundamentalGroupoid.mk last)

lemma labelEdgeBetween {X : Type*} [Group X] (F : PathGroupoid (Graph Q) ⥤ SingleObj X)
    {x y : Graph Q} (e : E) (first : edgeAt Q e 0 = x) (last : edgeAt Q e 1 = y) :
    label F (edgeBetween e first last) = label F (edgeArrow Q e) := by
  subst first last
  unfold edgeBetween
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma labelsDetermined {X : Type*} [Group X] (F G : Site Q base ⥤ SingleObj X)
    (agree : ∀ (a b : Site Q base) (e : E) (first : edgeAt Q e 0 = a.val)
      (last : edgeAt Q e 1 = b.val),
      label F (show a ⟶ b from edgeBetween e first last) =
      label G (show a ⟶ b from edgeBetween e first last)) : F = G := by
  have all {x y : PathGroupoid (Graph Q)} {p : x ⟶ y} (made : Generated p) :
      ∀ (hx : x.as ∈ range (vertexAt Q) ∧ Joined base x.as)
        (hy : y.as ∈ range (vertexAt Q) ∧ Joined base y.as),
        label F (show (⟨x.as,hx⟩ : Site Q base) ⟶ ⟨y.as,hy⟩ from p) =
        label G (show (⟨x.as,hx⟩ : Site Q base) ⟶ ⟨y.as,hy⟩ from p) := by
    induction made with
    | refl x => intro hx hy; exact (labelId F _).trans (labelId G _).symm
    | @comp x y z p q first second one two =>
      intro hx hz
      have joined : Joined x.as y.as := by
        induction p using Quotient.ind with
        | _ path => exact ⟨path⟩
      have hy : y.as ∈ range (vertexAt Q) ∧ Joined base y.as :=
        ⟨(generatedEnds Q first).mp hx.1,hx.2.trans joined⟩
      let p' : (⟨x.as,hx⟩ : Site Q base) ⟶ ⟨y.as,hy⟩ := p
      let q' : (⟨y.as,hy⟩ : Site Q base) ⟶ ⟨z.as,hz⟩ := q
      exact (labelComp F p' q').trans ((congrArg₂ (· * ·) (two hy hz) (one hx hy)).trans
        (labelComp G p' q').symm)
    | @inv x y p _ one =>
      intro hy hx
      let p' : (⟨x.as,hx⟩ : Site Q base) ⟶ ⟨y.as,hy⟩ := p
      exact (labelInv F p').trans ((congrArg (·⁻¹) (one hx hy)).trans (labelInv G p').symm)
    | edge e =>
      intro hx hy
      have same := agree ⟨_,hx⟩ ⟨_,hy⟩ e rfl rfl
      have shape : edgeBetween (Q := Q) e rfl rfl = edgeArrow Q e := by
        unfold edgeBetween
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rwa [shape] at same
  refine Functor.hext (fun _ => rfl) fun a b p => heq_of_eq ?_
  exact all (edgesGenerate p a.property.1 b.property.1) a.property b.property

instance siteFree : IsFreeGroupoid (Site Q base) where
  quiverGenerators := ⟨fun a b => {e : E // edgeAt Q e 0 = Site.val a ∧ edgeAt Q e 1 = Site.val b}⟩
  of {a b} e := edgeBetween (x := Site.val a) (y := Site.val b) e.val e.property.1 e.property.2
  unique_lift := by
    intro X _ f
    classical
    -- Edges away from the component receive the neutral label.
    let g : E → X := fun e =>
      if h : (edgeAt Q e 0 ∈ range (vertexAt Q) ∧ Joined base (edgeAt Q e 0)) ∧
        (edgeAt Q e 1 ∈ range (vertexAt Q) ∧ Joined base (edgeAt Q e 1)) then
        f (a := (⟨_,h.1⟩ : Site Q base)) (b := (⟨_,h.2⟩ : Site Q base)) ⟨e,rfl,rfl⟩ else 1
    obtain ⟨F,values⟩ := labelsExtend Q g
    have good (a b : Site Q base) (e : E) (first : edgeAt Q e 0 = a.val)
        (last : edgeAt Q e 1 = b.val) :
        label (includeSite ⋙ F) (show a ⟶ b from edgeBetween e first last) =
          f (a := a) (b := b) ⟨e,first,last⟩ := by
      refine (labelEdgeBetween F e first last).trans ((values e).trans ?_)
      obtain ⟨a,ha⟩ := a
      obtain ⟨b,hb⟩ := b
      change edgeAt Q e 0 = a at first
      change edgeAt Q e 1 = b at last
      subst first last
      exact dif_pos ⟨ha,hb⟩
    refine ⟨includeSite ⋙ F,fun a b e => good a b e.val e.property.1 e.property.2,?_⟩
    intro G values'
    refine labelsDetermined _ _ fun a b e first last => ?_
    exact (values' a b ⟨e,first,last⟩).trans (good a b e first last).symm

theorem vertexFree (base : Graph Q) (member : base ∈ range (vertexAt Q)) :
    IsFreeGroup (FundamentalGroup (Graph Q) base) := by
  let root : Site Q base := ⟨base,member,.refl _⟩
  letI : Nonempty (Site Q base) := ⟨root⟩
  have arrow (a : Site Q base) : Nonempty (root ⟶ a) :=
    a.property.2.elim fun path => ⟨(⟦path⟧ : Path.Homotopic.Quotient _ _)⟩
  letI : IsConnected (Site Q base) := zigzag_isConnected fun a b =>
    (arrow a).elim fun p => (arrow b).elim fun q => (Zigzag.of_inv p).trans (Zigzag.of_hom q)
  letI : IsFreeGroup (End root) := IsFreeGroupoid.endIsFreeOfConnectedFree root
  exact IsFreeGroup.ofMulEquiv (G := End root)
    { toFun := fun p => p, invFun := fun p => p, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }

end Freedom
end GraphPaths

open GraphPaths in
theorem p154_l34 {V E : Type u} (Q : DirectedMultigraph V E) (x : GraphRealization Q) :
    IsFreeGroup (FundamentalGroup (GraphRealization Q) x) := by
  rcases graphPoint Q x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · exact vertexFree _ ⟨a,rfl⟩
  · letI := vertexFree (Q := Q) (edgeAt Q e 0) ⟨_,(edgeStart Q e).symm⟩
    exact IsFreeGroup.ofMulEquiv (FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((PathConnectedSpace.somePath 0 t).map (edgeAt Q e).continuous))
abbrev GraphGroupsFree := @p154_l34

end Laures.ABasicCourseInTopology.Chapter07
