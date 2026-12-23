import Laures.ABasicCourseInTopology.Chapter07.Amalgamation
import Laures.ABasicCourseInTopology.Chapter07.Circle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Set
open scoped unitInterval

abbrev exercise_7_2_119_space (x y : Circle) :=
  Chapter02.definition_2_4_14 (fun _ : Unit => x) (fun _ => y)
abbrev CircleWedge := exercise_7_2_119_space
abbrev Axes (x y : Circle) := {z : Circle × Circle // z.1 = x ∨ z.2 = y}

def axesHomeo (x y : Circle) : CircleWedge x y ≃ₜ Axes x y := by
  let f := fun _ : Unit => x
  let g := fun _ : Unit => y
  let l : C(Circle,Axes x y) := ⟨fun z => ⟨(z,y),Or.inr rfl⟩,by fun_prop⟩
  let r : C(Circle,Axes x y) := ⟨fun z => ⟨(x,z),Or.inl rfl⟩,by fun_prop⟩
  let k := pushDesc f g l r rfl
  have bij : Function.Bijective k := by
    constructor
    · intro a b
      induction a using Quot.ind with
      | _ a =>
        induction b using Quot.ind with
        | _ b =>
          cases a with
          | inl u =>
            cases b with
            | inl v =>
              intro h
              exact congrArg (pushLeft f g) (congrArg (fun z => z.val.1) h)
            | inr v =>
              intro h
              have e : (u,y) = (x,v) := congrArg Subtype.val h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
              exact pushCommutes _ _ ()
          | inr u =>
            cases b with
            | inl v =>
              intro h
              have e : (x,u) = (v,y) := congrArg Subtype.val h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
              exact (pushCommutes _ _ ()).symm
            | inr v =>
              intro h
              exact congrArg (pushRight f g) (congrArg (fun z => z.val.2) h)
    · rintro ⟨⟨u,v⟩,h⟩
      rcases (show u = x ∨ v = y from h) with rfl|rfl
      · exact ⟨pushRight f g v,rfl⟩
      exact ⟨pushLeft f g u,rfl⟩
  exact (Equiv.ofBijective k bij).toHomeomorphOfContinuousClosed k.continuous k.continuous.isClosedMap

abbrev arc (x : Circle) := {z : Circle // z ≠ -x}
def baseArc (x : Circle) : arc x := ⟨x,(Circle.neg_ne_self _).symm⟩

lemma arcContract (x : Circle) :
    ∃ H : (ContinuousMap.const (arc x) (baseArc x)).Homotopy (.id _),
      ∀ t, H (t,baseArc x) = baseArc x := by
  obtain ⟨a,ha⟩ := wrap_surj (-x)
  let e : ↥(Ioo a (a+1)) ≃ₜ arc x :=
    (p125_l38 a).trans (Homeomorph.setCongr (show {z | z ≠ Wrap a} = {z | z ≠ -x} by rw [ha]))
  let b := e.symm (baseArc x)
  let K := figure_6_5 b.property ((convex_Ioo a (a+1)).starConvex b.property)
  refine ⟨{ toFun := fun z => e (K (z.1,e.symm z.2))
            continuous_toFun := by fun_prop
            map_zero_left := fun z => by rw [K.apply_zero]; exact e.apply_symm_apply _
            map_one_left := fun z => by rw [K.apply_one]; exact e.apply_symm_apply _ },?_⟩
  intro t
  have k : K (t,b) = b := Subtype.ext (by
    change (1-t.val) • b.val + t.val • b.val = b.val
    rw [← add_smul,sub_add_cancel,one_smul])
  exact (congrArg e k).trans (e.apply_symm_apply _)

def Uaxis (x y : Circle) : Set (Axes x y) := {z | z.val.2 ≠ -y}
def Vaxis (x y : Circle) : Set (Axes x y) := {z | z.val.1 ≠ -x}

def axisChart (x y : Circle) : ↥(Uaxis x y) ≃ₕ Circle := by
  let H := (arcContract y).choose
  have fixesBase : ∀ t, H (t,baseArc y) = baseArc y := (arcContract y).choose_spec
  let s : C(Circle,↥(Uaxis x y)) :=
    ⟨fun z => ⟨⟨(z,y),Or.inr rfl⟩,(baseArc y).property⟩,by fun_prop⟩
  let p : C(↥(Uaxis x y),Circle) := ⟨fun z => z.val.val.1,by fun_prop⟩
  let q : C(↥(Uaxis x y),arc y) := ⟨fun z => ⟨z.val.val.2,z.property⟩,by fun_prop⟩
  have mem (t : I) (z : Uaxis x y) : p z = x ∨ (H (t,q z)).val = y := by
    rcases z.val.property with k|k
    · exact Or.inl k
    exact Or.inr (congrArg Subtype.val ((congrArg (fun b => H (t,b))
      (show q z = baseArc y from Subtype.ext k)).trans (fixesBase t)))
  exact { toFun := p, invFun := s, right_inv := sameMap fun _ => rfl
          left_inv := ⟨{
            toFun := fun z => ⟨⟨(p z.2,(H (z.1,q z.2)).val),mem _ _⟩,(H (z.1,q z.2)).property⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
              (congrArg (fun point : arc y => point.val) (H.apply_zero (q z)))))
            map_one_left := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
              (congrArg (fun point : arc y => point.val) (H.apply_one (q z))))) }⟩ }

def swapAxis (x y : Circle) : ↥(Vaxis x y) ≃ₜ ↥(Uaxis y x) where
  toFun z := ⟨⟨z.val.val.swap,z.val.property.symm⟩,z.property⟩
  invFun z := ⟨⟨z.val.val.swap,z.val.property.symm⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma axesOverlap (x y : Circle) : ContractibleSpace ↥(Uaxis x y ∩ Vaxis x y) := by
  obtain ⟨H,h⟩ := arcContract x
  obtain ⟨K,k⟩ := arcContract y
  let W := Uaxis x y ∩ Vaxis x y
  let p : C(↥W,arc x) := ⟨fun z => ⟨z.val.val.1,z.property.2⟩,by fun_prop⟩
  let q : C(↥W,arc y) := ⟨fun z => ⟨z.val.val.2,z.property.1⟩,by fun_prop⟩
  have mem (t : I) (z : W) : (H (t,p z)).val = x ∨ (K (t,q z)).val = y := by
    rcases z.val.property with e|e
    · rw [show p z = baseArc x from Subtype.ext e,h]; exact Or.inl rfl
    rw [show q z = baseArc y from Subtype.ext e,k]; exact Or.inr rfl
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨⟨⟨(x,y),Or.inl rfl⟩,
    (baseArc y).property,(baseArc x).property⟩,Homotopic.symm ⟨?_⟩⟩
  exact {
    toFun := fun z => ⟨⟨((H (z.1,p z.2)).val,(K (z.1,q z.2)).val),mem _ _⟩,
      (K (z.1,q z.2)).property,(H (z.1,p z.2)).property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (Subtype.ext (Prod.ext
      (congrArg Subtype.val (H.apply_zero _)) (congrArg Subtype.val (K.apply_zero _))))
    map_one_left := fun z => Subtype.ext (Subtype.ext (Prod.ext
      (congrArg Subtype.val (H.apply_one _)) (congrArg Subtype.val (K.apply_one _)))) }

abbrev TwoLetters := Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ)

lemma joinsCircle {X : Type*} [TopologicalSpace X] (e : X ≃ₕ Circle) (x y : X) : Joined x y := by
  obtain ⟨H⟩ := e.left_inv
  have j (x : X) : Joined (e.invFun (e x)) x := ⟨H.evalAt x⟩
  have between : Joined (e.invFun (e x)) (e.invFun (e y)) :=
    ⟨(PathConnectedSpace.somePath (e x) (e y)).map e.invFun.continuous⟩
  exact (j x).symm.trans (between.trans (j y))

def p155_l15 (x y : Circle) (z : Axes x y) : FundamentalGroup (Axes x y) z ≃* TwoLetters := by
  let u := Uaxis x y
  let v := Vaxis x y
  have o : TwoOpen u v := by
    refine ⟨isClosed_singleton.isOpen_compl.preimage continuous_subtype_val.snd,
      isClosed_singleton.isOpen_compl.preimage continuous_subtype_val.fst,eq_univ_of_forall ?_⟩
    intro a
    rcases a.property with e|e
    · exact Or.inr (e.trans_ne (baseArc x).property)
    exact Or.inl (e.trans_ne (baseArc y).property)
  let w : ↥(u ∩ v) := ⟨⟨(x,y),Or.inl rfl⟩,(baseArc y).property,(baseArc x).property⟩
  letI := axesOverlap x y
  let l := axisChart x y
  let r := (swapAxis x y).toHomotopyEquiv.trans (axisChart y x)
  let L := (corollary_7_1_17 l (inc inter_subset_left w)).trans (exercise_7_1_111 _).symm
  let R := (corollary_7_1_17 r (inc inter_subset_right w)).trans (exercise_7_1_111 _).symm
  have j : Joined z w.val := by
    rcases o.mem z with h|h
    · exact ⟨(joinsCircle l (⟨z,h⟩ : u) (inc inter_subset_left w)).somePath.map (into u).continuous⟩
    exact ⟨(joinsCircle r (⟨z,h⟩ : v) (inc inter_subset_right w)).somePath.map (into v).continuous⟩
  let P := corollary_7_2_7 o w PathConnectedSpace.joined
  let e := P.iso (example_7_2_3_trivial _ _)
  exact ((p138_l07 j.somePath).trans e).trans (L.coprodCongr R)
abbrev TorusAxesFree := p155_l15

def exercise_7_2_119 (x y : Circle) (z : CircleWedge x y) :
    FundamentalGroup (CircleWedge x y) z ≃* TwoLetters :=
  (corollary_7_1_17 (axesHomeo x y).toHomotopyEquiv z).trans (p155_l15 x y _)
abbrev BasedFigureEight := exercise_7_2_119

end Laures.ABasicCourseInTopology.Chapter07
