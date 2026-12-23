import Laures.ABasicCourseInTopology.Chapter07.Wedge
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Set ContinuousMap
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y)
namespace Bridge

def ends : Bool → X ⊕ Y
  | false => .inl x
  | true => .inr y
def tips : Bool → I
  | false => 0
  | true => 1
abbrev Link := Pushout (ends x y) tips

def left : C(X,Link x y) := (pushLeft (ends x y) tips).comp ⟨Sum.inl,continuous_inl⟩
def right : C(Y,Link x y) := (pushLeft (ends x y) tips).comp ⟨Sum.inr,continuous_inr⟩
def edge : C(I,Link x y) := pushRight (ends x y) tips
lemma start : left x y x = edge x y 0 := pushCommutes (ends x y) tips false
lemma finish : right x y y = edge x y 1 := pushCommutes (ends x y) tips true

lemma casesLink (p : Link x y → Prop) (l : ∀ a, p (left x y a))
    (r : ∀ b, p (right x y b)) (e : ∀ t, p (edge x y t)) (z : Link x y) : p z := by
  induction z using Quot.ind with
  | _ w =>
    rcases w with (a|b)|t
    · exact l a
    · exact r b
    exact e t

def desc {T : Type*} [TopologicalSpace T] (l : C(X,T)) (r : C(Y,T)) (e : C(I,T))
    (h : l x = e 0) (k : r y = e 1) : C(Link x y,T) :=
  pushDesc (ends x y) tips ⟨Sum.elim l r,l.continuous.sumElim r.continuous⟩ e
    (funext fun b => by cases b; exact h; exact k)

def position : C(Link x y,I) := desc x y (.const X 0) (.const Y 1) (.id I) rfl rfl
abbrev L : Set (Link x y) := {z | position x y z < 1}
abbrev R : Set (Link x y) := {z | 0 < position x y z}

private lemma left_mem (a : X) : left x y a ∈ L x y := by
  change (0 : I) < 1
  exact zero_lt_one

lemma cover : TwoOpen (L x y) (R x y) := by
  refine ⟨isOpen_lt (position x y).continuous continuous_const,
    isOpen_lt continuous_const (position x y).continuous,eq_univ_of_forall fun z => ?_⟩
  change position x y z < 1 ∨ 0 < position x y z
  exact or_iff_not_imp_left.mpr fun h => (zero_lt_one : (0 : I) < 1).trans_le (not_lt.mp h)

def overlap : ↥(L x y ∩ R x y) ≃ₜ ↥(Ioo (0:ℝ) 1) where
  toFun z := ⟨(position x y z.val).val,z.property.2,z.property.1⟩
  invFun t := ⟨edge x y ⟨t.val,t.property.1.le,t.property.2.le⟩,t.property.2,t.property.1⟩
  left_inv z := by
    apply Subtype.ext
    change edge x y (position x y z.val) = z.val
    exact casesLink x y (fun w => w ∈ L x y ∩ R x y → edge x y (position x y w) = w)
      (fun _ h => (lt_irrefl (0 : I) h.2).elim)
      (fun _ h => (lt_irrefl (1 : I) h.1).elim) (fun _ _ => rfl) z.val z.property
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def flipMap := desc x y (right y x) (left y x)
  ((edge y x).comp ⟨σ,unitInterval.continuous_symm⟩)
  (by simpa using finish y x) (by simpa using start y x)
lemma flip_twice (z : Link x y) : flipMap y x (flipMap x y z) = z :=
  casesLink x y (fun w => flipMap y x (flipMap x y w) = w) (fun _ => rfl) (fun _ => rfl)
    (fun t => congrArg (edge x y) (unitInterval.symm_symm t)) z

def swap : ↥(R x y) ≃ₜ ↥(L y x) :=
  let e : Link x y ≃ₜ Link y x :=
    ⟨⟨flipMap x y,flipMap y x,flip_twice x y,flip_twice y x⟩,
      (flipMap x y).continuous,(flipMap y x).continuous⟩
  e.subtype fun z => by
    have k : position y x (e z) = σ (position x y z) :=
      casesLink x y (fun w => position y x (e w) = σ (position x y w))
        (fun _ => unitInterval.symm_zero.symm)
        (fun _ => unitInterval.symm_one.symm) (fun _ => rfl) z
    change 0 < position x y z ↔ position y x (e z) < 1
    rw [k,unitInterval.lt_one_iff_ne_one,ne_eq,unitInterval.symm_eq_one,
      unitInterval.pos_iff_ne_zero]

def fold := desc x y (.id X) (.const Y x) (.const I x) rfl rfl
def paths : C(Link x y,C(I,Link x y)) :=
  desc x y ((p110_l09 (X := Link x y)).comp (left x y)) (.const _ (edge x y))
    (⟨fun z => edge x y (z.1 * z.2),by fun_prop⟩ : C(I × I,Link x y)).curry
    (ContinuousMap.ext fun t => by change left x y x = edge x y (0*t); rw [zero_mul,start])
    (ContinuousMap.ext fun t => by change edge x y t = edge x y (1*t); rw [one_mul])

lemma motion (z : Link x y) (h : z ∈ L x y) :
    (∀ t, paths x y z t ∈ L x y) ∧ paths x y z 0 = left x y (fold x y z) ∧
    paths x y z 1 = z := by
  revert h
  refine casesLink x y (fun w => w ∈ L x y →
      (∀ t, paths x y w t ∈ L x y) ∧ paths x y w 0 = left x y (fold x y w) ∧
      paths x y w 1 = w)
    (fun a _ => ⟨fun _ => left_mem x y a,rfl,rfl⟩)
    (fun b hb => (lt_irrefl (1 : I) hb).elim) ?_ z
  intro t ht
  change t < 1 at ht
  refine ⟨?_,?_,?_⟩
  · intro u
    change t * u < 1
    exact unitInterval.mul_le_left.trans_lt ht
  · change edge x y (t*0) = left x y x
    rw [mul_zero,start]
  change edge x y (t*1) = edge x y t
  rw [mul_one]

def retract : ↥(L x y) ≃ₕ X where
  toFun := ⟨fun z => fold x y z.val,by fun_prop⟩
  invFun := ⟨fun a => ⟨left x y a,left_mem x y a⟩,(left x y).continuous.subtype_mk _⟩
  right_inv := sameMap fun _ => rfl
  left_inv := ⟨{
    toFun := fun z => ⟨paths x y z.2.val z.1,(motion x y _ z.2.property).1 _⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (motion x y _ z.property).2.1
    map_one_left := fun z => Subtype.ext (motion x y _ z.property).2.2 }⟩

def other : ↥(R x y) ≃ₕ Y := (swap x y).toHomotopyEquiv.trans (retract y x)

def mid : ↥(L x y ∩ R x y) := (overlap x y).symm ⟨1/2,by norm_num⟩

lemma joinAux {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z] [PathConnectedSpace Z]
    (e : T ≃ₕ Z) (a b : T) : Joined a b := by
  obtain ⟨H⟩ := e.left_inv
  have endpoint (t : T) : Joined (e.invFun (e t)) t := ⟨H.evalAt t⟩
  have between : Joined (e.invFun (e a)) (e.invFun (e b)) :=
    ⟨(PathConnectedSpace.somePath (e a) (e b)).map e.invFun.continuous⟩
  exact (endpoint a).symm.trans (between.trans (endpoint b))

lemma joined [PathConnectedSpace X] [PathConnectedSpace Y] (z : Link x y) :
    Joined z (mid x y).val := by
  rcases (cover x y).mem z with h|h
  · exact ⟨(joinAux (retract x y) ⟨z,h⟩ (inc inter_subset_left (mid x y))).somePath.map
      (into (L x y)).continuous⟩
  exact ⟨(joinAux (other x y) ⟨z,h⟩ (inc inter_subset_right (mid x y))).somePath.map
    (into (R x y)).continuous⟩
end Bridge

open Bridge

theorem p154_l18 : TwoOpen (L x y) (R x y) ∧ Nonempty (↥(L x y) ≃ₕ X) ∧
    Nonempty (↥(R x y) ≃ₕ Y) ∧ Nonempty (↥(L x y ∩ R x y) ≃ₜ ↥(Ioo (0:ℝ) 1)) ∧
    ContractibleSpace ↥(L x y ∩ R x y) := by
  letI := (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  exact ⟨cover x y,⟨retract x y⟩,⟨other x y⟩,⟨overlap x y⟩,(overlap x y).contractibleSpace⟩
abbrev IntervalLinkCover := @p154_l18

def p154_l22 [PathConnectedSpace X] [PathConnectedSpace Y] (z : Link x y) :
    FundamentalGroup (Link x y) z ≃* Monoid.Coprod (FundamentalGroup X x) (FundamentalGroup Y y) := by
  letI := (p154_l18 x y).2.2.2.2
  let w := mid x y
  let P := corollary_7_2_7 (cover x y) w PathConnectedSpace.joined
  have leftBase : retract x y (inc inter_subset_left w) = x := rfl
  have rightBase : other x y (inc inter_subset_right w) = y := rfl
  have leftEquiv := corollary_7_1_17 (retract x y) (inc inter_subset_left w)
  have rightEquiv := corollary_7_1_17 (other x y) (inc inter_subset_right w)
  rw [leftBase] at leftEquiv
  rw [rightBase] at rightEquiv
  exact ((p138_l07 (joined x y z).somePath).trans (P.iso (example_7_2_3_trivial _ _))).trans
    (leftEquiv.coprodCongr rightEquiv)
abbrev LinkedFreeProduct := @p154_l22

def p154_l25 (u v : Circle) (z : Link u v) : FundamentalGroup (Link u v) z ≃* TwoLetters :=
  (p154_l22 u v z).trans ((exercise_7_1_111 u).symm.coprodCongr (exercise_7_1_111 v).symm)
abbrev LinkedCirclesGroup := p154_l25

private def nextRank (n : ℕ) :
    Monoid.Coprod (FreeGroup (Fin n)) (FreeGroup Unit) ≃* FreeGroup (Fin (n+1)) := by
  let f := Monoid.Coprod.lift
    (FreeGroup.lift (fun i : Fin n => FreeGroup.of i.succ))
    (FreeGroup.lift (fun _ : Unit => FreeGroup.of (0 : Fin (n+1))))
  let g : FreeGroup (Fin (n+1)) →* Monoid.Coprod (FreeGroup (Fin n)) (FreeGroup Unit) :=
    FreeGroup.lift (Fin.cases (Monoid.Coprod.inr (FreeGroup.of ()))
      (fun i => Monoid.Coprod.inl (FreeGroup.of i)))
  have l : g.comp f = MonoidHom.id _ := Monoid.Coprod.hom_ext
    (FreeGroup.ext_hom _ _ fun i => by simp [f,g])
    (FreeGroup.ext_hom _ _ fun i => by cases i; simp [f,g])
  have r : f.comp g = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    cases i using Fin.cases <;> simp [f,g]
  exact f.toMulEquiv g l r

inductive Chain : ℕ → TopCat.{0} → Prop
  | point : Chain 0 (TopCat.of Unit)
  | circle : Chain 1 (TopCat.of Circle)
  | add {n : ℕ} {T : TopCat.{0}} (c : Chain (n+1) T) (p : T) (q : Circle) :
      Chain (n+2) (TopCat.of (Link p q))

theorem p154_l32 (n : ℕ) : ∃ T : TopCat.{0}, Chain n T ∧ PathConnectedSpace T ∧
    ∀ z : T, Nonempty (FundamentalGroup T z ≃* FreeGroup (Fin n)) := by
  cases n with
  | zero =>
    refine ⟨TopCat.of Unit,.point,inferInstance,fun z => ⟨?_⟩⟩
    exact { toFun := fun _ => 1, invFun := fun _ => 1,
            left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _,
            map_mul' := fun _ _ => Subsingleton.elim _ _ }
  | succ n =>
    induction n with
    | zero =>
      exact ⟨TopCat.of Circle,.circle,inferInstance,fun z =>
        ⟨(exercise_7_1_111 z).symm.trans (FreeGroup.mulEquivIntOfUnique (α := Fin 1)).symm⟩⟩
    | succ n ih =>
      obtain ⟨T,c,h,e⟩ := ih
      letI := h
      let p := Classical.arbitrary T
      let q := (1 : Circle)
      have pc : PathConnectedSpace (Link p q) :=
        ⟨⟨(mid p q).val⟩,fun a b => (joined p q a).trans (joined p q b).symm⟩
      obtain ⟨a⟩ := e p
      let b := (exercise_7_1_111 q).symm.trans
        (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm
      exact ⟨TopCat.of (Link p q),.add c p q,pc,fun z =>
        ⟨((p154_l22 p q z).trans (a.coprodCongr b)).trans (nextRank (n+1))⟩⟩
abbrev RealizeFiniteFreeRank := p154_l32

end Laures.ABasicCourseInTopology.Chapter07
