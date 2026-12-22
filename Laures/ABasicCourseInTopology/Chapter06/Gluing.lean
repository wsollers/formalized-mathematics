import Laures.ABasicCourseInTopology.Chapter06.Components
import Laures.ABasicCourseInTopology.Chapter02.Pushout
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter02 ZerothHomotopy Set Function Topology
open scoped unitInterval

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]

local instance intervalLocal : LocallyPathConnectedSpace I :=
  (isQuotientMap_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).locallyPathConnectedSpace

def comparePush (f : C(A,X)) (g : C(A,Y)) :
    Pushout (p114_l21 f) (p114_l21 g) → Components (Pushout f g) :=
  Quot.lift (Sum.elim (p114_l21 (pushLeft f g)) (p114_l21 (pushRight f g))) (by
    intro _ _ h
    cases h with
    | glue c =>
      obtain ⟨a,rfl⟩ := mk_surjective c
      exact congrArg mk (pushCommutes f g a))

theorem p117_l16 (f : C(A,X)) (g : C(A,Y)) : Surjective (comparePush f g) := by
  intro z
  obtain ⟨q,rfl⟩ := mk_surjective z
  induction q using Quot.ind with
  | _ v =>
    cases v with
    | inl x => exact ⟨Quot.mk _ (.inl (mk x)),rfl⟩
    | inr y => exact ⟨Quot.mk _ (.inr (mk y)),rfl⟩
abbrev PushoutComparisonSurjective := @p117_l16

def into (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
def inc {U V : Set X} (h : U ⊆ V) : C(U,V) := ⟨inclusion h,continuous_subtype_val.subtype_mk _⟩

private theorem localLabel {D : Type*} (l : X → D) (p : C(I,X)) {U : Set X}
    (ho : IsOpen U) (a : Components U → D) (e : ∀ x : U, l x.val = a (mk x))
    (t : I) (ht : p t ∈ U) : ∀ᶠ s in 𝓝 t, l (p s) = l (p t) := by
  obtain ⟨W,⟨hw,hc⟩,hs⟩ := (path_connected_basis t).mem_iff.mp ((ho.preimage p.continuous).mem_nhds ht)
  filter_upwards [hw] with s h
  have j : JoinedIn U (p s) (p t) :=
    ((hc.joinedIn _ h _ (mem_of_mem_nhds hw)).map p.continuous).mono (image_subset_iff.mpr hs)
  rw [e ⟨_,j.source_mem⟩,e ⟨_,j.target_mem⟩]
  exact congrArg a (sound j.joined_subtype.somePath)

theorem theorem_6_2_12 {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    {D : Type*} (a : Components U → D) (b : Components V → D)
    (h : ∀ z : Components ↥(U ∩ V), a (p114_l21 (inc inter_subset_left) z) =
      b (p114_l21 (inc inter_subset_right) z)) :
    ∃! d : Components X → D, d ∘ p114_l21 (into U) = a ∧ d ∘ p114_l21 (into V) = b := by
  classical
  have cover (x : X) : x ∈ U ∨ x ∈ V := show x ∈ U ∪ V by rw [hc]; trivial
  let l := fun x : X => if hx : x ∈ U then a (mk ⟨x,hx⟩)
    else b (mk ⟨x,(cover x).resolve_left hx⟩)
  have left (x : U) : l x.val = a (mk x) := dif_pos x.property
  have right (x : V) : l x.val = b (mk x) := by
    dsimp [l]
    split
    · exact h (mk (⟨x.val,‹_›,x.property⟩ : ↥(U ∩ V)))
    · rfl
  have respects {x y : X} (p : Path x y) : l x = l y := by
    have hl : IsLocallyConstant (fun t => l (p t)) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro t
      exact (cover (p t)).elim (localLabel l p.toContinuousMap hu a left t)
        (localLabel l p.toContinuousMap hv b right t)
    simpa using hl.apply_eq_of_preconnectedSpace 0 1
  refine ⟨ZerothHomotopy.lift l (fun _ _ p => respects p),⟨?_,?_⟩,?_⟩
  · funext z; obtain ⟨x,rfl⟩ := mk_surjective z; exact left x
  · funext z; obtain ⟨x,rfl⟩ := mk_surjective z; exact right x
  · rintro d ⟨ha,hb⟩
    funext z
    obtain ⟨x,rfl⟩ := mk_surjective z
    rcases cover x with hx|hx
    · exact (congrFun ha (mk ⟨x,hx⟩)).trans (left ⟨x,hx⟩).symm
    · exact (congrFun hb (mk ⟨x,hx⟩)).trans (right ⟨x,hx⟩).symm
abbrev ComponentPushoutForOpenCover := @theorem_6_2_12

theorem p118_l10 {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    (hd : Disjoint U V) {D : Type*} (a : Components U → D) (b : Components V → D) :
    ∃! d : Components X → D, d ∘ p114_l21 (into U) = a ∧ d ∘ p114_l21 (into V) = b := by
  apply theorem_6_2_12 hu hv hc
  intro z
  obtain ⟨x,_⟩ := mk_surjective z
  exact (disjoint_left.mp hd x.property.1 x.property.2).elim
abbrev DisjointOpenCoverSum := @p118_l10

theorem exercise_6_2_100_1 (f : C(X,Y)) (h : PairwiseJoined X) :
    PairwiseJoined (range f) := by
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  exact ⟨(h x y).somePath.map (f.continuous.subtype_mk (mem_range_self (f := f)))⟩
abbrev ImagesPreserveJoining := @exercise_6_2_100_1

theorem exercise_6_2_100_2_product {ι : Type*} {B : ι → Type*} [∀ i, TopologicalSpace (B i)]
    (h : ∀ i, PairwiseJoined (B i)) : PairwiseJoined (∀ i, B i) :=
  fun x y => ⟨Path.pi fun i => (h i (x i) (y i)).somePath⟩
abbrev ArbitraryProductsPreserveJoining := @exercise_6_2_100_2_product

theorem exercise_6_2_100_3_sum [Nonempty X] [Nonempty Y] (hx : PairwiseJoined X)
    (hy : PairwiseJoined Y) : ¬ PairwiseJoined (X ⊕ Y) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  intro h
  exact Bool.false_ne_true.symm (p113_l26
    (⟨Sum.elim (fun _ => true) (fun _ => false),continuous_const.sumElim continuous_const⟩ :
      C(X ⊕ Y,Bool)) (h (.inl x) (.inr y)))
abbrev NonemptySumDisconnected := @exercise_6_2_100_3_sum

theorem exercise_6_2_100_3_pushout (f : C(A,X)) (g : C(A,Y)) (hx : PairwiseJoined X)
    (hy : PairwiseJoined Y) :
    PairwiseJoined (Pushout f g) ↔ Nonempty A ∨ IsEmpty X ∨ IsEmpty Y := by
  have cross (a : A) (x : X) (y : Y) : Joined (pushLeft f g x) (pushRight f g y) := by
    have j : Joined (pushLeft f g x) (pushLeft f g (f a)) :=
      ⟨(hx _ _).somePath.map (pushLeft f g).continuous⟩
    rw [pushCommutes] at j
    exact j.trans ⟨(hy _ _).somePath.map (pushRight f g).continuous⟩
  constructor
  · intro h
    by_cases ha : Nonempty A
    · exact .inl ha
    letI : IsEmpty A := not_nonempty_iff.mp ha
    right
    by_cases xe : IsEmpty X
    · exact .inl xe
    right
    by_contra ye
    letI : Nonempty X := not_isEmpty_iff.mp xe
    letI : Nonempty Y := not_isEmpty_iff.mp ye
    let e := example_2_4_16_empty f g
    apply exercise_6_2_100_3_sum hx hy
    intro x y
    exact ⟨((h (e.symm x) (e.symm y)).somePath.map e.continuous).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm⟩
  · intro h
    have c (x : X) (y : Y) : Joined (pushLeft f g x) (pushRight f g y) := by
      rcases h with ha|h|h
      · exact cross (Classical.choice ha) x y
      · exact isEmptyElim x
      · exact isEmptyElim y
    intro p q
    refine Quot.inductionOn p fun v => Quot.inductionOn q fun w => ?_
    rcases v with x|x <;> rcases w with y|y
    · exact ⟨(hx x y).somePath.map (pushLeft f g).continuous⟩
    · exact c x y
    · exact (c y x).symm
    · exact ⟨(hy x y).somePath.map (pushRight f g).continuous⟩
abbrev JoiningInPushoutCriterion := @exercise_6_2_100_3_pushout

theorem exercise_6_2_100_5 {ι : Type*} (U : ι → Set X) (h : ∀ i, PairwiseJoined (U i))
    (hi : Pairwise fun i j => (U i ∩ U j).Nonempty) : PairwiseJoined ↥(⋃ i, U i) := by
  intro x y
  obtain ⟨i,xi⟩ := mem_iUnion.mp x.property
  obtain ⟨j,yj⟩ := mem_iUnion.mp y.property
  have leg (k : ι) (u v : ↥(⋃ i, U i)) (hu : u.val ∈ U k) (hv : v.val ∈ U k) : Joined u v :=
    ⟨(h k ⟨_,hu⟩ ⟨_,hv⟩).somePath.map (inc (subset_iUnion U k)).continuous⟩
  by_cases he : i = j
  · subst j; exact leg i x y xi yj
  obtain ⟨z,hz,hz'⟩ := hi he
  let w : ↥(⋃ i, U i) := ⟨z,mem_iUnion.mpr ⟨i,hz⟩⟩
  exact (leg i x w xi hz).trans (leg j w y hz' yj)
abbrev PairwiseIntersectingUnion := @exercise_6_2_100_5

end Laures.ABasicCourseInTopology.Chapter06
