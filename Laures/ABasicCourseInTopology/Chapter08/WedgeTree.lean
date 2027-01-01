import Laures.ABasicCourseInTopology.Chapter07.GraphPaths
import Laures.ABasicCourseInTopology.Chapter07.Wedge
import Laures.ABasicCourseInTopology.Chapter08.Universal
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02 Chapter06 Chapter07 Chapter07.GraphPaths CategoryTheory Set Topology
open scoped unitInterval

namespace WedgeTree

section General
variable {V E : Type*} (Q : DirectedMultigraph V E)

lemma vertexInjective : Function.Injective (vertexAt Q) := by
  classical
  intro a b same
  let mark : Graph Q → Prop := descend (fun v => v = a)
    (fun e t => if t = 0 then Q.source e = a else if t = 1 then Q.target e = a else False)
    (fun _ => if_pos rfl) (fun _ => (if_neg one_ne_zero).trans (if_pos rfl))
  exact ((congrArg mark same).mp rfl).symm

lemma outerPoint {x : Graph Q} (outer : x ∉ inner Q) : x ∈ range (vertexAt Q) := by
  rcases graphPoint Q x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · exact ⟨a,rfl⟩
  · have low : ¬ 0 < min t.val (1 - t.val) := outer
    rw [lt_min_iff, not_and_or, not_lt, not_lt] at low
    rcases low with h | h
    · rw [show t = 0 from le_antisymm h t.property.1]
      exact ⟨_,(edgeStart Q e).symm⟩
    · rw [show t = 1 from le_antisymm t.property.2 (by change 1 ≤ t.val; linarith)]
      exact ⟨_,(edgeEnd Q e).symm⟩

lemma pointKinds (x : Graph Q) : (∃ a, x = vertexAt Q a) ∨
    ∃ e t, x = edgeAt Q e t ∧ 0 < t.val ∧ t.val < 1 := by
  by_cases inside : x ∈ inner Q
  · obtain ⟨e,_,same⟩ := innerPoint Q inside
    have place : 0 < min (coordinate Q x).val (1 - (coordinate Q x).val) := by
      have h := inside
      rw [same] at h
      exact h
    exact Or.inr ⟨e,_,same,(lt_min_iff.mp place).1,by linarith [(lt_min_iff.mp place).2]⟩
  · obtain ⟨a,same⟩ := outerPoint Q inside
    exact Or.inl ⟨a,same.symm⟩

-- The third of each incident edge next to a vertex.
def star (a : V) : Set (Graph Q) := {x | x ∈ near Q ∧ settled Q x = vertexAt Q a}

lemma starOpen (a : V) : IsOpen (star Q a) := by
  classical
  refine (graphOpen Q _).mpr fun e => ?_
  have first : IsOpen {t : I | t.val < 1 / 3 ∧ Q.source e = a} :=
    (isOpen_lt continuous_subtype_val continuous_const).and isOpen_const
  have last : IsOpen {t : I | 2 / 3 < t.val ∧ Q.target e = a} :=
    (isOpen_lt continuous_const continuous_subtype_val).and isOpen_const
  convert first.union last using 1
  ext t
  change (min t.val (1 - t.val) < 1 / 3 ∧ edgeAt Q e (mix t 1) = vertexAt Q a) ↔
    (t.val < 1 / 3 ∧ Q.source e = a) ∨ (2 / 3 < t.val ∧ Q.target e = a)
  rw [mixEnd]
  have low (h : t.val < 1 / 3) : edgeAt Q e (squeeze t) = vertexAt Q (Q.source e) := by
    rw [show squeeze t = 0 from projIcc_of_le_left _ (by linarith), edgeStart]
  have high (h : 2 / 3 < t.val) : edgeAt Q e (squeeze t) = vertexAt Q (Q.target e) := by
    rw [show squeeze t = 1 from projIcc_of_right_le _ (by linarith), edgeEnd]
  constructor
  · rintro ⟨small,same⟩
    rcases min_lt_iff.mp small with h | h
    · exact Or.inl ⟨h,vertexInjective Q ((low h).symm.trans same)⟩
    · have h' : 2 / 3 < t.val := by linarith
      exact Or.inr ⟨h',vertexInjective Q ((high h').symm.trans same)⟩
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact ⟨min_lt_iff.mpr (Or.inl h),low h⟩
    · exact ⟨min_lt_iff.mpr (Or.inr (by linarith)),high h⟩

lemma openEdge (e : E) : IsOpen {x : Graph Q | edgeName Q x = some e} := by
  classical
  refine (graphOpen Q _).mpr fun d => ?_
  have region : IsOpen {t : I | 0 < min t.val (1 - t.val) ∧ d = e} :=
    (isOpen_lt continuous_const
      (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val))).and isOpen_const
  convert region using 1
  ext t
  change (if 0 < min t.val (1 - t.val) then some d else none) = some e ↔ _ ∧ d = e
  by_cases h : 0 < min t.val (1 - t.val)
  · rw [if_pos h]
    exact ⟨fun k => ⟨h,Option.some.inj k⟩,fun k => congrArg some k.2⟩
  · rw [if_neg h]
    exact ⟨fun k => (by cases k),fun k => absurd k.1 h⟩

end General

abbrev Word := FreeGroup Bool

-- From each word, one edge for each of the two letters.
def wordGraph : DirectedMultigraph Word (Word × Bool) where
  source e := e.1
  target e := e.1 * FreeGroup.of e.2

abbrev Tree := GraphRealization wordGraph

abbrev node (w : Word) : Tree := vertexAt wordGraph w

section Paths

abbrev ArrowTo (w : Word) : Type :=
  (FundamentalGroupoid.mk (node 1)) ⟶ (FundamentalGroupoid.mk (node w))

def stepArrow (w : Word) (i : Bool) : (FundamentalGroupoid.mk (node w)) ⟶
    .mk (node (w * FreeGroup.of i)) :=
  eqToHom (congrArg FundamentalGroupoid.mk (edgeStart wordGraph (w,i)).symm) ≫
    edgeArrow wordGraph (w,i) ≫
    eqToHom (congrArg FundamentalGroupoid.mk (edgeEnd wordGraph (w,i)))

def step (i : Bool) (z : Σ w, ArrowTo w) : Σ w, ArrowTo w :=
  ⟨z.1 * FreeGroup.of i,z.2 ≫ stepArrow z.1 i⟩

lemma stepBijective (i : Bool) : Function.Bijective (step i) := by
  constructor
  · rintro ⟨v,p⟩ ⟨w,q⟩ same
    have words : v = w := mul_right_cancel (congrArg Sigma.fst same)
    subst words
    have arrows : p ≫ stepArrow v i = q ≫ stepArrow v i := eq_of_heq (Sigma.mk.inj same).2
    exact congrArg (Sigma.mk v) ((cancel_mono _).mp arrows)
  · rintro ⟨w,q⟩
    obtain ⟨v,rfl⟩ : ∃ v, w = v * FreeGroup.of i := ⟨w * (FreeGroup.of i)⁻¹,by group⟩
    refine ⟨⟨v,q ≫ inv (stepArrow v i)⟩,congrArg (Sigma.mk _) ?_⟩
    simp

def act : Word →* (Equiv.Perm (Σ w, ArrowTo w))ᵐᵒᵖ :=
  FreeGroup.lift fun i => MulOpposite.op (Equiv.ofBijective (step i) (stepBijective i))

lemma actWord (w : Word) : ∀ z, ((act w).unop z).1 = z.1 * w := by
  induction w using FreeGroup.induction_on with
  | C1 => intro z; rw [map_one, mul_one]; rfl
  | of i => intro z; rw [act, FreeGroup.lift_apply_of]; rfl
  | inv_of i _ =>
    intro z
    rw [act, map_inv, FreeGroup.lift_apply_of, MulOpposite.unop_inv, MulOpposite.unop_op,
      eq_mul_inv_iff_mul_eq]
    exact congrArg Sigma.fst ((Equiv.ofBijective (step i) (stepBijective i)).apply_symm_apply z)
  | mul v w first second =>
    intro z
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, second, first, mul_assoc]

lemma straightArrows : ∃ c : ∀ w, ArrowTo w, ∀ w i, c (w * FreeGroup.of i) = c w ≫ stepArrow w i := by
  have each (w : Word) : ∃ p : ArrowTo w, (act w).unop ⟨1,𝟙 _⟩ = ⟨w,p⟩ := by
    have word := actWord w ⟨1,𝟙 _⟩
    rw [one_mul] at word
    generalize (act w).unop ⟨1,𝟙 _⟩ = z at word
    obtain ⟨v,p⟩ := z
    change v = w at word
    subst word
    exact ⟨p,rfl⟩
  choose c value using each
  refine ⟨c,fun w i => ?_⟩
  have next := value (w * FreeGroup.of i)
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, value w, act, FreeGroup.lift_apply_of] at next
  exact (eq_of_heq (Sigma.mk.inj next).2).symm

def Straight (c : ∀ w, ArrowTo w) {x : PathGroupoid Tree}
    (q : FundamentalGroupoid.mk (node 1) ⟶ x) : Prop :=
  ∃ (w : Word) (h : node w = x.as), q = c w ≫ eqToHom (congrArg FundamentalGroupoid.mk h)

variable {c : ∀ w, ArrowTo w} (advance : ∀ w i, c (w * FreeGroup.of i) = c w ≫ stepArrow w i)

lemma straightUnique {x : PathGroupoid Tree} {p q : FundamentalGroupoid.mk (node 1) ⟶ x}
    (first : Straight c p) (second : Straight c q) : p = q := by
  obtain ⟨v,h,rfl⟩ := first
  obtain ⟨w,k,rfl⟩ := second
  cases vertexInjective wordGraph (h.trans k.symm)
  rfl

lemma endsCancel {C : Type*} [Category C] {a b b' d d' : C} (f : a ⟶ b) (first : b = b')
    (g : b' ⟶ d) (last : d = d') (back : d' = d) :
    (f ≫ eqToHom first ≫ g ≫ eqToHom last) ≫ eqToHom back = f ≫ eqToHom first ≫ g := by
  subst first last
  simp

include advance in
lemma straightMoves {x y : PathGroupoid Tree} {p : x ⟶ y} (made : Generated p) :
    (∀ q, Straight c q → Straight c (q ≫ p)) ∧
      ∀ q, Straight c q → Straight c (q ≫ Groupoid.inv p) := by
  induction made with
  | refl x =>
    refine ⟨fun q h => by rwa [Category.comp_id],fun q h => ?_⟩
    rwa [Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id]
  | comp _ _ one two =>
    refine ⟨fun q h => ?_,fun q h => ?_⟩
    · rw [← Category.assoc]
      exact two.1 _ (one.1 _ h)
    · rw [Groupoid.inv_eq_inv, IsIso.inv_comp, ← Category.assoc, ← Groupoid.inv_eq_inv,
        ← Groupoid.inv_eq_inv]
      exact one.2 _ (two.2 _ h)
  | inv _ one =>
    refine ⟨one.2,fun q h => ?_⟩
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_inv]
    exact one.1 _ h
  | edge e =>
    obtain ⟨v,i⟩ := e
    constructor
    · rintro _ ⟨w,h,rfl⟩
      cases vertexInjective wordGraph (h.trans (edgeStart wordGraph (v,i)))
      refine ⟨v * FreeGroup.of i,(edgeEnd wordGraph (v,i)).symm,?_⟩
      rw [advance]
      exact (Category.assoc _ _ _).trans (endsCancel _ _ _ _ _).symm
    · rintro _ ⟨w,h,rfl⟩
      cases vertexInjective wordGraph (h.trans (edgeEnd wordGraph (v,i)))
      refine ⟨v,(edgeStart wordGraph (v,i)).symm,?_⟩
      rw [Groupoid.inv_eq_inv, IsIso.comp_inv_eq]
      change c (v * FreeGroup.of i) ≫ _ = _
      rw [advance]
      exact (endsCancel _ _ _ _ _).trans (Category.assoc _ _ _).symm

lemma reached (x : Tree) : ∃ w, Nonempty (FundamentalGroupoid.mk (node w) ⟶ .mk x) := by
  rcases graphPoint wordGraph x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · exact ⟨a,⟨𝟙 _⟩⟩
  · exact ⟨e.1,⟨eqToHom (congrArg FundamentalGroupoid.mk (edgeStart wordGraph e).symm) ≫
      (FundamentalGroupoid.map (edgeAt wordGraph e)).map (line 0 t)⟩⟩

theorem treeSimplyConnected : SimplyConnectedSpace Tree := by
  obtain ⟨c,advance⟩ := straightArrows
  have vertices {v w : Word} (p q : FundamentalGroupoid.mk (node v) ⟶ .mk (node w)) : p = q := by
    have begin' : Straight c (c v) := ⟨v,rfl,by simp⟩
    have move (r : FundamentalGroupoid.mk (node v) ⟶ .mk (node w)) : Straight c (c v ≫ r) :=
      (straightMoves advance (edgesGenerate r ⟨v,rfl⟩ ⟨w,rfl⟩)).1 _ begin'
    exact (cancel_epi (c v)).mp (straightUnique (move p) (move q))
  refine simply_connected_iff_paths_homotopic.mpr ⟨⟨⟨node 1⟩,fun x y => ?_⟩,fun x y => ⟨fun p q => ?_⟩⟩
  · obtain ⟨v,⟨p⟩⟩ := reached x
    obtain ⟨w,⟨q⟩⟩ := reached y
    have arrow : FundamentalGroupoid.mk x ⟶ .mk y := Groupoid.inv p ≫ Groupoid.inv (c v) ≫ c w ≫ q
    induction arrow using Quotient.ind with
    | _ path => exact ⟨path⟩
  · obtain ⟨v,⟨l⟩⟩ := reached x
    obtain ⟨w,⟨r⟩⟩ := reached y
    let p' : FundamentalGroupoid.mk x ⟶ .mk y := p
    let q' : FundamentalGroupoid.mk x ⟶ .mk y := q
    have same := vertices (l ≫ p' ≫ inv r) (l ≫ q' ≫ inv r)
    exact (cancel_mono (inv r)).mp ((cancel_epi l).mp same)

end Paths

section Action

def shift (w : Word) : Tree → Tree :=
  descend (fun a => node (w * a)) (fun e t => edgeAt wordGraph (w * e.1,e.2) t)
    (fun e => edgeStart wordGraph (w * e.1,e.2))
    (fun e => (edgeEnd wordGraph (w * e.1,e.2)).trans (congrArg node (mul_assoc _ _ _)))

lemma shiftNode (w a : Word) : shift w (node a) = node (w * a) := rfl
lemma shiftEdge (w : Word) (e : Word × Bool) (t : I) :
    shift w (edgeAt wordGraph e t) = edgeAt wordGraph (w * e.1,e.2) t := rfl

instance : MulAction Word Tree where
  smul := shift
  one_smul x := by
    change shift 1 x = x
    rcases graphPoint wordGraph x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
    · rw [shiftNode, one_mul]
    · rw [shiftEdge, one_mul]
  mul_smul v w x := by
    change shift (v * w) x = shift v (shift w x)
    rcases graphPoint wordGraph x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
    · rw [shiftNode, shiftNode, shiftNode, mul_assoc]
    · rw [shiftEdge, shiftEdge, shiftEdge, mul_assoc]

instance : ContinuousConstSMul Word Tree where
  continuous_const_smul w := by
    change Continuous (shift w)
    exact descendContinuous _ _ fun e : Word × Bool => (edgeAt wordGraph (w * e.1,e.2)).continuous

lemma settledShift (w : Word) (x : Tree) :
    settled wordGraph (shift w x) = shift w (settled wordGraph x) := by
  rcases graphPoint wordGraph x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩ <;> rfl

lemma freeShift (x : Tree) : ∃ U ∈ 𝓝 x, ∀ w : Word, ((w • ·) '' U ∩ U).Nonempty → w = 1 := by
  rcases pointKinds wordGraph x with ⟨a,rfl⟩ | ⟨e,t,rfl,low,high⟩
  · refine ⟨star wordGraph a,(starOpen wordGraph a).mem_nhds ⟨(by
      change (0 : ℝ) < 1 / 3; norm_num),rfl⟩,?_⟩
    rintro w ⟨_,⟨z,one,rfl⟩,two⟩
    have same : node (w * a) = node a :=
      (congrArg (shift w) one.2).symm.trans ((settledShift w z).symm.trans two.2)
    exact mul_eq_right.mp (vertexInjective wordGraph same)
  · have inside : edgeAt wordGraph e t ∈ inner wordGraph :=
      (show 0 < min t.val (1 - t.val) from lt_min_iff.mpr ⟨low,by linarith⟩)
    refine ⟨_,(openEdge wordGraph e).mem_nhds (edgeNameEdge wordGraph inside),?_⟩
    rintro w ⟨_,⟨z,one,rfl⟩,two⟩
    rcases pointKinds wordGraph z with ⟨a,rfl⟩ | ⟨d,s,rfl,low',high'⟩
    · cases one
    · have place (d : Word × Bool) : edgeAt wordGraph d s ∈ inner wordGraph :=
        (show 0 < min s.val (1 - s.val) from lt_min_iff.mpr ⟨low',by linarith⟩)
      have first : d = e := Option.some.inj ((edgeNameEdge wordGraph (place d)).symm.trans one)
      have second : (w * d.1,d.2) = e :=
        Option.some.inj ((edgeNameEdge wordGraph (place (w * d.1,d.2))).symm.trans two)
      exact mul_eq_right.mp (congrArg Prod.fst (second.trans first.symm))

end Action

section Projection
variable (x y : Circle)

abbrev join : CircleWedge x y := pushLeft (fun _ : Unit => x) (fun _ => y) x

-- The letters run once around the first and the second circle, starting at the join.
def circlePath (i : Bool) (t : I) : CircleWedge x y :=
  if i then pushRight (fun _ : Unit => x) (fun _ => y) (y * Wrap t.val)
  else pushLeft (fun _ : Unit => x) (fun _ => y) (x * Wrap t.val)

lemma joinRight : pushRight (fun _ : Unit => x) (fun _ => y) y = join x y := (pushCommutes _ _ ()).symm

lemma wrapOne : Wrap 1 = 1 := by
  rw [← wrap_zero]
  exact (p125_l36 1 0).mpr ⟨1,by norm_num⟩

lemma circleStart (i : Bool) : circlePath x y i 0 = join x y := by
  cases i
  · change pushLeft _ _ (x * Wrap 0) = _
    rw [wrap_zero, mul_one]
  · change pushRight _ _ (y * Wrap 0) = _
    rw [wrap_zero, mul_one]
    exact joinRight x y

lemma circleEnd (i : Bool) : circlePath x y i 1 = join x y := by
  cases i
  · change pushLeft _ _ (x * Wrap 1) = _
    rw [wrapOne, mul_one]
  · change pushRight _ _ (y * Wrap 1) = _
    rw [wrapOne, mul_one]
    exact joinRight x y

lemma circleContinuous (i : Bool) : Continuous (circlePath x y i) := by
  cases i
  · exact (pushLeft _ _).continuous.comp
      (continuous_const.mul (Wrap.continuous.comp continuous_subtype_val))
  · exact (pushRight _ _).continuous.comp
      (continuous_const.mul (Wrap.continuous.comp continuous_subtype_val))

def unroll : Tree → CircleWedge x y :=
  descend (fun _ => join x y) (fun e t => circlePath x y e.2 t)
    (fun e => circleStart x y e.2) (fun e => circleEnd x y e.2)

lemma unrollEdge (e : Word × Bool) (t : I) :
    unroll x y (edgeAt wordGraph e t) = circlePath x y e.2 t := rfl

lemma unrollContinuous : Continuous (unroll x y) :=
  descendContinuous _ _ fun e => circleContinuous x y e.2

lemma onceAround (z : Circle) : ∃ t : I, Wrap t.val = z := by
  obtain ⟨s,rfl⟩ := wrap_surj z
  refine ⟨⟨Int.fract s,Int.fract_nonneg s,(Int.fract_lt_one s).le⟩,(p125_l36 _ _).mpr ⟨-⌊s⌋,?_⟩⟩
  change Int.fract s - s = _
  rw [Int.cast_neg]
  linarith [Int.self_sub_floor s]

lemma circlesCover (z : CircleWedge x y) : ∃ i t, circlePath x y i t = z := by
  induction z using Quot.ind with
  | _ piece =>
    rcases piece with z | z
    · obtain ⟨t,same⟩ := onceAround (x⁻¹ * z)
      refine ⟨false,t,?_⟩
      change pushLeft _ _ (x * Wrap t.val) = _
      rw [same, mul_inv_cancel_left]
      rfl
    · obtain ⟨t,same⟩ := onceAround (y⁻¹ * z)
      refine ⟨true,t,?_⟩
      change pushRight _ _ (y * Wrap t.val) = _
      rw [same, mul_inv_cancel_left]
      rfl

lemma unrollQuotient : IsQuotientMap (unroll x y) := by
  let sample : (Σ _ : Bool, I) → Tree := fun z => edgeAt wordGraph (1,z.1) z.2
  have steady : Continuous sample := continuous_sigma fun i => (edgeAt wordGraph (1,i)).continuous
  have hausdorff : T2Space (CircleWedge x y) := (axesHomeo x y).symm.t2Space
  have whole : Continuous (unroll x y ∘ sample) := (unrollContinuous x y).comp steady
  refine IsQuotientMap.of_comp steady (unrollContinuous x y)
    (whole.isClosedMap.isQuotientMap whole fun z => ?_)
  obtain ⟨i,t,same⟩ := circlesCover x y z
  exact ⟨⟨i,t⟩,same⟩

lemma wrapInjective {s t : I} (ls : 0 < s.val) (hs : s.val < 1) (lt' : 0 < t.val) (ht : t.val < 1)
    (same : Wrap s.val = Wrap t.val) : s = t := by
  obtain ⟨n,h⟩ := (p125_l36 _ _).mp same
  have a : (-1 : ℝ) < n := by linarith
  have b : (n : ℝ) < 1 := by linarith
  have zero : n = 0 := by
    have a' : -1 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  rw [zero, Int.cast_zero, sub_eq_zero] at h
  exact Subtype.ext h

lemma wrapProper {t : I} (low : 0 < t.val) (high : t.val < 1) : Wrap t.val ≠ 1 := by
  intro same
  rw [← wrap_zero] at same
  obtain ⟨n,h⟩ := (p125_l36 _ _).mp same
  rw [sub_zero] at h
  have a : 0 < n := by exact_mod_cast h ▸ low
  have b : n < 1 := by exact_mod_cast h ▸ high
  omega

lemma circleCoordinates (i : Bool) (t : I) : (axesHomeo x y (circlePath x y i t)).val =
    if i then (x,y * Wrap t.val) else (x * Wrap t.val,y) := by cases i <;> rfl

lemma joinCoordinates : (axesHomeo x y (join x y)).val = (x,y) := rfl

lemma circleProper (i : Bool) {t : I} (low : 0 < t.val) (high : t.val < 1) :
    circlePath x y i t ≠ join x y := by
  intro same
  have h := congrArg (fun z => (axesHomeo x y z).val) same
  change (axesHomeo x y _).val = (axesHomeo x y _).val at h
  rw [circleCoordinates, joinCoordinates] at h
  cases i
  · exact wrapProper low high (mul_eq_left.mp (congrArg Prod.fst h))
  · exact wrapProper low high (mul_eq_left.mp (congrArg Prod.snd h))

lemma circleInjective {i j : Bool} {s t : I} (ls : 0 < s.val) (hs : s.val < 1) (lt' : 0 < t.val)
    (ht : t.val < 1) (same : circlePath x y i s = circlePath x y j t) : i = j ∧ s = t := by
  have h := congrArg (fun z => (axesHomeo x y z).val) same
  change (axesHomeo x y _).val = (axesHomeo x y _).val at h
  rw [circleCoordinates, circleCoordinates] at h
  cases i <;> cases j
  · exact ⟨rfl,wrapInjective ls hs lt' ht (mul_left_cancel (congrArg Prod.fst h))⟩
  · exact absurd (mul_eq_left.mp (congrArg Prod.fst h)) (wrapProper ls hs)
  · exact absurd (mul_eq_left.mp (congrArg Prod.snd h)) (wrapProper ls hs)
  · exact ⟨rfl,wrapInjective ls hs lt' ht (mul_left_cancel (congrArg Prod.snd h))⟩

lemma sameImage {a b : Tree} : unroll x y a = unroll x y b ↔ a ∈ MulAction.orbit Word b := by
  constructor
  · intro same
    rcases pointKinds wordGraph a with ⟨v,rfl⟩ | ⟨d,s,rfl,ls,hs⟩ <;>
    rcases pointKinds wordGraph b with ⟨w,rfl⟩ | ⟨e,t,rfl,lt',ht⟩
    · refine ⟨v * w⁻¹,?_⟩
      change shift _ _ = _
      rw [shiftNode, inv_mul_cancel_right]
    · exact absurd same.symm (circleProper x y e.2 lt' ht)
    · exact absurd same (circleProper x y d.2 ls hs)
    · obtain ⟨letter,rfl⟩ := circleInjective x y ls hs lt' ht same
      refine ⟨d.1 * e.1⁻¹,?_⟩
      change shift _ _ = _
      rw [shiftEdge, inv_mul_cancel_right, ← letter]
  · rintro ⟨w,rfl⟩
    change unroll x y (shift w b) = _
    rcases graphPoint wordGraph b with ⟨v,rfl⟩ | ⟨e,t,rfl⟩ <;> rfl

theorem unrollQuotientCover : IsQuotientCoveringMap (unroll x y) Word where
  toIsQuotientMap := unrollQuotient x y
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := sameImage x y
  disjoint := freeShift

end Projection

-- An edge direction at a word: an edge together with one of its two ends.
abbrev Directions (w : Word) :=
  {h : (Word × Bool) × Bool // (if h.2 then wordGraph.target h.1 else wordGraph.source h.1) = w}

def directionsEquiv (w : Word) : Directions w ≃ Bool × Bool where
  toFun h := (h.val.1.2,h.val.2)
  invFun k := ⟨((if k.2 then w * (FreeGroup.of k.1)⁻¹ else w,k.1),k.2),by
    obtain ⟨i,side⟩ := k
    cases side
    · rfl
    · exact inv_mul_cancel_right w (FreeGroup.of i)⟩
  left_inv := by
    rintro ⟨⟨⟨v,i⟩,side⟩,same⟩
    cases side
    · change v = w at same
      subst same
      rfl
    · change v * FreeGroup.of i = w at same
      subst same
      refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl)
      exact mul_inv_cancel_right v (FreeGroup.of i)
  right_inv _ := rfl

end WedgeTree

open WedgeTree in
/-- The word tree, with each letter wound once around its circle, is the universal cover. Its
vertices are the points over the join, with four edge directions at each, one for each end of each
circle. -/
theorem figure_8_8 (x y : Circle) :
    Universal (unroll x y) ∧
    unroll x y ⁻¹' {join x y} = range node ∧ Function.Injective node ∧
    (∀ (w : Word) (i : Bool) (t : I),
      unroll x y (edgeAt wordGraph (w,i) t) = circlePath x y i t) ∧
    ∀ w : Word, Function.Bijective (fun h : Directions w => (h.val.1.2,h.val.2)) ∧
      Nat.card (Directions w) = 4 := by
  refine ⟨⟨(unrollQuotientCover x y).isCoveringMap,treeSimplyConnected⟩,?_,
    vertexInjective wordGraph,fun _ _ _ => rfl,fun w => ⟨(directionsEquiv w).bijective,?_⟩⟩
  · ext z
    constructor
    · intro over
      rcases pointKinds wordGraph z with ⟨a,rfl⟩ | ⟨e,t,rfl,low,high⟩
      · exact ⟨a,rfl⟩
      · exact absurd over (circleProper x y e.2 low high)
    · rintro ⟨a,rfl⟩
      rfl
  · rw [Nat.card_congr (directionsEquiv w)]
    simp
abbrev WedgeUniversalTree := figure_8_8

end Laures.ABasicCourseInTopology.Chapter08
