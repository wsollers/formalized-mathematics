import Laures.ABasicCourseInTopology.Chapter07.VanKampen
import Laures.ABasicCourseInTopology.Chapter02.Cells
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.CompactOpen

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 CategoryTheory Set
open scoped unitInterval

namespace GraphPaths

variable {V E : Type*} (Q : DirectedMultigraph V E)

abbrev Graph := GraphRealization Q

def vertexAt (a : V) : Graph Q := Quot.mk _ (Sum.inl (WithTopology.toTopology ⊥ a))

lemma edgeContinuous (e : E) :
    Continuous fun t : I => (Quot.mk _ (Sum.inr ⟨e,t⟩) : Graph Q) := by
  have side : Continuous fun t : I => (⟨e,t⟩ : Σ _ : E, I) :=
    @continuous_sigmaMk E (fun _ => ↥I) _ e
  exact (pushRight _ _).continuous.comp side

def edgeAt (e : E) : C(I,Graph Q) := ⟨fun t => Quot.mk _ (Sum.inr ⟨e,t⟩),edgeContinuous Q e⟩

lemma edgeStart (e : E) : edgeAt Q e 0 = vertexAt Q (Q.source e) := 
  (Quot.sound (Seam.glue (⟨e,false⟩ : Σ _ : E, Bool))).symm
lemma edgeEnd (e : E) : edgeAt Q e 1 = vertexAt Q (Q.target e) := 
  (Quot.sound (Seam.glue (⟨e,true⟩ : Σ _ : E, Bool))).symm

lemma graphPoint (x : Graph Q) : (∃ a, x = vertexAt Q a) ∨ ∃ e t, x = edgeAt Q e t := by
  induction x using Quot.ind with
  | _ piece =>
    rcases piece with a | ⟨e,t⟩
    · exact Or.inl ⟨a.ofTopology,rfl⟩
    · exact Or.inr ⟨e,t,rfl⟩

lemma graphOpen (S : Set (Graph Q)) : IsOpen S ↔ ∀ e, IsOpen (edgeAt Q e ⁻¹' S) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sum_iff, isOpen_sigma_iff]
  refine ⟨fun both => both.2, fun edges => ⟨?_,edges⟩⟩
  rw [WithTopology.isOpen_iff]
  trivial

variable {Q} in
def descend {T : Type*} (atVertex : V → T) (along : E → I → T)
    (starts : ∀ e, along e 0 = atVertex (Q.source e))
    (ends : ∀ e, along e 1 = atVertex (Q.target e)) : Graph Q → T :=
  Quot.lift (Sum.elim (fun a => atVertex a.ofTopology) (fun z => along z.1 z.2)) (by
    intro _ _ related
    cases related with
    | glue z =>
      obtain ⟨e,side⟩ := z
      cases side
      · exact (starts e).symm
      · exact (ends e).symm)

variable {Q} in
lemma descendContinuous {T : Type*} [TopologicalSpace T] {atVertex : V → T} {along : E → I → T}
    (starts : ∀ e, along e 0 = atVertex (Q.source e))
    (ends : ∀ e, along e 1 = atVertex (Q.target e)) (edges : ∀ e, Continuous (along e)) :
    Continuous (descend atVertex along starts ends) :=
  continuous_def.mpr fun _ opened => (graphOpen Q _).mpr fun e => opened.preimage (edges e)

section Functions

def depth : C(Graph Q,ℝ) where
  toFun := descend (fun _ => 0) (fun _ t => min t.val (1 - t.val)) (by simp) (by simp)
  continuous_toFun := descendContinuous _ _ fun _ =>
    continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)

lemma depthVertex (a : V) : depth Q (vertexAt Q a) = 0 := rfl
lemma depthEdge (e : E) (t : I) : depth Q (edgeAt Q e t) = min t.val (1 - t.val) := rfl

def near : Set (Graph Q) := {x | depth Q x < 1 / 3}
def inner : Set (Graph Q) := {x | 0 < depth Q x}

lemma twoOpen : TwoOpen (near Q) (inner Q) where
  left := isOpen_lt (depth Q).continuous continuous_const
  right := isOpen_lt continuous_const (depth Q).continuous
  cover := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    by_cases small : depth Q x < 1 / 3
    · exact Or.inl small
    · exact Or.inr (lt_of_lt_of_le (by norm_num) (not_lt.mp small))

-- The edge and the coordinate are defined on the inner part; elsewhere the value is irrelevant.
def edgeName : Graph Q → Option E := by
  classical
  exact descend (fun _ => none) (fun e t => if 0 < min t.val (1 - t.val) then some e else none)
    (by simp) (by simp)

def coordinate : Graph Q → I := by
  classical
  exact descend (fun _ => 0) (fun _ t => if 0 < min t.val (1 - t.val) then t else 0)
    (by simp) (by simp)

lemma edgeNameEdge {e : E} {t : I} (inside : edgeAt Q e t ∈ inner Q) :
    edgeName Q (edgeAt Q e t) = some e := by classical exact if_pos inside
lemma coordinateEdge {e : E} {t : I} (inside : edgeAt Q e t ∈ inner Q) :
    coordinate Q (edgeAt Q e t) = t := by classical exact if_pos inside

lemma vertexOuter (a : V) : vertexAt Q a ∉ inner Q := fun h => lt_irrefl (0 : ℝ) h

lemma innerPoint {x : Graph Q} (inside : x ∈ inner Q) :
    ∃ e, edgeName Q x = some e ∧ x = edgeAt Q e (coordinate Q x) := by
  rcases graphPoint Q x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · exact absurd inside (vertexOuter Q a)
  · exact ⟨e,edgeNameEdge Q inside,congrArg (edgeAt Q e) (coordinateEdge Q inside).symm⟩

lemma innerOnEdge {x y : Graph Q} (path : Path x y) (inside : ∀ t, path t ∈ inner Q) :
    ∃ e, ∃ q : C(I,I), ∀ t, path t = edgeAt Q e (q t) := by
  letI : TopologicalSpace (Option E) := ⊥
  letI : DiscreteTopology (Option E) := ⟨rfl⟩
  have opened : IsOpen {t : I | 0 < min t.val (1 - t.val)} :=
    isOpen_lt continuous_const
      (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val))
  have names : ContinuousOn (edgeName Q) (inner Q) := by
    refine (continuousOn_open_iff (twoOpen Q).right).mpr fun S _ => (graphOpen Q _).mpr fun e => ?_
    by_cases member : some e ∈ S
    · convert opened using 1
      ext t
      exact ⟨And.left, fun h => ⟨h,show edgeName Q _ ∈ S by rw [edgeNameEdge Q h]; exact member⟩⟩
    · convert isOpen_empty using 1
      refine eq_empty_of_forall_notMem fun t h => member ?_
      have value : edgeName Q (edgeAt Q e t) ∈ S := h.2
      rwa [edgeNameEdge Q h.1] at value
  have places : ContinuousOn (coordinate Q) (inner Q) := by
    refine (continuousOn_open_iff (twoOpen Q).right).mpr fun S open' => (graphOpen Q _).mpr fun e => ?_
    convert opened.inter open' using 1
    ext t
    constructor
    · intro h
      have value : coordinate Q (edgeAt Q e t) ∈ S := h.2
      rw [coordinateEdge Q h.1] at value
      exact ⟨h.1,value⟩
    · intro h
      exact ⟨h.1,show coordinate Q _ ∈ S by rw [coordinateEdge Q h.1]; exact h.2⟩
  have steady : Continuous fun t => edgeName Q (path t) :=
    names.comp_continuous path.continuous inside
  obtain ⟨e,named,_⟩ := innerPoint Q (inside 0)
  refine ⟨e,⟨fun t => coordinate Q (path t),places.comp_continuous path.continuous inside⟩,?_⟩
  intro t
  obtain ⟨other,named',same⟩ := innerPoint Q (inside t)
  have equal : some other = some e := named'.symm.trans
    ((PreconnectedSpace.constant inferInstance steady (x := t) (y := 0)).trans named)
  cases equal
  exact same

end Functions

section Settling

-- Near its ends every edge is squeezed onto the end; the middle third is stretched.
def squeeze (t : I) : I := projIcc 0 1 zero_le_one (3 * t.val - 1)

def mix (t s : I) : I := Icc.convexComb t (squeeze t) s

lemma squeezeZero : squeeze 0 = 0 := projIcc_of_le_left _ (by norm_num)
lemma squeezeOne : squeeze 1 = 1 := projIcc_of_right_le _ (by norm_num)

lemma squeezeEnd {t : I} (small : min t.val (1 - t.val) < 1 / 3) : squeeze t = 0 ∨ squeeze t = 1 := by
  rcases min_lt_iff.mp small with h | h
  · exact Or.inl (projIcc_of_le_left _ (by linarith))
  · exact Or.inr (projIcc_of_right_le _ (by linarith))

lemma mixContinuous : Continuous fun pair : I × I => mix pair.1 pair.2 := by
  have inner' : Continuous squeeze :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine continuous_induced_rng.mpr ?_
  change Continuous fun pair : I × I => (Icc.convexComb pair.1 (squeeze pair.1) pair.2 : ℝ)
  simp only [Icc.coe_convexComb]
  fun_prop

lemma mixStart (t : I) : mix t 0 = t := by simp [mix]
lemma mixEnd (t : I) : mix t 1 = squeeze t := by simp [mix]
lemma mixSame {t : I} (fixed : squeeze t = t) (s : I) : mix t s = t := by
  rw [mix, fixed]
  apply Subtype.ext
  simp [Icc.convexComb]
  try ring

def settle : Graph Q → C(I,Graph Q) :=
  descend (fun a => ContinuousMap.const I (vertexAt Q a))
    (fun e t => (edgeAt Q e).comp ⟨mix t,mixContinuous.comp (continuous_const.prodMk continuous_id)⟩)
    (fun e => by ext s; exact (congrArg (edgeAt Q e) (mixSame squeezeZero s)).trans (edgeStart Q e))
    (fun e => by ext s; exact (congrArg (edgeAt Q e) (mixSame squeezeOne s)).trans (edgeEnd Q e))

lemma settleContinuous : Continuous (settle Q) :=
  descendContinuous _ _ fun e =>
    (ContinuousMap.curry ⟨fun pair : I × I => edgeAt Q e (mix pair.1 pair.2),
      (edgeAt Q e).continuous.comp mixContinuous⟩).continuous

def settled : C(Graph Q,Graph Q) := ⟨fun x => settle Q x 1,
  (continuous_eval_const (F := C(I,Graph Q)) 1).comp (settleContinuous Q)⟩

lemma settleStart (x : Graph Q) : settle Q x 0 = x := by
  rcases graphPoint Q x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · rfl
  · exact congrArg (edgeAt Q e) (mixStart t)

def settling : ContinuousMap.Homotopy (ContinuousMap.id (Graph Q)) (settled Q) where
  toFun pair := settle Q pair.2 pair.1
  continuous_toFun := ((settleContinuous Q).comp continuous_snd).eval continuous_fst
  map_zero_left := settleStart Q
  map_one_left _ := rfl

lemma settledNear {x : Graph Q} (small : x ∈ near Q) : settled Q x ∈ range (vertexAt Q) := by
  rcases graphPoint Q x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · exact ⟨a,rfl⟩
  · change edgeAt Q e (mix t 1) ∈ _
    rw [mixEnd]
    rcases squeezeEnd small with h | h <;> rw [h]
    · exact ⟨_,(edgeStart Q e).symm⟩
    · exact ⟨_,(edgeEnd Q e).symm⟩

lemma constantOnVertices {x y : Graph Q} (path : Path x y)
    (fixed : ∀ t, path t ∈ range (vertexAt Q)) (t : I) : path t = x := by
  have closed : ∀ S : Set (Graph Q), S ⊆ range (vertexAt Q) → IsClosed S := by
    intro S inside
    rw [← isOpen_compl_iff, graphOpen]
    intro e
    rw [preimage_compl, isOpen_compl_iff]
    refine ((Set.finite_singleton (1 : I)).insert 0).subset ?_ |>.isClosed
    intro s member
    obtain ⟨a,same⟩ := inside member
    have zero : min s.val (1 - s.val) = 0 := (congrArg (depth Q) same).symm
    rcases min_choice s.val (1 - s.val) with h | h
    · exact Or.inl (Subtype.ext (h.symm.trans zero))
    · exact Or.inr (Subtype.ext (by have := h.symm.trans zero; change s.val = 1; linarith))
  letI : DiscreteTopology (range (vertexAt Q)) := discreteTopology_iff_forall_isClosed.mpr
    fun S => isClosed_induced_iff.mpr ⟨Subtype.val '' S,
      closed _ (by rintro _ ⟨z,_,rfl⟩; exact z.property), preimage_image_eq S Subtype.val_injective⟩
  have steady : Continuous fun s => (⟨path s,fixed s⟩ : range (vertexAt Q)) :=
    path.continuous.subtype_mk _
  exact (congrArg Subtype.val (PreconnectedSpace.constant inferInstance steady
    (x := t) (y := 0))).trans path.source

end Settling

section Generation

instance intervalContractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by norm_num⟩

lemma functorInverse {C D : Type*} [Groupoid C] [Groupoid D] (F : C ⥤ D) {x y : C} (p : x ⟶ y) :
    F.map (Groupoid.inv p) = Groupoid.inv (F.map p) := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]

abbrev line (s t : I) : (FundamentalGroupoid.mk s) ⟶ (FundamentalGroupoid.mk t) :=
  (⟦PathConnectedSpace.somePath s t⟧ : Path.Homotopic.Quotient s t)

lemma lineUnique {s t : I} (p q : (FundamentalGroupoid.mk s) ⟶ (FundamentalGroupoid.mk t)) : p = q :=
  Subsingleton.elim (α := Path.Homotopic.Quotient s t) p q

inductive Along (e : E) : I → I → ∀ {x y : PathGroupoid (Graph Q)}, (x ⟶ y) → Prop where
  | mk (s t : I) (q : (FundamentalGroupoid.mk s) ⟶ (FundamentalGroupoid.mk t)) :
    Along e s t ((FundamentalGroupoid.map (edgeAt Q e)).map q)

variable {Q}

lemma Along.comp {e : E} {s t u : I} {x y z : PathGroupoid (Graph Q)} {p : x ⟶ y} {q : y ⟶ z}
    (first : Along Q e s t p) (second : Along Q e t u q) : Along Q e s u (p ≫ q) := by
  cases first with
  | mk a =>
    cases second with
    | mk b =>
      rw [← Functor.map_comp]
      exact .mk _ _ _

lemma Along.inv {e : E} {s t : I} {x y : PathGroupoid (Graph Q)} {p : x ⟶ y}
    (along : Along Q e s t p) : Along Q e t s (Groupoid.inv p) := by
  cases along with
  | mk a =>
    rw [← functorInverse]
    exact .mk _ _ _

lemma alongPath {e : E} {x y : Graph Q} (path : Path x y) (q : C(I,I))
    (on : ∀ t, path t = edgeAt Q e (q t)) :
    Along Q e (q 0) (q 1) (x := .mk x) (y := .mk y) ⟦path⟧ := by
  have first : x = edgeAt Q e (q 0) := path.source.symm.trans (on 0)
  have last : y = edgeAt Q e (q 1) := path.target.symm.trans (on 1)
  subst first last
  let r : Path (q 0) (q 1) := ⟨q,rfl,rfl⟩
  have same : path = r.map (edgeAt Q e).continuous := Path.ext (funext on)
  rw [same]
  exact .mk _ _ (⟦r⟧ : Path.Homotopic.Quotient (q 0) (q 1))

variable (Q) in
def edgeArrow (e : E) : (FundamentalGroupoid.mk (edgeAt Q e 0)) ⟶ .mk (edgeAt Q e 1) :=
  (FundamentalGroupoid.map (edgeAt Q e)).map (line 0 1)

inductive Generated : ∀ {x y : PathGroupoid (Graph Q)}, (x ⟶ y) → Prop where
  | refl (x : PathGroupoid (Graph Q)) : Generated (𝟙 x)
  | comp {x y z : PathGroupoid (Graph Q)} {p : x ⟶ y} {q : y ⟶ z} :
    Generated p → Generated q → Generated (p ≫ q)
  | inv {x y : PathGroupoid (Graph Q)} {p : x ⟶ y} : Generated p → Generated (Groupoid.inv p)
  | edge (e : E) : Generated (edgeArrow Q e)

lemma generatedAlong {e : E} {s t : I} {x y : PathGroupoid (Graph Q)} {p : x ⟶ y}
    (along : Along Q e s t p) (first : s = 0 ∨ s = 1) (last : t = 0 ∨ t = 1) : Generated p := by
  cases along with
  | mk q =>
    rcases first with rfl | rfl <;> rcases last with rfl | rfl
    · rw [lineUnique q (𝟙 _), CategoryTheory.Functor.map_id]
      exact .refl _
    · rw [lineUnique q (line 0 1)]
      exact .edge e
    · rw [lineUnique q (Groupoid.inv (line 0 1)), functorInverse]
      exact .inv (.edge e)
    · rw [lineUnique q (𝟙 _), CategoryTheory.Functor.map_id]
      exact .refl _

lemma generatedConstant {x y : Graph Q} (path : Path x y) (fixed : ∀ t, path t = x) :
    Generated (x := .mk x) (y := .mk y) ⟦path⟧ := by
  have same : y = x := path.target.symm.trans (fixed 1)
  subst same
  have trivial : path = Path.refl _ := Path.ext (funext fixed)
  rw [trivial]
  exact .refl _

-- A marked arrow reaches a point straight from an end of an edge containing it.
inductive Marked : ∀ {z x : PathGroupoid (Graph Q)}, (z ⟶ x) → Prop where
  | vertex (a : V) : Marked (𝟙 (.mk (vertexAt Q a)))
  | side {e : E} {s t : I} {z x : PathGroupoid (Graph Q)} {p : z ⟶ x} (ending : s = 0 ∨ s = 1) :
    Along Q e s t p → Marked p

lemma markedExists (x : PathGroupoid (Graph Q)) : ∃ z, ∃ p : z ⟶ x, Marked p := by
  obtain ⟨x⟩ := x
  rcases graphPoint Q x with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · exact ⟨_,_,.vertex a⟩
  · exact ⟨_,_,.side (Or.inl rfl) (.mk 0 t (line 0 t))⟩

lemma generatedSettle {z x : PathGroupoid (Graph Q)} {p : z ⟶ x} (marked : Marked p)
    (small : x.as ∈ near Q) :
    Generated (p ≫ (show x ⟶ .mk (settled Q x.as) from ⟦(settling Q).evalAt x.as⟧)) := by
  cases marked with
  | vertex a =>
    rw [Category.id_comp]
    exact generatedConstant _ fun _ => rfl
  | @side e s t _ _ _ ending along =>
    cases along with
    | mk q =>
      have second := alongPath (e := e) ((settling Q).evalAt (edgeAt Q e t))
        ⟨mix t,mixContinuous.comp (continuous_const.prodMk continuous_id)⟩ (fun _ => rfl)
      change Along Q e (mix t 0) (mix t 1) _ at second
      rw [mixStart, mixEnd] at second
      exact generatedAlong ((Along.mk s t q).comp second) ending (squeezeEnd small)

lemma generatedNear {x y : Graph Q} (path : Path x y) (small : ∀ t, path t ∈ near Q)
    {z w : PathGroupoid (Graph Q)} {p : z ⟶ .mk x} {q : w ⟶ .mk y}
    (first : Marked p) (last : Marked q) :
    Generated (p ≫ (show FundamentalGroupoid.mk x ⟶ .mk y from ⟦path⟧) ≫ Groupoid.inv q) := by
  have startNear : x ∈ near Q := path.source ▸ small 0
  have endNear : y ∈ near Q := path.target ▸ small 1
  let arrow : FundamentalGroupoid.mk x ⟶ .mk y := ⟦path⟧
  let hx : FundamentalGroupoid.mk x ⟶ .mk (settled Q x) := ⟦(settling Q).evalAt x⟧
  let hy : FundamentalGroupoid.mk y ⟶ .mk (settled Q y) := ⟦(settling Q).evalAt y⟧
  let moved : FundamentalGroupoid.mk (settled Q x) ⟶ .mk (settled Q y) :=
    ⟦path.map (settled Q).continuous⟧
  have square : arrow ≫ hy = hx ≫ moved :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso (settling Q)).naturality arrow
  have still : Generated moved := generatedConstant _
    (constantOnVertices Q _ fun t => settledNear Q (small t))
  have split : p ≫ arrow ≫ Groupoid.inv q =
      (p ≫ hx) ≫ moved ≫ Groupoid.inv (q ≫ hy) := by
    have solved : arrow = hx ≫ moved ≫ Groupoid.inv hy := by
      rw [← Category.assoc, ← square, Category.assoc, Groupoid.comp_inv, Category.comp_id]
    rw [solved]
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]
  exact split ▸ (generatedSettle first startNear).comp
    (still.comp (generatedSettle last endNear).inv)

lemma markedInner {d : E} {u : I} {z x : PathGroupoid (Graph Q)} {p : z ⟶ x} (marked : Marked p)
    (inside : x.as ∈ inner Q) (place : x.as = edgeAt Q d u) :
    ∃ s, (s = 0 ∨ s = 1) ∧ Along Q d s u p := by
  cases marked with
  | vertex a => exact absurd inside (vertexOuter Q a)
  | @side e s t _ _ _ ending along =>
    cases along with
    | mk q =>
      have names := (edgeNameEdge Q inside).symm.trans
        ((congrArg (edgeName Q) place).trans (edgeNameEdge Q (place ▸ inside)))
      have places := (coordinateEdge Q inside).symm.trans
        ((congrArg (coordinate Q) place).trans (coordinateEdge Q (place ▸ inside)))
      cases names
      cases places
      exact ⟨s,ending,.mk s t q⟩

lemma generatedInner {x y : Graph Q} (path : Path x y) (inside : ∀ t, path t ∈ inner Q)
    {z w : PathGroupoid (Graph Q)} {p : z ⟶ .mk x} {q : w ⟶ .mk y}
    (first : Marked p) (last : Marked q) :
    Generated (p ≫ (show FundamentalGroupoid.mk x ⟶ .mk y from ⟦path⟧) ≫ Groupoid.inv q) := by
  obtain ⟨e,r,on⟩ := innerOnEdge Q path inside
  obtain ⟨s,ending,one⟩ := markedInner (d := e) (u := r 0) first (path.source ▸ inside 0)
    (path.source.symm.trans (on 0))
  obtain ⟨t,ending',two⟩ := markedInner (d := e) (u := r 1) last (path.target ▸ inside 1)
    (path.target.symm.trans (on 1))
  exact generatedAlong (one.comp ((alongPath path r on).comp two.inv)) ending ending'

theorem edgesGenerate {x y : PathGroupoid (Graph Q)} (arrow : x ⟶ y)
    (first : x.as ∈ range (vertexAt Q)) (last : y.as ∈ range (vertexAt Q)) : Generated arrow := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨a,rfl⟩ := first
  obtain ⟨b,rfl⟩ := last
  induction arrow using Quotient.ind with
  | _ path =>
    let P (s t : I) := ∀ {z w : PathGroupoid (Graph Q)} {p : z ⟶ .mk (path s)} {q : w ⟶ .mk (path t)},
      Marked p → Marked q → Generated (p ≫
        (show FundamentalGroupoid.mk (path s) ⟶ .mk (path t) from ⟦path.subpath s t⟧) ≫ Groupoid.inv q)
    have whole : P 0 1 := by
      refine interval_induction (twoOpen Q) path.toContinuousMap P ?_ ?_ zero_le_one
      · intro r s t _ _ left right z w p q one two
        obtain ⟨m,k,middle⟩ := markedExists (Q := Q) (.mk (path s))
        have law : (show FundamentalGroupoid.mk (path r) ⟶ .mk (path t) from ⟦path.subpath r t⟧) =
            (show FundamentalGroupoid.mk (path r) ⟶ .mk (path s) from ⟦path.subpath r s⟧) ≫
            (show FundamentalGroupoid.mk (path s) ⟶ .mk (path t) from ⟦path.subpath s t⟧) :=
          (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath path r s t⟩).symm
        have both := (left one middle).comp (right middle two)
        rw [law]
        simpa [Groupoid.inv_eq_inv] using both
      · intro s t _ small z w p q one two
        rcases small with near' | inside
        · exact generatedNear (path.subpath s t) near' one two
        · exact generatedInner (path.subpath s t) inside one two
    have convert' : ∀ {u v : Graph Q} (given : Path u v) (hu : vertexAt Q a = u)
        (hv : vertexAt Q b = v), (∀ t, given t = path t) →
        (∀ {z w : PathGroupoid (Graph Q)} {p : z ⟶ .mk u} {q : w ⟶ .mk v}, Marked p → Marked q →
          Generated (p ≫ (show FundamentalGroupoid.mk u ⟶ .mk v from ⟦given⟧) ≫ Groupoid.inv q)) →
        Generated (x := .mk (vertexAt Q a)) (y := .mk (vertexAt Q b)) ⟦path⟧ := by
      intro u v given hu hv same claim
      subst hu hv
      have equal : given = path := Path.ext (funext same)
      subst equal
      have result := claim (.vertex a) (.vertex b)
      simpa [Groupoid.inv_eq_inv] using result
    exact convert' (path.subpath 0 1) path.source.symm path.target.symm (fun t => by simp) whole

end Generation
end GraphPaths
end Laures.ABasicCourseInTopology.Chapter07
