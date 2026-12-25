import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.BoundaryLoops
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Principles
import Mathlib.Topology.Subpath

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Metric Function
open scoped Topology unitInterval
namespace SimpleLoops
variable {U : Set ℂ} {x y z : U}

/-- Read the path in the ambient plane. The extension past the
endpoints supplies values of a total function, while Pieces only
looks at the given closed interval. -/
def curve (p : Path x y) (t : ℝ) := (p.extend t).val
def Regular (p : Path x y) := Pieces (curve p) 0 1

/-- Unit-interval form of the test, with the first endpoint omitted
from the simplicity condition as in Appendix B. -/
def Test (U : Set ℂ) := ∀ (x : U) (p : Path x x), Regular p →
  InjOn p (Ioc 0 1) → p.Homotopic (Path.refl x)

lemma scale {γ : ℝ → ℂ} {a b : ℝ} (p : Pieces γ a b) {k : ℝ} (hk : 0 < k) :
    Pieces (fun t => γ (k*t)) (a/k) (b/k) := by
  induction p with
  | @arc a b ab v cv nz d =>
    have maps : MapsTo (fun t => k*t) (Icc (a/k) (b/k)) (Icc a b) :=
      fun t m => ⟨(div_le_iff₀' hk).mp m.1,(le_div_iff₀' hk).mp m.2⟩
    refine .arc (div_lt_div_of_pos_right ab hk) (fun t => k • v (k*t))
      ((cv.comp (by fun_prop) maps).const_smul k)
      (fun _ m => smul_ne_zero hk.ne' (nz _ (maps m))) ?_
    intro t m
    have interior : k*t ∈ Ioo a b := ⟨(div_lt_iff₀' hk).mp m.1,(lt_div_iff₀' hk).mp m.2⟩
    simpa [Function.comp_def] using (d _ interior).scomp t ((hasDerivAt_id' t).const_mul k)
  | cut ac cb _ _ l r =>
    exact .cut (div_lt_div_of_pos_right ac hk) (div_lt_div_of_pos_right cb hk) l r

lemma Regular.join {p : Path x y} {q : Path y z} (a : Regular p) (b : Regular q) :
    Regular (p.trans q) := by
  have left := scale a zero_lt_two
  have right := scale (BoundaryLoops.shiftPieces b 1) zero_lt_two
  norm_num at left right
  refine .cut (c := 1/2) (by norm_num) (by norm_num)
    (BoundaryLoops.congrPieces left ?_) (BoundaryLoops.congrPieces right ?_)
  · intro t m
    rw [curve,Path.extend_trans_of_le_half _ _ m.2]
    rfl
  intro t m
  rw [curve,Path.extend_trans_of_half_le _ _ m.1]
  rfl

lemma Regular.part {p : Path x y} (r : Regular p) {a b : unitInterval} (h : a < b) :
    Regular (p.subpath a b) := by
  have pos : 0 < (b:ℝ)-a := sub_pos.mpr h
  have data := BoundaryLoops.restrictPieces r a.property.1 (show (a:ℝ) < b from h) b.property.2
  have change := scale (BoundaryLoops.shiftPieces data (-a)) pos
  rw [add_neg_cancel,zero_div,← sub_eq_add_neg,div_self pos.ne'] at change
  refine BoundaryLoops.congrPieces change ?_
  intro t m
  let s : unitInterval := ⟨t,m⟩
  have e : ((b:ℝ)-a)*t - -↑a = (Icc.convexComb a b s).val := by
    rw [Icc.coe_convexComb]
    dsimp [s];ring
  simp only [curve,Path.extend_apply _ m,e,Path.extend_apply _ (Icc.convexComb a b s).property]
  rfl

lemma injectivePart {p : Path x y} (inj : Injective p) {a b : unitInterval} (h : a < b) :
    Injective (p.subpath a b) := by
  intro s t eq
  have e := congrArg Subtype.val (inj (show p (Icc.convexComb a b s) = p (Icc.convexComb a b t) from eq))
  rw [Icc.coe_convexComb,Icc.coe_convexComb] at e
  apply Subtype.ext
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show (b:ℝ) ≠ a from ne_of_gt h))
  linarith

/-- Join two embedded arcs whose only allowed contact, apart from
their common endpoint, is at the ends of the whole path. -/
lemma joins {p : Path x y} {q : Path y z}
    (ip : Injective p) (iq : Injective q) (S : Set unitInterval)
    (apart : ∀ s t, s ∈ S → 0 < t → p s ≠ q t)
    (half : ∀ t : unitInterval, t ∈ S → (t:ℝ) ≤ 1/2 →
      ∀ s : unitInterval, (s:ℝ) = 2*t → s ∈ S) : InjOn (p.trans q) S := by
  intro a ha b hb e
  rw [Path.trans_apply,Path.trans_apply] at e
  split at e <;> split at e
  · have eq := congrArg Subtype.val (ip e)
    apply Subtype.ext
    dsimp at eq;linarith
  · rename_i a' b'
    exact False.elim (apart _ _ (half a ha a' _ rfl) (by change (0:ℝ) < 2*b-1;linarith) e)
  · rename_i a' b'
    exact False.elim (apart _ _ (half b hb b' _ rfl) (by change (0:ℝ) < 2*a-1;linarith) e.symm)
  have eq := congrArg Subtype.val (iq e)
  apply Subtype.ext
  dsimp at eq;linarith

def Inside (V : Set ℂ) (p : Path x y) := ∀ t, (p t).val ∈ V
variable {V : Set ℂ}

lemma Inside.join {p : Path x y} {q : Path y z} (a : Inside V p) (b : Inside V q) :
    Inside V (p.trans q) := by
  intro t
  rw [Path.trans_apply]
  split
  · exact a _
  exact b _

lemma straight (c : Convex ℝ V) (sub : V ⊆ U)
    {p q : Path x y} (a : Inside V p) (b : Inside V q) : p.Homotopic q := by
  refine ⟨{ toFun := fun t => ⟨(1-t.1.val) • (p t.2).val + t.1.val • (q t.2).val,
              sub (c (a _) (b _) (sub_nonneg.mpr t.1.property.2) t.1.property.1 (by ring))⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun t => by simp
            map_one_left := fun t => by simp
            prop' := ?_ }⟩
  intro t s hs
  change s = 0 ∨ s = 1 at hs
  rcases hs with rfl|rfl <;> apply Subtype.ext <;> simp <;> ring

def chord (c : Convex ℝ V) (sub : V ⊆ U) (a : x.val ∈ V) (b : y.val ∈ V) :
    Path x y where
  toFun t := ⟨(1-t.val) • x.val + t.val • y.val,
    sub (c a b (sub_nonneg.mpr t.property.2) t.property.1 (by ring))⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

lemma chordInside (c : Convex ℝ V) (sub : V ⊆ U) (a : x.val ∈ V) (b : y.val ∈ V) :
    Inside V (chord c sub a b) :=
  fun t => c a b (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

lemma chordArc (c : Convex ℝ V) (sub : V ⊆ U) (a : x.val ∈ V) (b : y.val ∈ V)
    (ne : x ≠ y) : Regular (chord c sub a b) ∧ Injective (chord c sub a b) := by
  have distinct : y.val ≠ x.val := fun e => ne (Subtype.ext e.symm)
  have formula (t : unitInterval) : (chord c sub a b t).val =
      t.val • (y.val-x.val) + x.val := by
    change (1-t.val) • x.val + t.val • y.val = _
    rw [sub_smul,one_smul,smul_sub]
    abel
  constructor
  · let f (t : ℝ) := t • (y.val-x.val) + x.val
    have line : Pieces f 0 1 := by
      refine .arc zero_lt_one (fun _ => y.val-x.val) continuousOn_const
        (fun _ _ => sub_ne_zero.mpr distinct) ?_
      intro t _
      simpa [f] using ((hasDerivAt_id' t).smul_const (y.val-x.val)).add_const x.val
    apply BoundaryLoops.congrPieces line
    intro t m
    rw [curve,Path.extend_apply _ m]
    exact formula _
  intro s t h
  have e := congrArg Subtype.val h
  rw [formula,formula] at e
  apply Subtype.ext
  exact smul_left_injective ℝ (sub_ne_zero.mpr distinct) (add_right_cancel e)

variable {p : Path x y} {a b u : unitInterval}
/-- The path has a representative in V, up to a homotopy in U
relative to its endpoints. -/
def Across (V : Set ℂ) (p : Path x y) := ∃ q : Path x y, Inside V q ∧ p.Homotopic q

lemma Across.reverse (h : Across V (p.subpath a b)) : Across V (p.subpath b a) := by
  obtain ⟨q,m,e⟩ := h
  exact ⟨q.symm,(fun t => m (unitInterval.symm t)),by rw [← Path.symm_subpath];exact e.symm₂⟩

lemma Across.combine (h : Across V (p.subpath a b)) (g : Across V (p.subpath b u)) :
    Across V (p.subpath a u) := by
  obtain ⟨q,m,e⟩ := h
  obtain ⟨r,n,f⟩ := g
  have eq : ((p.subpath a b).trans (p.subpath b u)).Homotopic (p.subpath a u) :=
    ⟨Path.Homotopy.subpathTransSubpath p a b u⟩
  exact ⟨_,m.join n,eq.symm.trans (e.hcomp f)⟩

lemma interiorTime {s : unitInterval} (h : a < b) (m : 0 < s) (n : s < 1) :
    Icc.convexComb a b s ∈ Ioo a b := by
  have pos : 0 < (s:ℝ) := m
  have small : (s:ℝ) < 1 := n
  have order : (a:ℝ) < b := h
  change (a:ℝ) < (Icc.convexComb a b s).val ∧ (Icc.convexComb a b s).val < b
  rw [Icc.coe_convexComb]
  constructor <;> nlinarith

/-- On an excursion with no intermediate contact with V, the return
chord closes the arc to a simple regular loop. Contract it in U. -/
lemma excursion (test : Test U) (c : Convex ℝ V) (sub : V ⊆ U)
    (r : Regular p) (inj : Injective p)
    (aIn : (p a).val ∈ V) (bIn : (p b).val ∈ V) (h : a < b)
    (gap : ∀ t ∈ Ioo a b, (p t).val ∉ V) : Across V (p.subpath a b) := by
  let q := chord c sub bIn aIn
  have inside : Inside V q := chordInside c sub bIn aIn
  obtain ⟨regular,one⟩ := chordArc c sub bIn aIn (inj.ne h.ne')
  have simple : InjOn ((p.subpath a b).trans q) (Ioc 0 1) := by
    apply joins (injectivePart inj h) one
    · intro s t m pos eq
      rcases m.2.eq_or_lt with last|before
      · subst s
        rw [Path.target] at eq
        exact pos.ne (one (q.source.trans eq))
      have hit : ((p.subpath a b) s).val ∈ V := by rw [eq];exact inside _
      exact gap _ (interiorTime h m.1 before) hit
    intro t m _ s eq
    have positive : (0:ℝ) < t := m.1
    exact ⟨show (0:ℝ) < s by linarith,s.property.2⟩
  have loop := test _ _ ((r.part h).join regular) simple
  refine ⟨q.symm,fun t => inside (unitInterval.symm t),?_⟩
  apply (Path.Homotopic.trans_refl _).symm.trans
  apply ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_symm q).symm).trans
  apply (Path.Homotopic.trans_assoc _ _ _).symm.trans
  exact (loop.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans _)

lemma short (p : Path x y) (t : unitInterval) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ s in 𝓝 t, Inside (ball (p t).val δ) (p.subpath t s) := by
  have cont : Continuous (fun s => (p s).val) := by fun_prop
  obtain ⟨ε,h,fit⟩ := Metric.mem_nhds_iff.mp
    (cont.continuousAt.preimage_mem_nhds (ball_mem_nhds (p t).val pos))
  filter_upwards [ball_mem_nhds t h] with s m
  intro u
  apply fit
  change dist ((Icc.convexComb t s u).val) t.val < ε
  have near : dist s.val t.val < ε := m
  rw [Real.dist_eq,abs_lt] at near
  rw [Real.dist_eq,abs_lt,Icc.coe_convexComb]
  constructor <;> nlinarith [u.property.1,u.property.2]

/-- Nearby contacts can be joined along the arc or the chord inside
a common convex neighborhood in U. -/
lemma smallContact (o : IsOpen U) (c : Convex ℝ V) (sub : V ⊆ U)
    (hit : (p a).val ∈ V) :
    ∀ᶠ b in 𝓝 a, (p b).val ∈ V → Across V (p.subpath a b) := by
  obtain ⟨δ,pos,inside⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (p a).property)
  filter_upwards [short p a pos] with b near
  intro m
  have right : (p b).val ∈ ball (p a).val δ := by simpa using near 1
  refine ⟨_,chordInside c sub hit m,straight (convex_ball _ _) inside near ?_⟩
  intro t
  exact convex_ball _ _ (mem_ball_self pos) right (sub_nonneg.mpr t.property.2)
    t.property.1 (by ring)

/-- Agreement on the closed set of contact times propagates by small
steps and across every complementary interval. No finiteness of the
number of excursions is needed. -/
lemma contacts {K S : Set unitInterval} (closed : IsClosed K) (first : a ∈ K) (last : b ∈ K)
    (order : a ≤ b) (initial : a ∈ S)
    (step : ∀ t ∈ K, ∀ᶠ u in 𝓝 t, u ∈ K → (t ∈ S ↔ u ∈ S))
    (gap : ∀ t ∈ K, ∀ u ∈ K, t < u → (∀ s ∈ Ioo t u, s ∉ K) → t ∈ S → u ∈ S) :
    b ∈ S := by
  have left : IsClosed (K ∩ S) := by
    refine isClosed_iff_frequently.mpr fun t freq => ?_
    have hit := isClosed_iff_frequently.mp closed t (freq.mono fun _ h => h.1)
    obtain ⟨u,⟨m,n⟩,i⟩ := (freq.and_eventually (step t hit)).exists
    exact ⟨hit,(i m).mpr n⟩
  have right : IsClosed (K \ S) := by
    refine isClosed_iff_frequently.mpr fun t freq => ?_
    have hit := isClosed_iff_frequently.mp closed t (freq.mono fun _ h => h.1)
    obtain ⟨u,⟨m,n⟩,i⟩ := (freq.and_eventually (step t hit)).exists
    exact ⟨hit,fun h => n ((i m).mp h)⟩
  by_contra bad
  obtain ⟨t,⟨⟨m,h⟩,l⟩,maximal⟩ := (left.inter (isClosed_Iic (a := b))).isCompact.exists_isGreatest
    ⟨a,⟨first,initial⟩,order⟩
  obtain ⟨u,⟨⟨j,n⟩,k⟩,minimal⟩ := (right.inter (isClosed_Ici (a := t))).isCompact.exists_isLeast
    ⟨b,⟨last,bad⟩,l⟩
  have lt : t < u := lt_of_le_of_ne k (fun eq => n (eq ▸ h))
  refine n (gap t m u j lt ?_ h)
  intro s between member
  by_cases yes : s ∈ S
  · exact between.1.not_ge (maximal ⟨⟨member,yes⟩,between.2.le.trans (minimal ⟨⟨last,bad⟩,l⟩)⟩)
  exact between.2.not_ge (minimal ⟨⟨member,yes⟩,between.1.le⟩)

end SimpleLoops
end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
