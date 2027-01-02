import Kinsey.TopologyOfSurfaces.Chapter04.RimCircuits
import Kinsey.TopologyOfSurfaces.Chapter04.RimCharts
import Kinsey.TopologyOfSurfaces.Chapter10.HalfBall
import Mathlib.Data.Fintype.Powerset

/-!
Figure 4.60: the triangles with an edge or a vertex on one piece of the boundary, drawn as a ring in
the plane whose inner circle is that piece.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Function Topology Chapter04 Chapter04.Rings
noncomputable section

/-- A plane ring, `1 ≤ ‖z‖ ≤ 2`, made of the triangles of `T` that touch one piece of the boundary.
The inner circle is the boundary. Outer vertices may have to be identified in the surface, and the
map records this. -/
structure RimRing {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X) where
  count : ℕ
  tile : Fin count → I
  once : Injective tile
  place : ∀ n, Face (T.labels (tile n)) → Region (Icc 1 2)
  embedded : ∀ n, IsEmbedding (place n)
  fills : ∀ z, ∃ n p, place n p = z
  apart : ∀ n m p q, place n p = place m q → weight p = weight q
  next : ∀ n, ∃ m, m.val = (n.val+1) % count ∧ ∃ a b, a ≠ b ∧ a ∈ T.labels (tile n) ∧
    b ∈ T.labels (tile n) ∧ a ∈ T.labels (tile m) ∧ b ∈ T.labels (tile m) ∧
    ∀ p q, weight p = weight q → (∀ u, u ≠ a → u ≠ b → weight p u = 0) → place n p = place m q
  map : C(Region (Icc 1 2),X)
  lay : ∀ n p, map (place n p) = T.chart (tile n) p
  rim : ∀ z, BoundaryPoint 1 (map z) ↔ ‖z.1‖ = 1
  circle : InjOn map {z | ‖z.1‖ = 1}
  touch : ∀ n, ∃ p, ‖(place n p).1‖ = 1
  all : ∀ i z, ‖z.1‖ = 1 → map z ∈ Chapter04.tile T i → i ∈ range tile

open scoped Classical

section belt
variable {I V X : Type*} [TopologicalSpace X] {T : Triangulation I V X} (B : Belt T.labels)

private def sheet : C(Σ n : Fin B.N, Face (T.labels (B.t n)),Region (Icc 1 2)) :=
  ⟨fun x => B.place T.three x.1 x.2,continuous_sigma fun n => B.place_cont T.three n⟩

private lemma sheet_quot : IsQuotientMap (sheet B) := by
  refine IsQuotientMap.of_surjective_continuous (fun z => ?_) (sheet B).continuous
  obtain ⟨n,hn,p,e⟩ := B.place_onto T.three z
  exact ⟨⟨⟨n,hn⟩,p⟩,e⟩

private def charts : C(Σ n : Fin B.N, Face (T.labels (B.t n)),X) :=
  ⟨fun x => T.chart _ x.2,continuous_sigma fun _ => T.continuous _⟩

private lemma charts_factor : FactorsThrough (charts B) (sheet B) := by
  rintro ⟨n,p⟩ ⟨m,q⟩ e
  exact (T.fibers _ _ _ _).mpr (B.place_same T.three n.2 m.2 p q e)

private def spreadMap : C(Region (Icc 1 2),X) := (sheet_quot B).lift (charts B) (charts_factor B)

private lemma spread_place {n : ℕ} (hn : n < B.N) (p : Face (T.labels (B.t n))) :
    spreadMap B (B.place T.three n p) = T.chart _ p :=
  congrArg (fun f : C(Σ n : Fin B.N, Face (T.labels (B.t n)),X) => f ⟨⟨n,hn⟩,p⟩)
    ((sheet_quot B).lift_comp (charts B) (charts_factor B))

/-- The inner vertex number `c` lies at the angle `c`. -/
private lemma inner_form {n : ℕ} (hn : n < B.N) (p : Face (T.labels (B.t n))) (h : B.high n p = 0) :
    (∃ c ≤ B.N, weight p = Belt.one (B.v c) ∧ B.turn n p = B.i c/B.i B.N) ∨
    (B.i (n+1) ≠ B.i n ∧ 0 < weight p (B.v n) ∧ 0 < weight p (B.v (n+1))) := by
  obtain ⟨r,hr,a,b⟩ := B.split T.three n p
  rw [h] at a b
  have s0 (m) : B.side m 0 = Belt.one (B.v m) := by funext u; rw [Belt.side]; ring
  have c0 (m) : B.cut m 0 = B.i m/B.i B.N := by rw [Belt.cut]; ring
  have at_n (e : B.i (n+1) = B.i n ∨ r = 0) :
      ∃ c ≤ B.N, weight p = Belt.one (B.v c) ∧ B.turn n p = B.i c/B.i B.N := by
    refine ⟨n,hn.le,?_⟩
    rcases e with e | rfl
    · have v : B.v (n+1) = B.v n := by rcases B.step n with q | q; exacts [by omega,q.2.2.1]
      constructor
      · rw [a]; funext u; rw [Belt.between,s0,s0,v]; ring
      · rw [b,c0,c0,e]; ring
    · constructor
      · rw [a]; funext u; rw [Belt.between,s0]; ring
      · rw [b,c0]; ring
  by_cases e : B.i (n+1) = B.i n
  · exact .inl (at_n (.inl e))
  rcases hr.1.eq_or_lt with r0 | r0
  · exact .inl (at_n (.inr r0.symm))
  rcases hr.2.eq_or_lt with r1 | r1
  · refine .inl ⟨n+1,hn,?_,?_⟩
    · rw [a,r1]; funext u; rw [Belt.between,← s0]; ring
    · rw [b,r1,← c0]; ring
  · have q := (B.step n).resolve_right (fun q => e q.1)
    obtain ⟨vv,_,_⟩ := Belt.apart_three (q.2.2.2 ▸ T.three (B.t n))
    refine .inr ⟨e,?_,?_⟩
    · rw [a,Belt.between,s0,s0,Belt.one,Belt.one,if_pos rfl,if_neg vv.symm]; linarith
    · rw [a,Belt.between,s0,s0,Belt.one,Belt.one,if_pos rfl,if_neg vv]; linarith

/-- A point on the side between two tiles has the same place in both. -/
private lemma place_side {n : ℕ} (hn : n < B.N) {m : ℕ} (hm : m = (n+1) % B.N)
    (p : Face (T.labels (B.t n))) (q : Face (T.labels (B.t m))) (e : weight p = weight q)
    (off : ∀ u, u ≠ B.v (n+1) → u ≠ B.w (n+1) → weight p u = 0) :
    B.place T.three n p = B.place T.three m q := by
  have N0 : 0 < B.N := by omega
  have mem (k) : B.v k ∈ T.labels (B.t k) ∧ B.w k ∈ T.labels (B.t k) ∧
      B.v (k+1) ∈ T.labels (B.t k) ∧ B.w (k+1) ∈ T.labels (B.t k) ∧ B.v k ≠ B.w k ∧
      B.v (k+1) ≠ B.w (k+1) := by
    rcases B.step k with ⟨_,_,c,h⟩ | ⟨_,_,c,h⟩
    · have := Belt.apart_three (h ▸ T.three (B.t k))
      rw [h,c]; simp [this.2.1,this.2.2]
    · have := Belt.apart_three (h ▸ T.three (B.t k))
      rw [h,c]; simp [this.1,this.2.1]
  have ne := (mem n).2.2.2.2.2
  have tot : weight p (B.v (n+1)) + weight p (B.w (n+1)) = 1 := by
    rw [← Belt.weight_total p,← Finset.sum_pair ne]
    refine Finset.sum_subset ?_ fun u _ h => ?_
    · simp [Finset.insert_subset_iff,(mem n).2.2.1,(mem n).2.2.2.1]
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      exact off u h.1 h.2
  set s := weight p (B.w (n+1)) with hs
  have form : weight p = B.side (n+1) s := by
    funext u
    rw [Belt.side,Belt.one,Belt.one]
    by_cases a : B.v (n+1) = u
    · subst a; rw [if_pos rfl,if_neg ne.symm]; linarith
    by_cases b : B.w (n+1) = u
    · subst b; rw [if_neg ne,if_pos rfl]; linarith
    rw [if_neg a,if_neg b,off u (Ne.symm a) (Ne.symm b)]; ring
  have fp : weight p = B.between n s 1 := by
    rw [form]; funext u; rw [Belt.between]; ring
  have hp := B.high_between T.three n fp
  have tp := B.turn_between T.three n fp
  refine Subtype.ext ?_
  change Belt.polar _ _ = Belt.polar _ _
  rcases (show n+1 ≤ B.N from hn).lt_or_eq with lt | eq
  · rw [Nat.mod_eq_of_lt lt] at hm
    subst hm
    have fq : weight q = B.between (n+1) s 0 := by
      rw [← e,form]; funext u; rw [Belt.between]; ring
    rw [hp,tp,B.high_between T.three _ fq,B.turn_between T.three _ fq]
    congr 1; ring
  · rw [eq,Nat.mod_self] at hm
    subst hm
    have fq : weight q = B.between 0 s 0 := by
      rw [← e,form,eq,B.side_end]; funext u; rw [Belt.between]; ring
    rw [hp,tp,B.high_between T.three _ fq,B.turn_between T.three _ fq,eq,B.cut_end,B.cut_zero]
    have := Belt.polar_whole s 0 1
    rw [← (show ((0:ℝ)+((1:ℤ):ℝ)) = (1-1)*B.cut n s+1*1 by push_cast; ring),this]
    congr 1; ring

/-- What the belt must satisfy to be drawn around a piece of the boundary. -/
structure Around : Prop where
  once : ∀ n < B.N, ∀ m < B.N, B.t n = B.t m → n = m
  vertex : ∀ n m, n ≤ m → m ≤ B.N → B.v n = B.v m →
    B.i n = B.i m ∨ B.i n = 0 ∧ B.i m = B.i B.N
  edge : ∀ n, B.i (n+1) ≠ B.i n → BoundaryEdge T.labels {B.v n,B.v (n+1)}
  inner : ∀ n, rimVertex T.labels (B.v n)
  outer : ∀ n, ¬ rimVertex T.labels (B.w n)
  all : ∀ n, ∀ j, B.v n ∈ T.labels j → ∃ m < B.N, j = B.t m

private lemma tile_members (n : ℕ) : B.v n ∈ T.labels (B.t n) ∧ B.w n ∈ T.labels (B.t n) ∧
    B.v (n+1) ∈ T.labels (B.t n) ∧ B.w (n+1) ∈ T.labels (B.t n) := by
  rcases B.step n with ⟨_,_,c,h⟩ | ⟨_,_,c,h⟩ <;> rw [h,c] <;> simp

private lemma high_zero (n : ℕ) (p : Face (T.labels (B.t n))) :
    B.high n p = 0 ↔ weight p (B.w n) = 0 ∧ weight p (B.w (n+1)) = 0 := by
  have a := Belt.weight_pos p (B.w n); have b := Belt.weight_pos p (B.w (n+1))
  rcases B.step n with ⟨i,j,c,h⟩ | ⟨i,j,c,h⟩
  · rw [Belt.high,if_neg (by omega),c,and_self_iff]
  · have := (Belt.weight_three h (T.three _) p).1
    rw [Belt.high,if_pos i]
    constructor
    · intro k; constructor <;> linarith
    · rintro ⟨k,l⟩; linarith

variable {B} in
private lemma high_rim (G : Around B) (n : ℕ) (p : Face (T.labels (B.t n))) :
    B.high n p = 0 ↔ OnRim T (T.chart _ p) := by
  rw [high_zero]
  simp only [OnRim,coordinate_chart]
  constructor
  · rintro ⟨a,b⟩
    rcases B.step n with ⟨i,_,c,h⟩ | ⟨i,_,c,h⟩
    · refine ⟨_,G.edge n (by omega),fun u hu => ?_⟩
      by_cases hL : u ∈ T.labels (B.t n)
      · rw [h] at hL
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hL hu
        rcases hL with e | e | e
        exacts [absurd e hu.1,absurd e hu.2,e ▸ a]
      · exact Belt.weight_off p hL
    · obtain ⟨e,he,ve⟩ := G.inner n
      refine ⟨e,he,fun u hu => ?_⟩
      by_cases hL : u ∈ T.labels (B.t n)
      · rw [h] at hL
        simp only [Finset.mem_insert,Finset.mem_singleton] at hL
        rcases hL with q | q | q
        exacts [absurd (q ▸ ve) hu,q ▸ b,q ▸ a]
      · exact Belt.weight_off p hL
  · rintro ⟨e,he,off⟩
    exact ⟨off _ fun h => G.outer n ⟨e,he,h⟩,off _ fun h => G.outer (n+1) ⟨e,he,h⟩⟩

private lemma norm_high (n : ℕ) (p : Face (T.labels (B.t n))) :
    ‖(B.place T.three n p).1‖ = 1 ↔ B.high n p = 0 := by
  rw [B.place_norm]; constructor <;> intro h <;> linarith

private lemma one_eq {a b : V} (h : Belt.one a = Belt.one b) : a = b := by
  have := congrFun h b
  rw [Belt.one,Belt.one,if_pos rfl] at this
  by_contra q
  rw [if_neg q] at this; norm_num at this

variable {B} in
private lemma circle_once (G : Around B) : InjOn (spreadMap B) {z | ‖z.1‖ = 1} := by
  intro z hz z' hz' same
  obtain ⟨n,hn,p,rfl⟩ := B.place_onto T.three z
  obtain ⟨m,hm,q,rfl⟩ := B.place_onto T.three z'
  have hp := (norm_high B n p).mp hz
  have hq := (norm_high B m q).mp hz'
  rw [spread_place B hn,spread_place B hm,T.fibers] at same
  have mixed {n c} {f : V → ℝ} (e : f = Belt.one (B.v c)) (i : B.i (n+1) ≠ B.i n)
      (a : 0 < f (B.v n)) (b : 0 < f (B.v (n+1))) : False := by
    rw [e,Belt.one] at a b
    have a' : B.v c = B.v n := by by_contra k; rw [if_neg k] at a; exact lt_irrefl _ a
    have b' : B.v c = B.v (n+1) := by by_contra k; rw [if_neg k] at b; exact lt_irrefl _ b
    have := (G.edge n i).1
    rw [← a',← b'] at this
    simp at this
  rcases inner_form B hn p hp with ⟨c,hc,wc,tc⟩ | ⟨i,a,b⟩ <;>
    rcases inner_form B hm q hq with ⟨c',hc',wc',tc'⟩ | ⟨i',a',b'⟩
  · have vv := one_eq (wc.symm.trans (same.trans wc'))
    refine Subtype.ext ?_
    change Belt.polar _ _ = Belt.polar _ _
    rw [hp,hq,tc,tc']
    have k := B.iN.ne'
    have key {c c'} (le : c ≤ c') (hc' : c' ≤ B.N) (vv : B.v c = B.v c') :
        Belt.polar 0 (B.i c/B.i B.N) = Belt.polar 0 (B.i c'/B.i B.N) := by
      rcases G.vertex c c' le hc' vv with e | ⟨e,e'⟩
      · rw [e]
      · rw [e,e',div_self k]
        have := Belt.polar_whole 0 0 1
        rw [show (1:ℝ) = 0+((1:ℤ):ℝ) by push_cast; ring,this]; simp
    rcases le_total c c' with le | le
    · exact key le hc' vv
    · exact (key le hc vv.symm).symm
  · exact (mixed (same.symm.trans wc) i' a' b').elim
  · exact (mixed (same.trans wc') i a b).elim
  · have sub : ∀ u, 0 < weight q u → u ∈ T.labels (B.t m) := fun u h => by
      by_contra k; exact h.ne' (Belt.weight_off q k)
    have e : B.t n = B.t m := Chapter04.RimSide.edge_once (G.edge n i)
      (by have := tile_members B n; simp [Finset.insert_subset_iff,this.1,this.2.2.1])
      (by simp [Finset.insert_subset_iff,sub _ (same ▸ a),sub _ (same ▸ b)])
    obtain rfl := G.once n hn m hm e
    rw [weight_ext same]

variable {B} in
private lemma spread_all (G : Around B) {i : I} {z : Region (Icc 1 2)} (hz : ‖z.1‖ = 1)
    (h : spreadMap B z ∈ Chapter04.tile T i) : ∃ n < B.N, i = B.t n := by
  obtain ⟨n,hn,p,rfl⟩ := B.place_onto T.three z
  have hp := (norm_high B n p).mp hz
  rw [spread_place B hn] at h
  obtain ⟨q,hq⟩ := h
  rw [T.fibers] at hq
  have up {c} (pos : 0 < weight p (B.v c)) : ∃ n < B.N, i = B.t n := by
    refine G.all c i ?_
    by_contra k
    rw [← hq,Belt.weight_off q k] at pos
    exact lt_irrefl _ pos
  rcases inner_form B hn p hp with ⟨c,_,wc,_⟩ | ⟨_,a,_⟩
  · exact up (c := c) (by rw [wc,Belt.one,if_pos rfl]; norm_num)
  · exact up a

private lemma place_embedding {n : ℕ} (hn : n < B.N) : IsEmbedding (B.place T.three n) :=
  ((B.place_cont T.three n).isClosedEmbedding fun p q e =>
    weight_ext (B.place_same T.three hn hn p q e)).isEmbedding

private lemma touches (n : ℕ) : ∃ p, ‖(B.place T.three n p).1‖ = 1 := by
  have m := tile_members B n
  have pos (u) : 0 ≤ Belt.one (B.v n) u := by unfold Belt.one; split_ifs <;> norm_num
  have tot : ∑ u ∈ T.labels (B.t n), Belt.one (B.v n) u = 1 := by
    simp [Belt.one,Finset.sum_ite_eq,m.1]
  have f : weight (facePoint _ (Belt.one (B.v n)) pos tot) = Belt.one (B.v n) :=
    facePoint_weight pos tot fun u hu => if_neg fun e : B.v n = u => hu (e ▸ m.1)
  refine ⟨facePoint _ _ pos tot,(norm_high B n _).mpr ?_⟩
  have : weight (facePoint _ (Belt.one (B.v n)) pos tot) = B.between n 0 0 := by
    rw [f]; funext u; rw [Belt.between,Belt.side]; ring
  exact B.high_between T.three n this

private lemma inner_connected : IsConnected {z : Region (Icc 1 2) | ‖z.1‖ = 1} := by
  have m (u : Circle) : ‖(u:ℂ)‖ ∈ Icc (1:ℝ) 2 := by rw [Circle.norm_coe]; norm_num
  have c : Continuous fun u : Circle => (⟨u,m u⟩ : Region (Icc 1 2)) := by fun_prop
  have r : range (fun u : Circle => (⟨u,m u⟩ : Region (Icc 1 2))) = {z | ‖z.1‖ = 1} := by
    ext z; constructor
    · rintro ⟨u,rfl⟩; exact Circle.norm_coe u
    · intro h; exact ⟨⟨z.1,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩
  exact r ▸ isConnected_range c

variable {B} in
private lemma edge_inside (G : Around B) {n : ℕ} (hn : n < B.N) {x : X}
    (off : ∀ u, u ∉ ({B.v n,B.v (n+1)} : Finset V) → coordinate T x u = 0) :
    x ∈ spreadMap B '' {z | ‖z.1‖ = 1} := by
  have m := tile_members B n
  have sub : ({B.v n,B.v (n+1)} : Finset V) ⊆ T.labels (B.t n) := by
    simp [Finset.insert_subset_iff,m.1,m.2.2.1]
  obtain ⟨p,rfl⟩ := tile_of_support T (x := x) (i := B.t n) fun u hu => off u fun k => hu (sub k)
  refine ⟨B.place T.three n p,(norm_high B n p).mpr ((high_zero B n p).mpr ?_),spread_place B hn p⟩
  rw [coordinate_chart] at off
  have no (k l) : B.w k ≠ B.v l := fun e => G.outer k (e ▸ G.inner l)
  exact ⟨off _ (by simp [no]),off _ (by simp [no])⟩

variable {B} in
private lemma edge_apart (G : Around B) {e : Finset V} (he : BoundaryEdge T.labels e)
    (ne : ∀ n < B.N, e ≠ {B.v n,B.v (n+1)}) {z : Region (Icc 1 2)} (hz : ‖z.1‖ = 1) :
    ¬ ∀ u, u ∉ e → coordinate T (spreadMap B z) u = 0 := by
  intro off
  obtain ⟨n,hn,p,rfl⟩ := B.place_onto T.three z
  have hp := (norm_high B n p).mp hz
  rw [spread_place B hn,coordinate_chart] at off
  have up {c} (pos : 0 < weight p (B.v c)) : False := by
    have ve : B.v c ∈ e := by by_contra k; exact pos.ne' (off _ k)
    obtain ⟨two,i,hi⟩ := he
    have ei : e ⊆ T.labels i := (hi.symm ▸ rfl : i ∈ edgeStar T.labels e)
    obtain ⟨m,hm,rfl⟩ := G.all c i (ei ve)
    have rims {u} (hu : u ∈ e) : rimVertex T.labels u := ⟨e,⟨two,_,hi⟩,hu⟩
    have sub : e ⊆ {B.v m,B.v (m+1)} := by
      intro u hu
      have a := ei hu
      have o (k) : u ≠ B.w k := fun q => G.outer k (q ▸ rims hu)
      rcases B.step m with ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ <;> rw [h] at a <;>
        simp only [Finset.mem_insert,Finset.mem_singleton] at a ⊢ <;>
        rcases a with a | a | a <;> first | exact .inl a | exact .inr a | exact absurd a (o _)
    exact ne m hm (Finset.eq_of_subset_of_card_le sub (by
      rw [two]; exact Finset.card_le_two))
  rcases inner_form B hn p hp with ⟨c,_,wc,_⟩ | ⟨_,a,_⟩
  · exact up (c := c) (by rw [wc,Belt.one,if_pos rfl]; norm_num)
  · exact up a

variable {B} in
/-- The inner circle covers a whole piece of the boundary. -/
private lemma circle_piece [Finite V] (G : Around B) {x : X}
    (hx : x ∈ spreadMap B '' {z | ‖z.1‖ = 1}) :
    spreadMap B '' {z | ‖z.1‖ = 1} = connectedComponentIn {y | OnRim T y} x := by
  haveI := hausdorff T
  set C := spreadMap B '' {z | ‖z.1‖ = 1}
  have inner : IsCompact {z : Region (Icc 1 2) | ‖z.1‖ = 1} := by
    refine isCompact_iff_isCompact_univ.mpr ?_
    have m (u : Circle) : ‖(u:ℂ)‖ ∈ Icc (1:ℝ) 2 := by rw [Circle.norm_coe]; norm_num
    have c : Continuous fun u : Circle => (⟨u,m u⟩ : Region (Icc 1 2)) := by fun_prop
    have r : range (fun u : Circle => (⟨u,m u⟩ : Region (Icc 1 2))) = {z | ‖z.1‖ = 1} := by
      ext z; constructor
      · rintro ⟨u,rfl⟩; exact Circle.norm_coe u
      · intro h; exact ⟨⟨z.1,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩
    exact isCompact_iff_isCompact_univ.mp (r ▸ isCompact_range c)
  have cc : IsClosed C := (inner.image (spreadMap B).continuous).isClosed
  have sub : C ⊆ {y | OnRim T y} := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn,p,rfl⟩ := B.place_onto T.three z
    change OnRim T _
    rw [spread_place B hn]
    exact (high_rim G n p).mp ((norm_high B n p).mp hz)
  refine Subset.antisymm ((inner_connected.image _ (spreadMap B).continuous.continuousOn).isPreconnected
    |>.subset_connectedComponentIn hx sub) ?_
  let R := {e : Finset V | BoundaryEdge T.labels e ∧ ∀ n < B.N, e ≠ {B.v n,B.v (n+1)}}
  let Q := ⋃ e ∈ R, {y : X | ∀ u, u ∉ e → coordinate T y u = 0}
  haveI := Fintype.ofFinite V
  have qc : IsClosed Q := by
    refine (toFinite R).isClosed_biUnion fun e _ => ?_
    have : {y : X | ∀ u, u ∉ e → coordinate T y u = 0} = ⋂ (u) (_ : u ∉ e), {y | coordinate T y u = 0} := by
      ext; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq (coordinate_cont T u) continuous_const
  have cover : {y | OnRim T y} ⊆ C ∪ Q := by
    rintro y ⟨e,he,off⟩
    by_cases h : ∃ n < B.N, e = {B.v n,B.v (n+1)}
    · obtain ⟨n,hn,rfl⟩ := h
      exact .inl (edge_inside G hn off)
    · push Not at h
      exact .inr (mem_iUnion₂.mpr ⟨e,⟨he,h⟩,off⟩)
  have apart : Disjoint C Q := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ h
    obtain ⟨e,he,off⟩ := mem_iUnion₂.mp h
    exact edge_apart G he.1 he.2 hz off
  have conn : IsPreconnected (connectedComponentIn {y | OnRim T y} x) := isPreconnected_connectedComponentIn
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp conn C Q cc qc
    ((connectedComponentIn_subset _ _).trans cover) (by rw [apart.inter_eq,inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (sub hx))) (disjoint_left.mp apart hx)

private def ring [Finite V] (G : Around B) (rims : ∀ y, BoundaryPoint 1 y ↔ OnRim T y) : RimRing T where
  count := B.N
  tile n := B.t n
  once n m h := Fin.ext (G.once n n.2 m m.2 h)
  place n := B.place T.three n
  embedded n := place_embedding B n.2
  fills z := by
    obtain ⟨n,hn,p,e⟩ := B.place_onto T.three z
    exact ⟨⟨n,hn⟩,p,e⟩
  apart n m p q e := B.place_same T.three n.2 m.2 p q e
  next n := by
    have N0 : 0 < B.N := by have := n.2; omega
    refine ⟨⟨(n+1)%B.N,Nat.mod_lt _ N0⟩,rfl,B.v (n+1),B.w (n+1),
      fun e => G.outer (n+1) (e ▸ G.inner _),(tile_members B n).2.2.1,(tile_members B n).2.2.2,?_,?_,
      fun p q e off => place_side B n.2 rfl p q e off⟩
    all_goals
      dsimp only
      rcases (show n.1+1 ≤ B.N from n.2).lt_or_eq with lt | eq
      · rw [Nat.mod_eq_of_lt lt]; first | exact (tile_members B _).1 | exact (tile_members B _).2.1
      · rw [eq,Nat.mod_self]
        first | (rw [B.endv]; exact (tile_members B _).1) | (rw [B.endw]; exact (tile_members B _).2.1)
  map := spreadMap B
  lay n p := spread_place B n.2 p
  rim z := by
    obtain ⟨n,hn,p,rfl⟩ := B.place_onto T.three z
    rw [rims,spread_place B hn,norm_high]
    exact (high_rim G n p).symm
  circle := circle_once G
  touch n := touches B n
  all i z hz h := by
    obtain ⟨n,hn,e⟩ := spread_all G hz h
    exact ⟨⟨n,hn⟩,e.symm⟩

end belt

section walk
variable {I V : Type*} [Finite V] {X : Type} [TopologicalSpace X] {T : Triangulation I V X}
  (edges : ∀ e : Finset V, e.card = 2 → (edgeStar T.labels e).Nonempty →
    BoundaryEdge T.labels e ∨ ∃ i j, i ≠ j ∧ edgeStar T.labels e = {i,j})
  (stars : ∀ v, (incident T.labels v).Nonempty → cyclicStar T.labels v ∨ openStar T.labels v)
  (chord : noChord T.labels) (d : RimSide T.labels)

include stars chord in
private lemma around [Finite I] (first : d.along T.three edges 0)
    (some : d.outs T.three edges (d.length T.three edges) ≠ 0) :
    Around (d.belt T.three edges first some) where
  once n hn m hm h := d.walk_once T.three edges hn hm (d.walk_tile T.three edges h)
  vertex n m le hm h := d.rim_positions T.three edges stars chord le hm h
  edge n h := by
    refine d.passed_edge T.three edges chord ?_
    by_contra a
    refine h ?_
    change d.ins T.three edges (n+1) = d.ins T.three edges n
    rw [RimSide.ins,Nat.count_succ,if_neg a]; rfl
  inner n := (d.walk T.three edges n).hv
  outer n := (d.walk T.three edges n).hw
  all n j h := by
    obtain ⟨m,hm⟩ := d.seen_rim T.three edges stars chord h
    refine ⟨m % d.length T.three edges,Nat.mod_lt _ (d.length_pos T.three edges),hm.trans ?_⟩
    exact congrArg RimSide.t (iterate_mod_minimalPeriod_eq (f := RimSide.move T.three edges)).symm

omit [Finite V] in
/-- Triangles that share no vertex with the others form a union of components. -/
private lemma tiles_clopen [Finite I] {K : Set I}
    (h : ∀ i ∈ K, ∀ j u, u ∈ T.labels i → u ∈ T.labels j → j ∈ K) :
    IsClopen (⋃ i ∈ K, Chapter04.tile T i) := by
  haveI := hausdorff T
  have cl (J : Set I) : IsClosed (⋃ i ∈ J, Chapter04.tile T i) :=
    (toFinite J).isClosed_biUnion fun i _ => (tile_compact T i).isClosed
  refine ⟨cl K,?_⟩
  have : (⋃ i ∈ K, Chapter04.tile T i) = (⋃ i ∈ Kᶜ, Chapter04.tile T i)ᶜ := by
    ext x
    simp only [mem_iUnion,mem_compl_iff,exists_prop,not_exists,not_and]
    constructor
    · rintro ⟨i,hi,a⟩ j hj b
      obtain ⟨u,ui,uj⟩ := (tile_inter T i j).mp ⟨x,a,b⟩
      exact hj (h i hi j u ui uj)
    · intro no
      obtain ⟨i,p,e⟩ := covered T x
      by_cases hi : i ∈ K
      · exact ⟨i,hi,p,e⟩
      · exact absurd ⟨p,e⟩ (no i hi)
  rw [this]
  exact (cl _).isOpen_compl

omit [Finite V] in
/-- A triangle is a disc. -/
private lemma tile_disc (i : I) : Nonempty (↥(Chapter04.tile T i) ≃ₜ Chapter01.Disc) := by
  haveI := hausdorff T
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := Finset.card_eq_three.mp (T.three i)
  let f : Face (T.labels i) → ℂ := fun p => ⟨weight p a,weight p b⟩
  have fc : Continuous f := by
    have : f = fun p => Complex.equivRealProdCLM.symm (weight p a,weight p b) := by
      funext p; exact Complex.ext (by simp [f]) (by simp [f])
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Chapter04.weight_cont a).prodMk (Chapter04.weight_cont b))
  have fi : Injective f := fun p q e => by
    have e1 : weight p a = weight q a := congrArg Complex.re e
    have e2 : weight p b = weight q b := congrArg Complex.im e
    obtain ⟨s,l⟩ := Belt.weight_three h (T.three i) p
    obtain ⟨s',l'⟩ := Belt.weight_three h (T.three i) q
    have e3 : weight p c = weight q c := by linarith
    exact weight_ext (funext fun u => by rw [l,l',e1,e2,e3])
  let S : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re+z.im ≤ 1}
  have fr : range f = S := by
    ext z; constructor
    · rintro ⟨p,rfl⟩
      have := (Belt.weight_three h (T.three i) p).1
      exact ⟨Belt.weight_pos p a,Belt.weight_pos p b,by
        change weight p a + weight p b ≤ 1; linarith [Belt.weight_pos p c]⟩
    · rintro ⟨z1,z2,z3⟩
      let g : V → ℝ := fun u => z.re * Belt.one a u + z.im * Belt.one b u + (1-z.re-z.im) * Belt.one c u
      have o (x u : V) : 0 ≤ Belt.one x u := by unfold Belt.one; split_ifs <;> norm_num
      have pos (u) : 0 ≤ g u := by
        have := mul_nonneg z1 (o a u); have := mul_nonneg z2 (o b u)
        have := mul_nonneg (by linarith : 0 ≤ 1-z.re-z.im) (o c u)
        change 0 ≤ _ + _ + _; linarith
      have tot : ∑ u ∈ T.labels i, g u = 1 := by
        rw [h,Belt.sum_three (h ▸ T.three i)]
        simp [g,Belt.one,ab,ac,bc,ab.symm,ac.symm,bc.symm]
      have off (u) (hu : u ∉ T.labels i) : g u = 0 := by
        rw [h] at hu
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu
        simp [g,Belt.one,Ne.symm hu.1,Ne.symm hu.2.1,Ne.symm hu.2.2]
      refine ⟨facePoint _ g pos tot,Complex.ext ?_ ?_⟩
      · change weight _ a = _
        rw [facePoint_weight pos tot off]; simp [g,Belt.one,ab.symm,ac.symm]
      · change weight _ b = _
        rw [facePoint_weight pos tot off]; simp [g,Belt.one,ab,bc.symm]
  have sc : IsClosed S := fr ▸ (isCompact_range fc).isClosed
  have sb : Bornology.IsBounded S := fr ▸ (isCompact_range fc).isBounded
  have sv : Convex ℝ S := by
    intro x hx y hy s t hs ht st
    obtain ⟨x1,x2,x3⟩ := hx; obtain ⟨y1,y2,y3⟩ := hy
    refine ⟨?_,?_,?_⟩ <;> simp only [Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    · positivity
    · positivity
    · nlinarith
  have si : (interior S).Nonempty := by
    refine ⟨⟨1/4,1/4⟩,mem_interior.mpr ⟨{z | 0 < z.re ∧ 0 < z.im ∧ z.re+z.im < 1},?_,?_,?_⟩⟩
    · rintro z ⟨a,b,c⟩; exact ⟨a.le,b.le,c.le⟩
    · exact (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
    · exact ⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨g⟩ := (Chapter01.figure_1_1_boundaries sv si sb).2
  have fe := (fc.isClosedEmbedding fi).isEmbedding.toHomeomorph
  have ti : Injective (T.chart i) := fun p q e => weight_ext ((T.fibers _ _ _ _).mp e)
  have te := ((T.continuous i).isClosedEmbedding ti).isEmbedding.toHomeomorph
  exact ⟨te.symm.trans (fe.trans ((Homeomorph.setCongr (fr.trans sc.closure_eq.symm)).trans g))⟩

end walk

/-- Figure 4.60. The triangles with an edge or a vertex on a given piece of the boundary form a ring
around it. The exceptions are pieces that bound a disc with at most one vertex off its rim: then the
disc is a whole component of the surface, and its triangles leave no hole for the outer circle. -/
theorem figure_4_60 {I V : Type*} {X : Type} [DecidableEq V] [Finite V] [TopologicalSpace X]
    (T : Triangulation I V X) (h : definition_4_16 T) {x : X} (hx : BoundaryPoint 1 x) :
    (∃ R : RimRing T, R.map '' {z | ‖z.1‖ = 1} = connectedComponentIn {y | BoundaryPoint 1 y} x) ∨
    ∃ K : Set I, x ∈ ⋃ i ∈ K, Chapter04.tile T i ∧ IsClopen (⋃ i ∈ K, Chapter04.tile T i) ∧
      Nonempty (↥(⋃ i ∈ K, Chapter04.tile T i) ≃ₜ Chapter01.Disc) ∧
      ∃ w, ∀ i ∈ K, ∀ u ∈ T.labels i, u = w ∨ rimVertex T.labels u := by
  obtain rfl : ‹DecidableEq V› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨edges,stars,chord⟩ := h
  haveI := Fintype.ofFinite V
  haveI : Finite I := Finite.of_injective _ T.unique
  have rims (y : X) : BoundaryPoint 1 y ↔ OnRim T y := by
    rcases rim_chart T edges stars y with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨fun _ => a,fun _ => b⟩
    · exact ⟨fun k => absurd b (Chapter10.boundary_not_round k),fun k => absurd k a⟩
  obtain ⟨e,he,off⟩ := (rims x).mp hx
  obtain ⟨two,i,hi⟩ := id he
  have ei : e ⊆ T.labels i := (hi.symm ▸ rfl : i ∈ edgeStar T.labels e)
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp two
  have ha : a ∈ T.labels i := ei (by simp)
  have hb : b ∈ T.labels i := ei (by simp)
  have ra : rimVertex T.labels a := ⟨_,he,by simp⟩
  have rb : rimVertex T.labels b := ⟨_,he,by simp⟩
  have xi : x ∈ Chapter04.tile T i := tile_of_support T fun u hu => off u fun k => hu (ei k)
  by_cases full : ∀ u ∈ T.labels i, rimVertex T.labels u
  · refine .inr ⟨{i},by simpa using xi,tiles_clopen ?_,?_,a,fun j hj u hu => .inr (full u (hj ▸ hu))⟩
    · intro i' hi' j u ui uj
      obtain rfl : i' = i := hi'
      refine RimSide.star_all (S := {i'}) (stars u ⟨i',ui⟩) rfl ui ?_ uj
      intro l hl _ k uk adj
      obtain rfl : l = i' := hl
      have sub : T.labels l ∩ T.labels k ⊆ T.labels l := Finset.inter_subset_left
      have edge := chord (T.labels l ∩ T.labels k) adj ⟨l,sub⟩ fun v hv => full v (sub hv)
      exact (RimSide.edge_once edge sub Finset.inter_subset_right).symm
    · obtain ⟨f⟩ := tile_disc (T := T) i
      exact ⟨(Homeomorph.setCongr (by simp)).trans f⟩
  push Not at full
  obtain ⟨w,hw,nw⟩ := full
  let d : RimSide T.labels := ⟨a,w,i,ra,nw,ha,hw⟩
  have dz : b = d.z T.three := d.z_eq T.three hb ab.symm fun e => nw ((show b = w from e) ▸ rb)
  have first : d.along T.three edges 0 := by
    change rimVertex T.labels (d.z T.three); exact dz ▸ rb
  by_cases some : d.outs T.three edges (d.length T.three edges) = 0
  · right
    have all (n) : d.along T.three edges n := by
      have key := Nat.count_iff_forall_not.mp some _ (Nat.mod_lt n (d.length_pos T.three edges))
      have same : d.walk T.three edges (n % d.length T.three edges) = d.walk T.three edges n :=
        iterate_mod_minimalPeriod_eq
      rw [not_not,RimSide.along,same] at key
      exact key
    have apex (n) : (d.walk T.three edges n).w = w := by
      induction n with
      | zero => rfl
      | succ n ih => exact (d.walk_along T.three edges (all n)).2.trans ih
    have shape (n) : ∀ u ∈ T.labels (d.walk T.three edges n).t, u = w ∨ rimVertex T.labels u := by
      intro u hu
      by_cases u1 : u = (d.walk T.three edges n).v
      · exact .inr (u1 ▸ (d.walk T.three edges n).hv)
      by_cases u2 : u = (d.walk T.three edges n).w
      · exact .inl (u2.trans (apex n))
      · exact .inr (RimSide.z_eq T.three _ hu u1 u2 ▸ all n)
    have incident_seen : incident T.labels w = d.seen T.three edges := by
      ext j; constructor
      · intro hj; exact d.seen_apex T.three edges stars all hj
      · rintro ⟨n,rfl⟩
        have := (d.walk T.three edges n).wt
        rwa [apex] at this
    obtain ⟨k,u,fan⟩ := inner_fan T.three T.unique edges stars ⟨i,hw⟩ fun e he hwe => nw ⟨e,he,hwe⟩
    obtain ⟨F,emb,_,full⟩ := Chapter04.fan_disc T fan
    refine ⟨incident T.labels w,mem_iUnion₂.mpr ⟨i,hw,xi⟩,tiles_clopen ?_,
      ⟨(Homeomorph.setCongr full.symm).trans emb.toHomeomorph.symm⟩,w,?_⟩
    · intro i hi j u ui uj
      rw [incident_seen] at hi ⊢
      obtain ⟨n,rfl⟩ := hi
      by_cases u1 : u = (d.walk T.three edges n).v
      · exact d.seen_rim T.three edges stars chord (u1 ▸ uj)
      by_cases u2 : u = (d.walk T.three edges n).w
      · rw [u2,apex] at uj; exact d.seen_apex T.three edges stars all uj
      · have := RimSide.z_eq T.three _ ui u1 u2
        have stepped := (d.walk_along T.three edges (all n)).1
        rw [this,← stepped] at uj
        exact d.seen_rim T.three edges stars chord uj
    · intro i hi
      rw [incident_seen] at hi
      obtain ⟨n,rfl⟩ := hi
      exact shape n
  · left
    have G := around edges stars chord d first some
    refine ⟨ring _ G rims,?_⟩
    have same : {y : X | BoundaryPoint 1 y} = {y | OnRim T y} := ext rims
    rw [same]
    refine circle_piece G (edge_inside G (n := 0) (d.length_pos T.three edges) ?_)
    have v1 : (d.walk T.three edges 1).v = b := (d.walk_along T.three edges first).1.trans dz.symm
    change ∀ u, u ∉ ({(d.walk T.three edges 0).v,(d.walk T.three edges 1).v} : Finset V) → _
    rw [v1]
    exact off
abbrev RingAroundBoundary := @figure_4_60

end
end Kinsey.TopologyOfSurfaces.Chapter05
