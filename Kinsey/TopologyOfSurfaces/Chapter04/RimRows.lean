import Kinsey.TopologyOfSurfaces.Chapter04.RimBelts
import Kinsey.TopologyOfSurfaces.Chapter04.RimCones

/-!
Going along a boundary circle, the triangles that touch it form a closed row.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function
noncomputable section
open scoped Classical

variable {I V : Type*} {L : I → Finset V}

/-- A triangle with a side from a rim vertex `v` to a vertex `w` off the rim. -/
@[ext] structure RimSide (L : I → Finset V) where
  v : V
  w : V
  t : I
  hv : rimVertex L v
  hw : ¬ rimVertex L w
  vt : v ∈ L t
  wt : w ∈ L t

namespace RimSide

instance [Finite V] [Finite I] : Finite (RimSide L) :=
  Finite.of_injective (fun d => (d.v,d.w,d.t)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact RimSide.ext h.1 h.2.1 h.2.2

lemma ne (d : RimSide L) : d.v ≠ d.w := fun h => d.hw (h ▸ d.hv)

variable (three : ∀ i, (L i).card = 3)
  (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})
  (stars : ∀ v, (incident L v).Nonempty → cyclicStar L v ∨ openStar L v)
  (chord : noChord L)

include three in
lemma third (d : RimSide L) : ∃ z, L d.t = {d.v,d.w,z} := by
  have sub : ({d.v,d.w} : Finset V) ⊆ L d.t := by
    intro x; simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl); exacts [d.vt,d.wt]
  have c : (L d.t \ {d.v,d.w}).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub,three,Finset.card_pair d.ne]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp c
  refine ⟨z,?_⟩
  rw [← Finset.sdiff_union_of_subset sub,hz]
  ext x; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto

def z (d : RimSide L) : V := (d.third three).choose
lemma hz (d : RimSide L) : L d.t = {d.v,d.w,d.z three} := (d.third three).choose_spec
lemma apart (d : RimSide L) : d.v ≠ d.w ∧ d.v ≠ d.z three ∧ d.w ≠ d.z three :=
  Belt.apart_three (d.hz three ▸ three d.t)
lemma zt (d : RimSide L) : d.z three ∈ L d.t := by
  have := d.hz three
  exact this.symm ▸ (by simp : d.z three ∈ ({d.v,d.w,d.z three} : Finset V))

lemma z_eq (d : RimSide L) {x : V} (h : x ∈ L d.t) (a : x ≠ d.v) (b : x ≠ d.w) : x = d.z three := by
  rw [d.hz three] at h
  simpa [a,b] using h

/-- The other such side of the same triangle. -/
def cross (d : RimSide L) : RimSide L :=
  if h : rimVertex L (d.z three) then ⟨d.z three,d.w,d.t,h,d.hw,d.zt three,d.wt⟩
  else ⟨d.v,d.z three,d.t,d.hv,h,d.vt,d.zt three⟩

lemma cross_t (d : RimSide L) : (d.cross three).t = d.t := by unfold cross; split_ifs <;> rfl

lemma cross_rim (d : RimSide L) (h : rimVertex L (d.z three)) :
    (d.cross three).v = d.z three ∧ (d.cross three).w = d.w ∧ (d.cross three).z three = d.v := by
  have e : d.cross three = ⟨d.z three,d.w,d.t,h,d.hw,d.zt three,d.wt⟩ := dif_pos h
  have a := d.apart three
  exact ⟨by rw [e],by rw [e],(z_eq three _ (by rw [cross_t]; exact d.vt) (by rw [e]; exact a.2.1)
    (by rw [e]; exact a.1)).symm⟩

lemma cross_off (d : RimSide L) (h : ¬ rimVertex L (d.z three)) :
    (d.cross three).v = d.v ∧ (d.cross three).w = d.z three ∧ (d.cross three).z three = d.w := by
  have e : d.cross three = ⟨d.v,d.z three,d.t,d.hv,h,d.vt,d.zt three⟩ := dif_neg h
  have a := d.apart three
  exact ⟨by rw [e],by rw [e],(z_eq three _ (by rw [cross_t]; exact d.wt) (by rw [e]; exact a.1.symm)
    (by rw [e]; exact a.2.2)).symm⟩

lemma cross_cross (d : RimSide L) : (d.cross three).cross three = d := by
  by_cases h : rimVertex L (d.z three)
  · obtain ⟨a,b,c⟩ := d.cross_rim three h
    obtain ⟨a',b',_⟩ := (d.cross three).cross_rim three (c ▸ d.hv)
    exact RimSide.ext (a'.trans c) (b'.trans b) (by rw [cross_t,cross_t])
  · obtain ⟨a,b,c⟩ := d.cross_off three h
    obtain ⟨a',b',_⟩ := (d.cross three).cross_off three (c ▸ d.hw)
    exact RimSide.ext (a'.trans a) (b'.trans c) (by rw [cross_t,cross_t])

lemma cross_ne (d : RimSide L) : d.cross three ≠ d := by
  intro q
  by_cases h : rimVertex L (d.z three)
  · exact (d.apart three).2.1 (by rw [← (d.cross_rim three h).1,q])
  · exact (d.apart three).2.2 (by rw [← (d.cross_off three h).2.1,q])

/-- A triangle has only these two sides of this kind. -/
lemma same_triangle {d e : RimSide L} (h : e.t = d.t) : e = d ∨ e = d.cross three := by
  have v := e.vt; have w := e.wt
  rw [h,d.hz three] at v w
  simp only [Finset.mem_insert,Finset.mem_singleton] at v w
  have vw : e.v ≠ d.w := fun q => d.hw (q ▸ e.hv)
  have wv : e.w ≠ d.v := fun q => e.hw (q ▸ d.hv)
  by_cases r : rimVertex L (d.z three)
  · obtain ⟨a,b,_⟩ := d.cross_rim three r
    have wz : e.w ≠ d.z three := fun q => e.hw (q ▸ r)
    have w' : e.w = d.w := by tauto
    rcases v with v | v | v
    · exact .inl (RimSide.ext v w' h)
    · exact absurd v vw
    · exact .inr (RimSide.ext (v.trans a.symm) (w'.trans b.symm) (h.trans (d.cross_t three).symm))
  · obtain ⟨a,b,_⟩ := d.cross_off three r
    have vz : e.v ≠ d.z three := fun q => r (q ▸ e.hv)
    have v' : e.v = d.v := by tauto
    rcases w with w | w | w
    · exact absurd w wv
    · exact .inl (RimSide.ext v' w h)
    · exact .inr (RimSide.ext (v'.trans a.symm) (w.trans b.symm) (h.trans (d.cross_t three).symm))

include edges in
lemma beyond (d : RimSide L) : ∃ j, j ≠ d.t ∧ d.v ∈ L j ∧ d.w ∈ L j ∧
    ∀ k, d.v ∈ L k → d.w ∈ L k → k = d.t ∨ k = j := by
  have sub {k} : ({d.v,d.w} : Finset V) ⊆ L k ↔ d.v ∈ L k ∧ d.w ∈ L k := by
    simp [Finset.insert_subset_iff]
  have used : d.t ∈ edgeStar L {d.v,d.w} := sub.mpr ⟨d.vt,d.wt⟩
  rcases edges _ (Finset.card_pair d.ne) ⟨_,used⟩ with h | ⟨i,j,ij,h⟩
  · exact absurd ⟨_,h,by simp⟩ d.hw
  · have all (k) : (d.v ∈ L k ∧ d.w ∈ L k) ↔ k = i ∨ k = j := by
      rw [← sub]; change k ∈ edgeStar L _ ↔ _; rw [h]; rfl
    rcases (all d.t).mp ⟨d.vt,d.wt⟩ with e | e
    · have := (all j).mpr (.inr rfl)
      exact ⟨j,by rw [e]; exact ij.symm,this.1,this.2,fun k a b => by rw [e]; exact (all k).mp ⟨a,b⟩⟩
    · have := (all i).mpr (.inl rfl)
      exact ⟨i,by rw [e]; exact ij,this.1,this.2,fun k a b => by rw [e]; exact ((all k).mp ⟨a,b⟩).symm⟩

/-- The same side in the triangle beyond it. -/
def over (d : RimSide L) : RimSide L :=
  ⟨d.v,d.w,(d.beyond edges).choose,d.hv,d.hw,(d.beyond edges).choose_spec.2.1,
    (d.beyond edges).choose_spec.2.2.1⟩

lemma over_t (d : RimSide L) : (d.over edges).t ≠ d.t := (d.beyond edges).choose_spec.1
lemma over_only (d : RimSide L) {k : I} (a : d.v ∈ L k) (b : d.w ∈ L k) : k = d.t ∨ k = (d.over edges).t :=
  (d.beyond edges).choose_spec.2.2.2 k a b
lemma over_ne (d : RimSide L) : d.over edges ≠ d := fun h => d.over_t edges (congrArg t h)
lemma over_over (d : RimSide L) : (d.over edges).over edges = d := by
  refine RimSide.ext rfl rfl ?_
  rcases d.over_only edges (k := ((d.over edges).over edges).t) ((d.over edges).over edges).vt
    ((d.over edges).over edges).wt with h | h
  · exact h
  · exact absurd h ((d.over edges).over_t edges)

/-- One step along the rim. -/
def move (d : RimSide L) : RimSide L := (d.cross three).over edges
def unmove (d : RimSide L) : RimSide L := (d.over edges).cross three

lemma unmove_move (d : RimSide L) : (d.move three edges).unmove three edges = d := by
  rw [move,unmove,over_over,cross_cross]
lemma move_unmove (d : RimSide L) : (d.unmove three edges).move three edges = d := by
  rw [move,unmove,cross_cross,over_over]
lemma move_inj : Injective (move three edges (L := L)) :=
  fun a b h => by rw [← unmove_move three edges a,h,unmove_move]

/-- The walk never turns back on itself. -/
lemma no_return : ∀ (k : ℕ) (d : RimSide L), (move three edges)^[k] d ≠ d.cross three
  | 0,d => fun h => d.cross_ne three h.symm
  | 1,d => fun h => (d.cross three).over_ne edges h
  | k+2,d => fun h => by
    refine no_return k (d.move three edges) ?_
    apply move_inj three edges
    refine ((iterate_succ_apply' (move three edges) k (d.move three edges)).symm.trans h).trans ?_
    change _ = (((d.move three edges).cross three).cross three).over edges
    rw [cross_cross,move,over_over]

lemma triangle_once {k : ℕ} {d : RimSide L} (h : ((move three edges)^[k] d).t = d.t) :
    (move three edges)^[k] d = d :=
  (same_triangle three h).resolve_right (no_return three edges k d)

lemma near_edge {d : RimSide L} {j : I} {u : V} (h : adjacent L d.t j) :
    ∃ x ≠ u, x ∈ L d.t ∧ x ∈ L j := by
  by_contra! no
  have : L d.t ∩ L j ⊆ {u} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra q
    exact no x q (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  have := Finset.card_le_card this
  have two : (L d.t ∩ L j).card = 2 := h
  rw [two,Finset.card_singleton] at this
  omega

include chord in
lemma rim_edge (d : RimSide L) (h : rimVertex L (d.z three)) : BoundaryEdge L {d.v,d.z three} := by
  refine chord _ (Finset.card_pair (d.apart three).2.1) ⟨d.t,?_⟩ ?_
  · change ({d.v,d.z three} : Finset V) ⊆ L d.t
    simp [Finset.insert_subset_iff,d.vt,d.zt three]
  · simp [d.hv,h]

lemma edge_once {e : Finset V} (h : BoundaryEdge L e) {i j : I} (hi : e ⊆ L i) (hj : e ⊆ L j) : i = j := by
  obtain ⟨_,k,hk⟩ := h
  have a : i ∈ edgeStar L e := hi
  have b : j ∈ edgeStar L e := hj
  rw [hk] at a b
  exact a.trans b.symm

include chord in
lemma near_v (d : RimSide L) {j : I} (hj : d.v ∈ L j) (h : adjacent L d.t j) :
    j = d.t ∨ j = (d.over edges).t ∨ j = ((d.cross three).over edges).t := by
  obtain ⟨x,xv,xd,xj⟩ := near_edge (u := d.v) h
  by_cases xw : x = d.w
  · subst xw
    exact (d.over_only edges hj xj).imp id .inl
  have xz := d.z_eq three xd xv xw
  subst xz
  by_cases r : rimVertex L (d.z three)
  · refine .inl (edge_once (d.rim_edge three chord r) ?_ ?_) <;>
      simp [Finset.insert_subset_iff,d.vt,d.zt three,hj,xj]
  · obtain ⟨a,b,_⟩ := d.cross_off three r
    have := (d.cross three).over_only edges (k := j) (by rw [a]; exact hj) (by rw [b]; exact xj)
    rw [cross_t] at this
    exact this.imp id .inr

lemma near_w (d : RimSide L) (r : rimVertex L (d.z three)) {j : I} (hj : d.w ∈ L j)
    (h : adjacent L d.t j) :
    j = d.t ∨ j = (d.over edges).t ∨ j = ((d.cross three).over edges).t := by
  obtain ⟨x,xw,xd,xj⟩ := near_edge (u := d.w) h
  by_cases xv : x = d.v
  · subst xv
    exact (d.over_only edges xj hj).imp id .inl
  have xz := d.z_eq three xd xv xw
  subst xz
  obtain ⟨a,b,_⟩ := d.cross_rim three r
  have := (d.cross three).over_only edges (k := j) (by rw [a]; exact xj) (by rw [b]; exact hj)
  rw [cross_t] at this
  exact this.imp id .inr

/-- The triangles around a vertex are linked through shared sides. -/
lemma star_all {u : V} {S : Set I} (star : cyclicStar L u ∨ openStar L u) {i : I} (hi : i ∈ S)
    (ui : u ∈ L i) (close : ∀ i ∈ S, u ∈ L i → ∀ j, u ∈ L j → adjacent L i j → j ∈ S) {j : I}
    (uj : u ∈ L j) : j ∈ S := by
  have key (l : List I) (all : ∀ k, k ∈ l ↔ u ∈ L k) (chain : l.IsChain (adjacent L)) : j ∈ S := by
    have same : ∀ q (hq : q < l.length), (l[q] ∈ S ↔ l[0]'(by omega) ∈ S) := by
      intro q
      induction q with
      | zero => intro _; rfl
      | succ q ih =>
        intro hq
        rw [← ih (by omega)]
        have a := (all _).mp (List.getElem_mem hq)
        have b := (all _).mp (List.getElem_mem (show q < l.length by omega))
        have c := List.isChain_iff_getElem.mp chain q hq
        exact ⟨fun h => close _ h a _ b ((adjacent_comm L _ _).mp c),fun h => close _ h b _ a c⟩
    obtain ⟨p,hp,rfl⟩ := List.getElem_of_mem ((all i).mpr ui)
    obtain ⟨q,hq,rfl⟩ := List.getElem_of_mem ((all j).mpr uj)
    exact (same q hq).mpr ((same p hp).mp hi)
  rcases star with ⟨k,l,_,all,chain⟩ | ⟨l,_,_,_,_,_,all,chain,_⟩
  · refine key (k :: l) all ?_
    rw [← List.cons_append] at chain
    exact chain.left_of_append
  · exact key l all chain

section walk
variable (d : RimSide L)

def walk (n : ℕ) : RimSide L := (move three edges)^[n] d
lemma walk_succ (n : ℕ) : d.walk three edges (n+1) = ((d.walk three edges n).cross three).over edges :=
  iterate_succ_apply' _ _ _

/-- The step moves on along the rim. -/
def along (n : ℕ) : Prop := rimVertex L ((d.walk three edges n).z three)

lemma walk_along {n : ℕ} (h : d.along three edges n) :
    (d.walk three edges (n+1)).v = (d.walk three edges n).z three ∧
      (d.walk three edges (n+1)).w = (d.walk three edges n).w := by
  have := (d.walk three edges n).cross_rim three h
  rw [walk_succ]; exact ⟨this.1,this.2.1⟩

lemma walk_off {n : ℕ} (h : ¬ d.along three edges n) :
    (d.walk three edges (n+1)).w = (d.walk three edges n).z three ∧
      (d.walk three edges (n+1)).v = (d.walk three edges n).v := by
  have := (d.walk three edges n).cross_off three h
  rw [walk_succ]; exact ⟨this.2.1,this.1⟩

def length : ℕ := minimalPeriod (move three edges) d

lemma walk_length : d.walk three edges (d.length three edges) = d :=
  isPeriodicPt_minimalPeriod _ _

lemma walk_add (n : ℕ) : d.walk three edges (n+d.length three edges) = d.walk three edges n := by
  rw [walk,iterate_add_apply]
  exact congrArg _ (d.walk_length three edges)

lemma walk_same {n m : ℕ} (le : n ≤ m) (h : d.walk three edges n = d.walk three edges m) :
    d.length three edges ∣ m-n := by
  refine IsPeriodicPt.minimalPeriod_dvd ((move_inj three edges).iterate n ?_)
  rw [← iterate_add_apply,Nat.add_sub_cancel' le]
  exact h.symm

lemma walk_once {n m : ℕ} (hn : n < d.length three edges) (hm : m < d.length three edges)
    (h : d.walk three edges n = d.walk three edges m) : n = m := by
  rcases le_total n m with le | le
  · have := Nat.eq_zero_of_dvd_of_lt (d.walk_same three edges le h) (by omega)
    omega
  · have := Nat.eq_zero_of_dvd_of_lt (d.walk_same three edges le h.symm) (by omega)
    omega

lemma walk_tile {n m : ℕ} (h : (d.walk three edges n).t = (d.walk three edges m).t) :
    d.walk three edges n = d.walk three edges m := by
  have key {n m} (le : n ≤ m) (h : (d.walk three edges n).t = (d.walk three edges m).t) :
      d.walk three edges n = d.walk three edges m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' le
    have e : d.walk three edges (k+n) = (move three edges)^[k] (d.walk three edges n) :=
      iterate_add_apply _ _ _ _
    rw [e] at h ⊢
    exact (triangle_once three edges h.symm).symm
  rcases le_total n m with le | le
  · exact key le h
  · exact (key le h.symm).symm

lemma along_add (n : ℕ) : d.along three edges (n+d.length three edges) ↔ d.along three edges n := by
  rw [along,along,walk_add]

section finite
variable [Finite V] [Finite I]

lemma length_pos : 0 < d.length three edges :=
  minimalPeriod_pos_of_mem_periodicPts ((move_inj three edges).mem_periodicPts d)

lemma over_back (n : ℕ) : ∃ p, ((d.walk three edges n).over edges).t = (d.walk three edges p).t := by
  have := d.length_pos three edges
  refine ⟨n+d.length three edges-1,?_⟩
  have e := d.walk_succ three edges (n+d.length three edges-1)
  rw [show n+d.length three edges-1+1 = n+d.length three edges by omega,walk_add] at e
  rw [e,over_over,cross_t]

def seen : Set I := {i | ∃ n, i = (d.walk three edges n).t}

lemma seen_near {n : ℕ} {j : I} (h : j = (d.walk three edges n).t ∨
    j = ((d.walk three edges n).over edges).t ∨
    j = (((d.walk three edges n).cross three).over edges).t) : j ∈ d.seen three edges := by
  rcases h with h | h | h
  · exact ⟨n,h⟩
  · obtain ⟨p,hp⟩ := d.over_back three edges n
    exact ⟨p,h.trans hp⟩
  · exact ⟨n+1,by rw [walk_succ]; exact h⟩

include stars chord in
/-- All triangles at a visited rim vertex are visited. -/
lemma seen_rim {n : ℕ} {j : I} (h : (d.walk three edges n).v ∈ L j) : j ∈ d.seen three edges := by
  refine star_all (S := d.seen three edges) (i := (d.walk three edges n).t) (stars (d.walk three edges n).v ⟨(d.walk three edges n).t,(d.walk three edges n).vt⟩) ⟨n,rfl⟩ (d.walk three edges n).vt ?_ h
  have hr := (d.walk three edges n).hv
  generalize (d.walk three edges n).v = u at *
  rintro _ ⟨m,rfl⟩ um k uk adj
  by_cases a : u = (d.walk three edges m).v
  · subst a
    exact d.seen_near three edges (near_v three edges chord _ uk adj)
  have b : u ≠ (d.walk three edges m).w := fun q => (d.walk three edges m).hw (q ▸ hr)
  have c := (d.walk three edges m).z_eq three um a b
  obtain ⟨v,_,_⟩ := (d.walk three edges m).cross_rim three (c ▸ hr)
  have := near_v three edges chord ((d.walk three edges m).cross three) (j := k) (by rw [v,← c]; exact uk)
    (by rw [cross_t]; exact adj)
  rw [cross_cross,cross_t] at this
  exact d.seen_near three edges (this.imp id Or.symm)

include stars in
/-- If the outer vertex never changes, all triangles at it are visited. -/
lemma seen_apex (all : ∀ n, d.along three edges n) {j : I} (h : d.w ∈ L j) :
    j ∈ d.seen three edges := by
  have same (n) : (d.walk three edges n).w = d.w := by
    induction n with
    | zero => rfl
    | succ n ih => exact (d.walk_along three edges (all n)).2.trans ih
  refine star_all (S := d.seen three edges) (i := d.t) (stars d.w ⟨d.t,d.wt⟩) ⟨0,rfl⟩ d.wt ?_ h
  rintro _ ⟨m,rfl⟩ um k uk adj
  exact d.seen_near three edges (near_w three edges _ (all m) (by rw [same]; exact uk) adj)

end finite
end walk

end RimSide
end
end Kinsey.TopologyOfSurfaces.Chapter04
