import Kinsey.TopologyOfSurfaces.Chapter04.RimRows

/-!
The closed row of triangles along a boundary circle passes each rim vertex once. It is a belt, or
all its triangles have the same outer vertex.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04.RimSide
open Set Function
noncomputable section
open scoped Classical

variable {I V : Type*} {L : I → Finset V} (three : ∀ i, (L i).card = 3)
  (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})
  (stars : ∀ v, (incident L v).Nonempty → cyclicStar L v ∨ openStar L v)
  (chord : noChord L) (d : RimSide L)

/-- The number of steps along the rim among the first `n`. -/
def ins (n : ℕ) : ℕ := Nat.count (d.along three edges) n
/-- The number of steps along the outer side among the first `n`. -/
def outs (n : ℕ) : ℕ := Nat.count (fun n => ¬ d.along three edges n) n

lemma ins_add (n : ℕ) : d.ins three edges (n+d.length three edges) =
    d.ins three edges n + d.ins three edges (d.length three edges) := by
  induction n with
  | zero => rw [zero_add]; exact (zero_add _).symm
  | succ n ih =>
    rw [show n+1+d.length three edges = n+d.length three edges+1 by omega]
    unfold ins at *
    rw [Nat.count_succ,Nat.count_succ,ih]
    by_cases h : d.along three edges n
    · rw [if_pos h,if_pos ((d.along_add three edges n).mpr h)]; omega
    · rw [if_neg h,if_neg (fun k => h ((d.along_add three edges n).mp k))]; omega

lemma ins_mono : Monotone (d.ins three edges) := Nat.count_monotone _

/-- The last step along the rim before `m` ends at the rim vertex number `m`. -/
lemma last_along {n m : ℕ} (le : n ≤ m) (h : d.ins three edges n < d.ins three edges m) :
    ∃ a, n ≤ a ∧ a < m ∧ d.along three edges a ∧
      (d.walk three edges (a+1)).v = (d.walk three edges m).v := by
  induction m,le using Nat.le_induction with
  | base => exact absurd h (lt_irrefl _)
  | succ m le ih =>
    by_cases a : d.along three edges m
    · exact ⟨m,le,by omega,a,rfl⟩
    · have e : d.ins three edges (m+1) = d.ins three edges m := by
        rw [ins,Nat.count_succ,if_neg a]; rfl
      obtain ⟨b,b1,b2,b3,b4⟩ := ih (e ▸ h)
      exact ⟨b,b1,by omega,b3,b4.trans (d.walk_off three edges a).2.symm⟩

lemma rim_stays {n m : ℕ} (le : n ≤ m) (h : d.ins three edges n = d.ins three edges m) :
    (d.walk three edges n).v = (d.walk three edges m).v := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    have a := d.ins_mono three edges le
    have b := d.ins_mono three edges (show m ≤ m+1 by omega)
    have c : ¬ d.along three edges m := by
      intro c
      have : d.ins three edges (m+1) = d.ins three edges m + 1 := by
        rw [ins,Nat.count_succ,if_pos c]; rfl
      omega
    exact (ih (by omega)).trans (d.walk_off three edges c).2.symm

lemma apex_stays {n m : ℕ} (le : n ≤ m) (h : d.outs three edges n = d.outs three edges m) :
    (d.walk three edges n).w = (d.walk three edges m).w := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    have a : d.outs three edges n ≤ d.outs three edges m := Nat.count_monotone _ le
    have b : d.outs three edges m ≤ d.outs three edges (m+1) := Nat.count_monotone _ (by omega)
    have c : d.along three edges m := by
      by_contra c
      have : d.outs three edges (m+1) = d.outs three edges m + 1 := by
        rw [outs,Nat.count_succ,if_pos c]; rfl
      omega
    exact (ih (by omega)).trans (d.walk_along three edges c).2.symm

variable [Finite V] [Finite I]

omit [Finite V] [Finite I] in
/-- The boundary edge passed at step `n`. -/
lemma passed {n : ℕ} (a : d.along three edges n) :
    (d.walk three edges n).v ≠ (d.walk three edges (n+1)).v := by
  rw [(d.walk_along three edges a).1]
  exact ((d.walk three edges n).apart three).2.1

omit [Finite V] [Finite I] in
include chord in
lemma passed_edge {n : ℕ} (a : d.along three edges n) :
    BoundaryEdge L {(d.walk three edges n).v,(d.walk three edges (n+1)).v} := by
  rw [(d.walk_along three edges a).1]
  exact (d.walk three edges n).rim_edge three chord a

omit [Finite V] in
include chord in
lemma passed_once {n m : ℕ} (a : d.along three edges n) (b : d.along three edges m)
    (h : ({(d.walk three edges n).v,(d.walk three edges (n+1)).v} : Finset V) =
      {(d.walk three edges m).v,(d.walk three edges (m+1)).v}) :
    d.walk three edges n = d.walk three edges m := by
  refine d.walk_tile three edges (edge_once (d.passed_edge three edges chord a) ?_ (h ▸ ?_))
  · rw [(d.walk_along three edges a).1]
    simp [Finset.insert_subset_iff,(d.walk three edges n).vt,(d.walk three edges n).zt three]
  · rw [(d.walk_along three edges b).1]
    simp [Finset.insert_subset_iff,(d.walk three edges m).vt,(d.walk three edges m).zt three]

include stars chord in
/-- Each rim vertex is reached once in each round. -/
lemma reached_once {n m : ℕ} (a : d.along three edges n) (b : d.along three edges m)
    (h : (d.walk three edges (n+1)).v = (d.walk three edges (m+1)).v) :
    d.walk three edges n = d.walk three edges m := by
  obtain ⟨p,hp,hv⟩ : ∃ p, d.along three edges p ∧
      (d.walk three edges p).v = (d.walk three edges (n+1)).v := by
    have ex : ∃ p, n+1 ≤ p ∧ d.along three edges p :=
      ⟨n+d.length three edges,by have := d.length_pos three edges; omega,(d.along_add three edges n).mpr a⟩
    obtain ⟨p1,p2⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex,p2,(d.rim_stays three edges p1 ?_).symm⟩
    have : ∀ q, n+1 ≤ q → q ≤ Nat.find ex → d.ins three edges (n+1) = d.ins three edges q := by
      intro q hq
      induction q,hq using Nat.le_induction with
      | base => intro _; rfl
      | succ q hq ih =>
        intro le
        have no : ¬ d.along three edges q := fun k => Nat.find_min ex (by omega) ⟨hq,k⟩
        rw [ih (by omega),ins,ins,Nat.count_succ,if_neg no]; rfl
    exact this _ p1 le_rfl
  by_contra no
  let E (k) (hk : d.along three edges k) : Rim L :=
    ⟨⟨_,Finset.card_pair (d.passed three edges hk)⟩,d.passed_edge three edges chord hk⟩
  have diff {k l} (hk : d.along three edges k) (hl : d.along three edges l)
      (q : E k hk = E l hl) : d.walk three edges k = d.walk three edges l :=
    d.passed_once three edges chord hk hl (congrArg (fun r : Rim L => r.val.val) q)
  have m1 : (d.walk three edges (n+1)).v ∈ (E n a).val.val := by simp [E]
  have m2 : (d.walk three edges (n+1)).v ∈ (E m b).val.val := by rw [h]; simp [E]
  have m3 : (d.walk three edges (n+1)).v ∈ (E p hp).val.val := by rw [← hv]; simp [E]
  have e12 : E n a ≠ E m b := fun q => no (diff a b q)
  have e13 : E n a ≠ E p hp := fun q => by
    have := congrArg RimSide.v (diff a hp q)
    exact d.passed three edges a (this.trans hv)
  have e23 : E m b ≠ E p hp := fun q => by
    have := congrArg RimSide.v (diff b hp q)
    exact d.passed three edges b (this.trans (hv.trans h))
  obtain ⟨x,y,_,_,_,only⟩ := rim_two three edges stars m1
  rcases only _ m1 with q | q <;> rcases only _ m2 with r | r <;> rcases only _ m3 with s | s <;>
    simp_all

include stars chord in
lemma rim_positions {n m : ℕ} (le : n ≤ m) (hm : m ≤ d.length three edges)
    (h : (d.walk three edges n).v = (d.walk three edges m).v) :
    d.ins three edges n = d.ins three edges m ∨
      d.ins three edges n = 0 ∧ d.ins three edges m = d.ins three edges (d.length three edges) := by
  have a := d.ins_mono three edges le
  have b := d.ins_mono three edges hm
  have c := d.ins_add three edges n
  have N := d.length_pos three edges
  by_contra! no
  have lt : d.ins three edges n < d.ins three edges m := lt_of_le_of_ne a no.1
  obtain ⟨p,p1,p2,p3,p4⟩ := d.last_along three edges le lt
  have lt' : d.ins three edges m < d.ins three edges (n+d.length three edges) := by
    rcases Nat.eq_zero_or_pos (d.ins three edges n) with z | z
    · have := no.2 z; omega
    · omega
  obtain ⟨q,q1,q2,q3,q4⟩ := d.last_along three edges (by omega) lt'
  rw [walk_add] at q4
  have := d.walk_same three edges (by omega) (d.reached_once three edges stars chord p3 q3
    (p4.trans (h.symm.trans q4.symm)))
  have := Nat.le_of_dvd (by omega) this
  omega

lemma two_ins (first : d.along three edges 0) : 2 ≤ d.ins three edges (d.length three edges) := by
  have N := d.length_pos three edges
  have one : d.ins three edges 1 = 1 := by rw [ins,Nat.count_succ,if_pos first]; rfl
  have a : d.ins three edges 1 ≤ d.ins three edges (d.length three edges) := d.ins_mono three edges N
  by_contra no
  have b := d.rim_stays three edges (show 1 ≤ d.length three edges from N) (by omega)
  rw [walk_length] at b
  exact d.passed three edges first b.symm

omit [Finite V] [Finite I] in
lemma two_outs (some : d.outs three edges (d.length three edges) ≠ 0) :
    2 ≤ d.outs three edges (d.length three edges) := by
  by_contra no
  have tot : d.outs three edges (d.length three edges) = 1 := by omega
  obtain ⟨q,hq,nq⟩ : ∃ q < d.length three edges, ¬ d.along three edges q := by
    by_contra! all
    refine some ?_
    rw [outs,Nat.count_iff_forall_not.mpr]
    exact fun k hk => not_not.mpr (all k hk)
  have a : d.outs three edges (q+1) = d.outs three edges q + 1 := by
    rw [outs,Nat.count_succ,if_pos nq]; rfl
  have b : d.outs three edges (q+1) ≤ d.outs three edges (d.length three edges) :=
    Nat.count_monotone _ hq
  have c := d.apex_stays three edges (Nat.zero_le q) (by
    rw [show d.outs three edges 0 = 0 from rfl]; omega)
  have e := d.apex_stays three edges (show q+1 ≤ d.length three edges from hq) (by omega)
  rw [walk_length,(d.walk_off three edges nq).1] at e
  exact ((d.walk three edges q).apart three).2.2 (c.symm.trans e.symm)

/-- The row of triangles along a boundary circle. -/
def belt (first : d.along three edges 0) (some : d.outs three edges (d.length three edges) ≠ 0) :
    Belt L where
  N := d.length three edges
  i := d.ins three edges
  j := d.outs three edges
  v n := (d.walk three edges n).v
  w n := (d.walk three edges n).w
  t n := (d.walk three edges n).t
  i0 := rfl
  j0 := rfl
  step n := by
    by_cases a : d.along three edges n
    · refine .inl ⟨by rw [ins,Nat.count_succ,if_pos a]; rfl,?_,(d.walk_along three edges a).2,?_⟩
      · rw [outs,Nat.count_succ,if_neg (not_not.mpr a)]; rfl
      · rw [(d.walk_along three edges a).1,(d.walk three edges n).hz three]
        ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    · refine .inr ⟨by rw [ins,Nat.count_succ,if_neg a]; rfl,?_,(d.walk_off three edges a).2,?_⟩
      · rw [outs,Nat.count_succ,if_pos a]; rfl
      · rw [(d.walk_off three edges a).1,(d.walk three edges n).hz three]
        ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  endv := congrArg RimSide.v (d.walk_length three edges)
  endw := congrArg RimSide.w (d.walk_length three edges)
  twoI := d.two_ins three edges first
  twoJ := d.two_outs three edges some

end
end Kinsey.TopologyOfSurfaces.Chapter04.RimSide
