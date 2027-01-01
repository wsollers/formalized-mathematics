import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-! Flags of a regular polyhedron: three involutions with the relations of regular faces and
vertices. A finite table, checked by going around faces, sides and vertices, maps to every such
system of flags. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.FlagTables
open Function

/-- Apply `a` and `b` in turn, `k` times in all. -/
def steps {A : Type*} (r : ℕ → A → A) : ℕ → ℕ → ℕ → A → A
  | 0, _, _, x => x
  | k+1, a, b, x => steps r k b a (r a x)

lemma steps_last {A : Type*} (r : ℕ → A → A) (k a b : ℕ) (x : A) :
    steps r (k+1) a b x = r (if k%2 = 0 then a else b) (steps r k a b x) := by
  induction k generalizing a b x with
  | zero => rfl
  | succ k ih =>
    refine (ih b a (r a x)).trans ?_
    congr 1
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [if_pos h,if_neg (by omega)]
    · rw [if_neg (by omega),if_pos (by omega)]

lemma steps_twice {A : Type*} (r : ℕ → A → A) (k a b : ℕ) (x : A) :
    steps r (2*k) a b x = (r b ∘ r a)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih _

/-- Once two involutions alternate back to the start, they do so in the other order as well. -/
lemma turn_back {A : Type*} {p q : A → A} (hp : Involutive p) {k : ℕ}
    (h : ∀ x, (q ∘ p)^[k] x = x) (x : A) : (p ∘ q)^[k] x = x := by
  have e : Semiconj p (q ∘ p) (p ∘ q) := fun _ => rfl
  have := (e.iterate_right k).eq (p x)
  rw [h,hp] at this
  exact this.symm

/-- How many times two of the three involutions alternate: around a face, a vertex or a side. -/
def order (n m a b : ℕ) : ℕ := if a+b = 1 then n else if a+b = 3 then m else 2

/-- The three involutions change the vertex, the side or the face of a flag. -/
structure Flagged {A : Type*} (r : ℕ → A → A) (n m : ℕ) : Prop where
  back : ∀ a < 3, Involutive (r a)
  round : ∀ a < 3, ∀ b < 3, a ≠ b → ∀ x, steps r (2*order n m a b) a b x = x
  joined : ∀ S : Set A, S.Nonempty → (∀ a < 3, ∀ x ∈ S, r a x ∈ S) → S = Set.univ

section Dihedral
variable {A : Type*} {p q : A → A} (hp : Involutive p) (hq : Involutive q)
  (np : ∀ x, p x ≠ x) (nq : ∀ x, q x ≠ x)
include hp hq np nq

lemma never_back (k : ℕ) (y : A) : p y ≠ (q ∘ p)^[k] y := by
  induction k using Nat.twoStepInduction generalizing y with
  | zero => exact np y
  | one => exact fun h => nq (p y) h.symm
  | more k ih _ =>
    intro h
    rw [iterate_succ_apply,iterate_succ_apply'] at h
    apply ih (q (p y))
    have := congrArg (p ∘ q) h
    simpa only [comp_apply,hq _,hp _] using this

/-- Two involutions without fixed points, acting on one orbit of `2m` elements, alternate back to
the start after `m` rounds. -/
lemma orbit_round [Finite A] [DecidableEq A] {x : A} {m : ℕ} (S : Finset A) (hx : x ∈ S)
    (cp : ∀ y ∈ S, p y ∈ S) (cq : ∀ y ∈ S, q y ∈ S)
    (least : ∀ T : Set A, x ∈ T → (∀ y ∈ T, p y ∈ T ∧ q y ∈ T) → ↑S ⊆ T)
    (hc : S.card = 2*m) : (q ∘ p)^[m] x = x := by
  have inj : Injective (q ∘ p) := hq.injective.comp hp.injective
  let d := minimalPeriod (q ∘ p) x
  have dpos : 0 < d := minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts x)
  have hd : (q ∘ p)^[d] x = x := iterate_minimalPeriod
  let U := (Finset.range d).image fun k => (q ∘ p)^[k] x
  have mem (k : ℕ) : (q ∘ p)^[k] x ∈ U :=
    Finset.mem_image.mpr ⟨k%d,Finset.mem_range.mpr (Nat.mod_lt _ dpos),iterate_mod_minimalPeriod_eq⟩
  have cU : U.card = d := by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj h
    exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have dis : Disjoint U (U.image p) := by
    refine Finset.disjoint_left.mpr fun y h h' => ?_
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,h',e⟩ := Finset.mem_image.mp h'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h'
    refine never_back hp hq np nq (i+(d*j-j)) _ (e.trans ?_)
    have : j ≤ d*j := Nat.le_mul_of_pos_left _ dpos
    rw [← iterate_add_apply,show i+(d*j-j)+j = i+d*j by omega,iterate_add_apply]
    congr 1
    exact ((show IsPeriodicPt (q ∘ p) d x from hd).mul_const j).symm
  have inS (k : ℕ) : (q ∘ p)^[k] x ∈ S := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact cq _ (cp _ ih)
  have e : S = U ∪ U.image p := by
    apply Finset.Subset.antisymm
    · intro y hy
      have := least {y | y ∈ U ∪ U.image p} (show x ∈ U ∪ U.image p from Finset.mem_union_left _ (mem 0)) (fun y hy => ?_) hy
      · exact this
      rcases Finset.mem_union.mp (show y ∈ U ∪ U.image p from hy) with h | h
      · change p y ∈ U ∪ U.image p ∧ q y ∈ U ∪ U.image p
        refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem p h),?_⟩
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,mem (k+(d-1)),?_⟩)
        have : (q ∘ p)^[k] x = (q ∘ p) ((q ∘ p)^[k+(d-1)] x) := by
          refine Eq.trans ?_ (iterate_succ_apply' (q ∘ p) (k+(d-1)) x)
          rw [show (k+(d-1)).succ = k+d by omega,iterate_add_apply,hd]
        change _ = q ((q ∘ p)^[k] x)
        rw [this]
        exact (hq _).symm
      · obtain ⟨_,h',rfl⟩ := Finset.mem_image.mp h
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h'
        change p (p _) ∈ U ∪ U.image p ∧ q (p _) ∈ U ∪ U.image p
        refine ⟨Finset.mem_union_left _ ?_,Finset.mem_union_left _ ?_⟩
        · rw [hp]; exact mem k
        · have := mem (k+1)
          rwa [iterate_succ_apply'] at this
    · refine Finset.union_subset (fun y h => ?_) fun y h => ?_
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
        exact inS k
      · obtain ⟨_,h',rfl⟩ := Finset.mem_image.mp h
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h'
        exact cp _ (inS k)
  rw [e,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ hp.injective,cU] at hc
  rw [show m = d by omega]
  exact hd

end Dihedral

/-- A finite table of flags: the three neighbours of each flag, a way to it from flag zero, and the
order in which the remaining neighbours are settled. -/
structure Atlas where
  size : ℕ
  next : List (List ℕ)
  path : List (List ℕ)
  rank : List (List ℕ)

namespace Atlas
variable (T : Atlas)

def go (a y : ℕ) : ℕ := (T.next.getD y []).getD a 0
def way (y : ℕ) : List ℕ := T.path.getD y []
def late (y a : ℕ) : ℕ := (T.rank.getD y []).getD a 0

/-- Alternate `a` and `b` from `u` using only neighbours settled before `c`, and end at `y`. -/
def safe (c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, u, y => u == y
  | k+1, a, b, u, y => decide (T.late u a < c) && safe c k b a (T.go a u) y

/-- Every neighbour is reached by the chosen way or closes a walk around a face, side or vertex. -/
def Sound (n m : ℕ) : Prop := 0 < T.size ∧ ∀ y < T.size, ∀ a < 3, T.go a y < T.size ∧
  (T.way (T.go a y) = a :: T.way y ∨ T.way y = a :: T.way (T.go a y) ∨
    ∃ b < 3, a ≠ b ∧ T.safe (T.late y a) (2*order n m a b-1) b a (T.go a y) y = true)

instance (n m : ℕ) : Decidable (T.Sound n m) := inferInstanceAs (Decidable (_ ∧ _))

variable {T} {A : Type*} {r : ℕ → A → A} {n m : ℕ}

lemma order_pos (hn : 0 < n) (hm : 0 < m) (a b : ℕ) : 0 < order n m a b := by
  unfold order
  split_ifs <;> omega

theorem spread (hT : T.Sound n m) (hn : 0 < n) (hm : 0 < m) (h : Flagged r n m) (x : A) :
    ∃ f : ℕ → A, ∀ y < T.size, ∀ a < 3, T.go a y < T.size ∧ f (T.go a y) = r a (f y) := by
  let f (y : ℕ) : A := (T.way y).foldr r x
  have main (c : ℕ) : ∀ y < T.size, ∀ a < 3, T.late y a = c → f (T.go a y) = r a (f y) := by
    induction c using Nat.strong_induction_on with
    | _ c ih =>
    intro y hy a ha hc
    have walk (k : ℕ) : ∀ a < 3, ∀ b < 3, ∀ u < T.size, T.safe c k a b u y = true →
        steps r k a b (f u) = f y := by
      induction k with
      | zero =>
        intro a _ b _ u _ h
        exact congrArg f (beq_iff_eq.mp h)
      | succ k ik =>
        intro a ha b hb u hu h
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        change steps r k b a (r a (f u)) = f y
        rw [← ih _ (of_decide_eq_true h1) u hu a ha rfl]
        exact ik b hb a ha _ (hT.2 u hu a ha).1 h2
    obtain ⟨hg,e | e | ⟨b,hb,ab,e⟩⟩ := hT.2 y hy a ha
    · change (T.way _).foldr r x = _
      rw [e]
      rfl
    · have : f y = r a (f (T.go a y)) := by
        change (T.way y).foldr r x = _
        rw [e]
        rfl
      rw [this,h.back a ha]
    · rw [hc] at e
      have w := walk _ b hb a ha _ hg e
      have p := order_pos hn hm a b
      have q := h.round b hb a ha ab.symm (f (T.go a y))
      have o : order n m b a = order n m a b := by unfold order; rw [add_comm]
      rw [o,show 2*order n m a b = (2*order n m a b-1)+1 by omega,steps_last,w,
        if_neg (by omega)] at q
      exact q.symm
  exact ⟨f,fun y hy a ha => ⟨(hT.2 y hy a ha).1,main _ y hy a ha rfl⟩⟩

/-- A system with as many flags as a sound table is a copy of it. -/
theorem copy [Finite A] (hT : T.Sound n m) (hn : 0 < n) (hm : 0 < m) (h : Flagged r n m) (x : A)
    (hc : Nat.card A = T.size) : ∃ f : Fin T.size ≃ A, ∀ y : Fin T.size, ∀ a, (ha : a < 3) →
      f ⟨T.go a y,(hT.2 y y.2 a ha).1⟩ = r a (f y) := by
  obtain ⟨f,hf⟩ := spread hT hn hm h x
  have onto : Surjective fun y : Fin T.size => f y := by
    refine Set.range_eq_univ.mp (h.joined _ ⟨_,⟨0,hT.1⟩,rfl⟩ ?_)
    rintro a ha _ ⟨y,rfl⟩
    exact ⟨⟨_,(hf y y.2 a ha).1⟩,(hf y y.2 a ha).2⟩
  haveI := Fintype.ofFinite A
  have bij : Bijective fun y : Fin T.size => f y :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,by rw [Fintype.card_fin,← hc,Nat.card_eq_fintype_card]⟩
  exact ⟨Equiv.ofBijective _ bij,fun y a ha => (hf y y.2 a ha).2⟩

/-- Two systems with the same numbers and as many flags as a sound table correspond. -/
theorem same {B : Type*} {s : ℕ → B → B} [Finite A] [Finite B] (hT : T.Sound n m) (hn : 0 < n) (hm : 0 < m)
    (h : Flagged r n m) (k : Flagged s n m) (x : A) (y : B) (hA : Nat.card A = T.size) (hB : Nat.card B = T.size) :
    ∃ f : A ≃ B, ∀ a < 3, ∀ x, f (r a x) = s a (f x) := by
  obtain ⟨f,hf⟩ := copy hT hn hm h x hA
  obtain ⟨g,hg⟩ := copy hT hn hm k y hB
  refine ⟨f.symm.trans g,fun a ha x => ?_⟩
  have := hf (f.symm x) a ha
  rw [f.apply_symm_apply] at this
  change g (f.symm _) = s a (g (f.symm x))
  rw [← this,f.symm_apply_apply,hg _ a ha]

end Atlas
end Kinsey.TopologyOfSurfaces.Chapter05.FlagTables
