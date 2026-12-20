import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter
open scoped Topology

variable {a b c x y m M d : ℝ} {f g : ℝ → ℝ}

-- Parenthesization of the increasing chain is immaterial. A point has no cells.
inductive Part : ℝ → ℝ → Type
  | point (x : ℝ) : Part x x
  | cell {x y : ℝ} (h : x < y) : Part x y
  | join {x y z : ℝ} (p : Part x y) (q : Part y z) : Part x z

def Part.le (p : Part a b) : a ≤ b := by
  induction p with
  | point => exact le_rfl
  | cell h => exact h.le
  | join _ _ l r => exact l.trans r

def single (h : a ≤ b) : Part a b :=
  if e : a = b then e ▸ Part.point a else .cell (lt_of_le_of_ne h e)

def Part.all : {a b : ℝ} → Part a b → (ℝ → ℝ → Prop) → Prop
  | _, _, .point _, _ => True
  | x, y, .cell _, r => r x y
  | _, _, .join p q, r => p.all r ∧ q.all r

def Part.sum : {a b : ℝ} → Part a b → (ℝ → ℝ → ℝ) → ℝ
  | _, _, .point _, _ => 0
  | x, y, .cell _, w => w x y * (y-x)
  | _, _, .join p q, w => p.sum w + q.sum w

def lo (f : ℝ → ℝ) (x y : ℝ) := sInf (f '' Icc x y)
def hi (f : ℝ → ℝ) (x y : ℝ) := sSup (f '' Icc x y)
def Part.L (p : Part a b) (f : ℝ → ℝ) := p.sum (lo f)
def Part.U (p : Part a b) (f : ℝ → ℝ) := p.sum (hi f)
def definition_5_1_1 (p : Part a b) (f : ℝ → ℝ) := (p.L f, p.U f)
abbrev ClosedCellDarbouxSums := @definition_5_1_1

def Bounds (f : ℝ → ℝ) (a b m M : ℝ) := ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M
def Bd (f : ℝ → ℝ) (a b : ℝ) := ∃ m M, Bounds f a b m M
theorem Bounds.sub (h : Bounds f a b m M) (l : a ≤ x) (r : y ≤ b) :
    Bounds f x y m M := fun _ e => h _ ⟨l.trans e.1,e.2.trans r⟩
theorem Bd.sub (h : Bd f a b) (l : a ≤ x) (r : y ≤ b) : Bd f x y := by
  obtain ⟨u,v,w⟩ := h
  exact ⟨u,v,w.sub l r⟩

theorem Bounds.extrema (h : Bounds f a b m M) (e : a ≤ b) :
    m ≤ lo f a b ∧ hi f a b ≤ M :=
  ⟨le_csInf ((nonempty_Icc.mpr e).image f) (by rintro _ ⟨x,hx,rfl⟩; exact (h x hx).1),
   csSup_le ((nonempty_Icc.mpr e).image f) (by rintro _ ⟨x,hx,rfl⟩; exact (h x hx).2)⟩

theorem Bd.localBounds (h : Bd f a b) : Bounds f a b (lo f a b) (hi f a b) := by
  obtain ⟨u,v,h⟩ := h
  intro t ht
  exact ⟨csInf_le ⟨u,by rintro _ ⟨x,hx,rfl⟩; exact (h x hx).1⟩ ⟨t,ht,rfl⟩,
    le_csSup ⟨v,by rintro _ ⟨x,hx,rfl⟩; exact (h x hx).2⟩ ⟨t,ht,rfl⟩⟩

theorem Part.test (p : Part a b) {r : ℝ → ℝ → Prop}
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → r x y) : p.all r := by
  induction p with
  | point => trivial
  | cell e => exact h _ _ le_rfl e le_rfl
  | join p q l r =>
    exact ⟨l fun x y u v w => h x y u v (w.trans q.le),
      r fun x y u v w => h x y (p.le.trans u) v w⟩

theorem Part.mono (p : Part a b) {v w : ℝ → ℝ → ℝ}
    (h : p.all fun x y => v x y ≤ w x y) : p.sum v ≤ p.sum w := by
  induction p with
  | point => exact le_rfl
  | cell e => exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr e.le)
  | join _ _ l r => exact add_le_add (l h.1) (r h.2)

theorem Part.const (p : Part a b) (k : ℝ) : p.sum (fun _ _ => k) = k * (b-a) := by
  induction p with
  | point => simp [sum]
  | cell => rfl
  | join _ _ l r => rw [sum,l,r]; ring

theorem p182_l03 (p : Part a b) :
    p.sum (fun _ _ => 1) = b-a ∧ p.U f - p.L f = p.sum (fun x y => hi f x y - lo f x y) := by
  refine ⟨by rw [p.const,one_mul],?_⟩
  induction p with
  | point => simp [Part.L,Part.U,Part.sum]
  | cell => exact (sub_mul _ _ _).symm
  | join p q l r => simp only [Part.L,Part.U,Part.sum] at *; linarith
abbrev WidthAndUnfilledArea := @p182_l03

theorem proposition_5_1_2 (h : Bounds f a b m M) (p : Part a b) :
    m*(b-a) ≤ p.L f ∧ p.L f ≤ p.U f ∧ p.U f ≤ M*(b-a) := by
  refine ⟨?_,?_,?_⟩
  · rw [← p.const m]
    exact p.mono (p.test fun _ _ l e r => ((h.sub l r).extrema e.le).1)
  · apply Part.mono
    apply Part.test
    intro x y l e r
    have t := Bd.localBounds (f := f) (a := x) (b := y) ⟨m,M,h.sub l r⟩ x (left_mem_Icc.mpr e.le)
    exact t.1.trans t.2
  · rw [← p.const M]
    exact p.mono (p.test fun _ _ l e r => ((h.sub l r).extrema e.le).2)
abbrev DarbouxSumBounds := @proposition_5_1_2

def lower (f : ℝ → ℝ) (a b : ℝ) := sSup (range fun p : Part a b => p.L f)
def upper (f : ℝ → ℝ) (a b : ℝ) := sInf (range fun p : Part a b => p.U f)
def definition_5_1_3 (f : ℝ → ℝ) (a b : ℝ) := (lower f a b, upper f a b)
abbrev DarbouxIntegrals := definition_5_1_3

theorem p182_l58 (h : Bd f a b) :
    BddAbove (range fun p : Part a b => p.L f) ∧ BddBelow (range fun p : Part a b => p.U f) ∧
    BddBelow (range fun p : Part a b => p.L f) ∧ BddAbove (range fun p : Part a b => p.U f) := by
  obtain ⟨m,M,h⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨M*(b-a),?_⟩
    rintro _ ⟨p,rfl⟩
    obtain ⟨_,l,r⟩ := proposition_5_1_2 h p
    exact l.trans r
  · refine ⟨m*(b-a),?_⟩
    rintro _ ⟨p,rfl⟩
    obtain ⟨l,r,_⟩ := proposition_5_1_2 h p
    exact l.trans r
  · exact ⟨m*(b-a),by rintro _ ⟨p,rfl⟩; exact (proposition_5_1_2 h p).1⟩
  · exact ⟨M*(b-a),by rintro _ ⟨p,rfl⟩; exact (proposition_5_1_2 h p).2.2⟩
abbrev RelevantBoundsForCompleteness := @p182_l58

theorem Bd.inside (h : Bd f a b) (p : Part a b) :
    p.L f ≤ lower f a b ∧ upper f a b ≤ p.U f :=
  ⟨le_csSup (p182_l58 h).1 ⟨p,rfl⟩,csInf_le (p182_l58 h).2.1 ⟨p,rfl⟩⟩

theorem remark_5_1_5 (e : EqOn f g (Icc a b)) :
    lower f a b = lower g a b ∧ upper f a b = upper g a b := by
  have t (p : Part a b) : p.L f = p.L g ∧ p.U f = p.U g := by
    induction p with
    | point => exact ⟨rfl,rfl⟩
    | cell h => simp [Part.L,Part.U,Part.sum,lo,hi,EqOn.image_eq e]
    | join p q l r =>
      obtain ⟨i,j⟩ := l (e.mono (Icc_subset_Icc le_rfl q.le))
      obtain ⟨k,h⟩ := r (e.mono (Icc_subset_Icc p.le le_rfl))
      exact ⟨congrArg₂ (· + ·) i k,congrArg₂ (· + ·) j h⟩
  unfold lower upper
  rw [show (fun p : Part a b => p.L f) = _ from funext fun p => (t p).1,
    show (fun p : Part a b => p.U f) = _ from funext fun p => (t p).2]
  exact ⟨rfl,rfl⟩
abbrev RestrictDarbouxData := @remark_5_1_5

def Part.avoids (p : Part a b) (t : ℝ) := p.all fun u v => ¬ (u < t ∧ t < v)
def Part.knots (p : Part a b) := {t | t ∈ Icc a b ∧ p.avoids t}
def definition_5_1_6 (p q : Part a b) := p.knots ⊆ q.knots
abbrev Refines := @definition_5_1_6

theorem Part.outside (p : Part a b) (t : ℝ) (ht : t ≤ a ∨ b ≤ t) : p.avoids t :=
  p.test fun _ _ l _ r h => by rcases ht with h'|h' <;> linarith [h.1,h.2]

theorem Part.join_knots (p : Part a b) (q : Part b c) :
    (p.join q).knots = p.knots ∪ q.knots := by
  ext t
  change (t ∈ Icc a c ∧ p.avoids t ∧ q.avoids t) ↔
    (t ∈ Icc a b ∧ p.avoids t) ∨ (t ∈ Icc b c ∧ q.avoids t)
  constructor
  · rintro ⟨⟨l,r⟩,u,v⟩
    exact (le_total t b).imp (fun e => ⟨⟨l,e⟩,u⟩) fun e => ⟨⟨e,r⟩,v⟩
  · rintro (⟨⟨l,r⟩,u⟩|⟨⟨l,r⟩,v⟩)
    · exact ⟨⟨l,r.trans q.le⟩,u,q.outside t (.inl r)⟩
    · exact ⟨⟨p.le.trans l,r⟩,p.outside t (.inr l),v⟩

theorem Part.cell_knots (h : a < b) : (Part.cell h).knots = {a,b} := by
  ext t
  simp only [knots,avoids,all,mem_setOf,mem_Icc,mem_insert_iff,mem_singleton_iff]
  grind

theorem Part.finite (p : Part a b) : p.knots.Finite := by
  induction p with
  | point x => exact (finite_singleton x).subset fun t h => mem_singleton_iff.mpr (le_antisymm h.1.2 h.1.1)
  | cell h => simp [cell_knots]
  | join _ _ l r => rw [join_knots]; exact l.union r

theorem p183_l53 :
    ∃ p q : Part 0 2, p.knots = {0,0.5,1,2} ∧
      q.knots = {0,0.2,0.5,1,1.5,1.75,2} ∧ Refines p q := by
  let c (x y : ℝ) (h : x < y) := Part.cell h
  refine ⟨((c 0 0.5 (by norm_num)).join (c 0.5 1 (by norm_num))).join (c 1 2 (by norm_num)),
    ((c 0 0.2 (by norm_num)).join (c 0.2 0.5 (by norm_num))).join
      (((c 0.5 1 (by norm_num)).join (c 1 1.5 (by norm_num))).join
        ((c 1.5 1.75 (by norm_num)).join (c 1.75 2 (by norm_num)))),?_⟩
  simp only [c,Refines,definition_5_1_6,Part.join_knots,Part.cell_knots]
  constructor
  · ext; simp <;> tauto
  constructor
  · ext; simp <;> tauto
  · intro t; simp <;> tauto
abbrev SixCellRefinement := p183_l53

theorem p183_l63 {n m : ℕ} (x : Fin (n+1) → ℝ) (y : Fin (m+1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (h : range x ⊆ range y) :
    ∃ k : Fin (n+1) → Fin (m+1), StrictMono k ∧ ∀ i, x i = y (k i) := by
  choose k hk using (fun i => show ∃ j, y j = x i from h ⟨i,rfl⟩)
  exact ⟨k,fun i j e => hy.lt_iff_lt.mp (by rw [hk,hk]; exact hx e),fun i => (hk i).symm⟩
abbrev IncreasingRefinementIndices := @p183_l63

theorem p183_l65_counterexample (n : ℕ) : ¬ ∃ i : Fin (n+1), i.val+1 = 0 := by
  rintro ⟨i,hi⟩; omega
abbrev InitialKnotHasNoPredecessor := p183_l65_counterexample

theorem p183_l65_corrected (x : ℕ → ℝ) (i n : ℕ) :
    ∑ j ∈ Finset.range n, (x (i+j+1)-x (i+j)) = x (i+n)-x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.add_succ, Nat.succ_eq_add_one]; ring
abbrev TelescopeConsecutiveWidths := p183_l65_corrected

theorem Part.insertKnot (p : Part a b) (h : x ∈ Icc a b) :
    ∃ q : Part a b, q.knots = insert x p.knots := by
  induction p with
  | point t =>
    have k : x ∈ (Part.point t).knots := ⟨h,trivial⟩
    exact ⟨_,(insert_eq_of_mem k).symm⟩
  | @cell a b e =>
    by_cases k : x ∈ (Part.cell e).knots
    · exact ⟨_,(insert_eq_of_mem k).symm⟩
    rw [cell_knots] at k
    have l : a < x := lt_of_le_of_ne h.1 (by intro w; exact k (by simp [w]))
    have r : x < b := lt_of_le_of_ne h.2 (by intro w; exact k (by simp [w]))
    refine ⟨(Part.cell l).join (.cell r),?_⟩
    rw [join_knots,cell_knots,cell_knots,cell_knots]
    ext; simp <;> tauto
  | @join a b c p q l r =>
    rcases le_total x b with i|i
    · obtain ⟨u,j⟩ := l ⟨h.1,i⟩
      exact ⟨u.join q,by rw [join_knots,j,join_knots]; ext; simp <;> tauto⟩
    obtain ⟨u,j⟩ := r ⟨i,h.2⟩
    exact ⟨p.join u,by rw [join_knots,j,join_knots]; ext; simp <;> tauto⟩

theorem Part.addKnots (p : Part a b) (s : Set ℝ) (hs : s.Finite) (k : s ⊆ Icc a b) :
    ∃ r : Part a b, r.knots = p.knots ∪ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨p,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨r,i⟩ := ih (fun t ht => k (mem_insert_of_mem _ ht))
    obtain ⟨u,j⟩ := r.insertKnot (k (mem_insert _ _))
    exact ⟨u,by rw [j,i]; ext; simp <;> tauto⟩

theorem Part.realization (e : a < b) (s : Set ℝ) :
    (∃ p : Part a b, p.knots = s) ↔ s.Finite ∧ s ⊆ Icc a b ∧ a ∈ s ∧ b ∈ s := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.finite,fun _ h => h.1,⟨⟨le_rfl,e.le⟩,p.outside a (.inl le_rfl)⟩,
      ⟨⟨e.le,le_rfl⟩,p.outside b (.inr le_rfl)⟩⟩
  rintro ⟨hs,k,i,j⟩
  obtain ⟨p,h⟩ := (Part.cell e).addKnots s hs k
  refine ⟨p,?_⟩
  rw [h,cell_knots]
  apply union_eq_self_of_subset_left
  exact insert_subset i (singleton_subset_iff.mpr j)

theorem p184_l82 (p q : Part a b) :
    ∃ r : Part a b, r.knots = p.knots ∪ q.knots ∧ Refines p r ∧ Refines q r := by
  obtain ⟨r,i⟩ := p.addKnots _ q.finite (fun _ h => h.1)
  exact ⟨r,i,by unfold Refines definition_5_1_6; rw [i]; exact subset_union_left,
    by unfold Refines definition_5_1_6; rw [i]; exact subset_union_right⟩
abbrev UnionRefinesBoth := @p184_l82

end Lebl.BasicAnalysis1.Chapter05
