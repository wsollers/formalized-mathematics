import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical

variable {I J K : Set ℝ} {x y a b : ℝ} {P Q : Finset (Set ℝ)}

def definition_11_1_1 (I : Set ℝ) := ∀ x ∈ I, ∀ y ∈ I, x < y → Icc x y ⊆ I
abbrev ConnectedOnLine := definition_11_1_1

theorem connectedBridge : ConnectedOnLine I ↔ I.OrdConnected := by
  refine ⟨fun h => ordConnected_iff.mpr fun x hx y hy l => ?_, fun h _ u _ v _ => h.out u v⟩
  rcases l.eq_or_lt with rfl | k
  · simpa using hx
  exact h x hx y hy k

theorem examples_11_1_3 :
    ConnectedOnLine (Icc 1 2) ∧ ConnectedOnLine (Ioo 1 2) ∧
    ¬ ConnectedOnLine (Icc 1 2 ∪ Icc 3 4) ∧ ConnectedOnLine univ ∧
    ConnectedOnLine ∅ ∧ ConnectedOnLine {3} := by
  refine ⟨connectedBridge.mpr ordConnected_Icc, connectedBridge.mpr ordConnected_Ioo,
    fun h => ?_, connectedBridge.mpr ordConnected_univ, connectedBridge.mpr ordConnected_empty,
    connectedBridge.mpr ordConnected_singleton⟩
  have := h 2 (by norm_num) 3 (by norm_num) (by norm_num) (show (5/2:ℝ) ∈ Icc 2 3 by norm_num)
  norm_num at this
abbrev IntervalConnectivityExamples := examples_11_1_3

structure Box (I : Set ℝ) : Prop where
  lo : BddBelow I
  hi : BddAbove I
  mid : I.OrdConnected

def Edges (I : Set ℝ) (a b : ℝ) := a ≤ b ∧ Ioo a b ⊆ I ∧ I ⊆ Icc a b

theorem Box.bounds (h : Box I) : I ⊆ Icc (sInf I) (sSup I) :=
  subset_Icc_csInf_csSup h.lo h.hi

theorem exercise_11_1_1_hint (h : Box I) (n : I.Nonempty) : Edges I (sInf I) (sSup I) := by
  refine ⟨csInf_le_csSup n h.lo h.hi, ?_, h.bounds⟩
  intro z hz
  obtain ⟨u,m,l⟩ := exists_lt_of_csInf_lt n hz.1
  obtain ⟨v,k,r⟩ := exists_lt_of_lt_csSup n hz.2
  exact h.mid.out m k ⟨l.le,r.le⟩
abbrev InteriorOfBoundHull := @exercise_11_1_1_hint

theorem Edges.forms (e : Edges I a b) :
    I = Icc a b ∨ I = Ico a b ∨ I = Ioc a b ∨ I = Ioo a b := by
  have l (t : ℝ) : t ∈ Ioo a b → t ∈ I := fun m => e.2.1 m
  have r (t : ℝ) : t ∈ I → t ∈ Icc a b := fun m => e.2.2 m
  by_cases u : a ∈ I <;> by_cases v : b ∈ I
  · left; ext t; specialize l t; specialize r t; simp only [mem_Icc,mem_Ioo] at l r ⊢; grind
  · right; left; ext t; specialize l t; specialize r t; simp only [mem_Icc,mem_Ioo,mem_Ico] at l r ⊢; grind
  · right; right; left; ext t; specialize l t; specialize r t; simp only [mem_Icc,mem_Ioo,mem_Ioc] at l r ⊢; grind
  · right; right; right; ext t; specialize l t; specialize r t; simp only [mem_Icc,mem_Ioo] at l r ⊢; grind

theorem boxCC : Box (Icc a b) := ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩
theorem boxCO : Box (Ico a b) := ⟨bddBelow_Ico,bddAbove_Ico,ordConnected_Ico⟩
theorem boxOC : Box (Ioc a b) := ⟨bddBelow_Ioc,bddAbove_Ioc,ordConnected_Ioc⟩
theorem boxOO : Box (Ioo a b) := ⟨bddBelow_Ioo,bddAbove_Ioo,ordConnected_Ioo⟩
theorem boxPt : Box {a} := by simpa using (boxCC (a := a) (b := a))
theorem boxEmpty : Box ∅ := by simpa using (boxOO (a := 0) (b := 0))

theorem lemma_11_1_4 :
    (BddBelow I ∧ BddAbove I ∧ ConnectedOnLine I) ↔
    ∃ a b : ℝ, a ≤ b ∧ (I = Icc a b ∨ I = Ico a b ∨ I = Ioc a b ∨ I = Ioo a b) := by
  rw [connectedBridge]
  constructor
  · rintro ⟨l,r,c⟩
    rcases I.eq_empty_or_nonempty with e|n
    · exact ⟨0,0,le_rfl,.inr (.inr (.inr (by simp [e])))⟩
    have t := exercise_11_1_1_hint ⟨l,r,c⟩ n
    exact ⟨_,_,t.1,t.forms⟩
  · rintro ⟨a,b,_,e⟩
    have h : Box I := by rcases e with rfl|rfl|rfl|rfl; exact boxCC; exact boxCO; exact boxOC; exact boxOO
    exact ⟨h.lo,h.hi,h.mid⟩
abbrev BoundedIntervalCharacterization := @lemma_11_1_4
abbrev exercise_11_1_1 := @lemma_11_1_4
abbrev ClassifyIntervalsByEnds := @exercise_11_1_1

theorem remark_11_1_5 : Icc (2 : ℝ) 2 = {2} ∧ Box {2} ∧ Box ∅ := ⟨Icc_self _, boxPt,boxEmpty⟩
abbrev DegenerateIntervals := remark_11_1_5

theorem Box.cut (i : Box I) (s : J ⊆ I) (c : J.OrdConnected) : Box J :=
  ⟨i.lo.mono s,i.hi.mono s,c⟩

theorem exercise_11_1_2_hint :
    (BddBelow I → BddAbove I → BddBelow (I ∩ J) ∧ BddAbove (I ∩ J)) ∧
    (I.OrdConnected → J.OrdConnected → (I ∩ J).OrdConnected) :=
  ⟨fun l r => ⟨l.mono inter_subset_left,r.mono inter_subset_left⟩,fun h k => h.inter k⟩
abbrev IntersectBoundsAndConvexity := @exercise_11_1_2_hint

theorem corollary_11_1_6 (i : Box I) (j : Box J) : Box (I ∩ J) :=
  i.cut inter_subset_left (i.mid.inter j.mid)
abbrev IntersectIntervals := @corollary_11_1_6
theorem Box.inter (i : Box I) (j : Box J) : Box (I ∩ J) := corollary_11_1_6 i j
abbrev exercise_11_1_2 := @corollary_11_1_6
abbrev IntervalIntersectionProof := @exercise_11_1_2

theorem example_11_1_7 :
    Icc (2 : ℝ) 4 ∩ Icc 4 6 = {4} ∧ Ioo (2 : ℝ) 4 ∩ Ioo 4 6 = ∅ := by
  constructor <;> ext x <;> simp <;> grind
abbrev TouchingIntervals := example_11_1_7

def definition_11_8_1 (α : ℝ → ℝ) (I : Set ℝ) := α (sSup I) - α (sInf I)
abbrev inc := definition_11_8_1
abbrev StieltjesIncrement := definition_11_8_1
def definition_11_1_8 := inc id
abbrev width := definition_11_1_8
abbrev IntervalLength := definition_11_1_8

@[simp] theorem inc_empty (α : ℝ → ℝ) : inc α ∅ = 0 := by simp [inc,definition_11_8_1]
@[simp] theorem inc_pt (α : ℝ → ℝ) (a : ℝ) : inc α {a} = 0 := by simp [inc,definition_11_8_1]

theorem Edges.ends (e : Edges I a b) (n : I.Nonempty) : sInf I = a ∧ sSup I = b := by
  have l : BddBelow I := ⟨a,fun _ m => (e.2.2 m).1⟩
  have r : BddAbove I := ⟨b,fun _ m => (e.2.2 m).2⟩
  have h := le_csInf n (show a ∈ lowerBounds I from fun _ m => (e.2.2 m).1)
  have k := csSup_le n (show b ∈ upperBounds I from fun _ m => (e.2.2 m).2)
  rcases e.1.eq_or_lt with rfl | d
  · have := csInf_le_csSup n l r
    constructor <;> linarith
  · exact ⟨le_antisymm ((csInf_le_csInf l (nonempty_Ioo.mpr d) e.2.1).trans_eq (csInf_Ioo d)) h,
      le_antisymm k ((csSup_Ioo d).symm.trans_le (csSup_le_csSup r (nonempty_Ioo.mpr d) e.2.1))⟩

theorem Edges.value (e : Edges I a b) (α : ℝ → ℝ) : inc α I = α b - α a := by
  rcases I.eq_empty_or_nonempty with rfl|n
  · have z := e.1.eq_or_lt.resolve_right fun h => (nonempty_Ioo.mpr h).mono e.2.1 |>.ne_empty rfl
    simp [z]
  obtain ⟨l,r⟩ := e.ends n
  simp [inc,definition_11_8_1,l,r]

theorem edgeCC (h : a ≤ b) : Edges (Icc a b) a b := ⟨h,Ioo_subset_Icc_self,Subset.rfl⟩
theorem edgeCO (h : a ≤ b) : Edges (Ico a b) a b := ⟨h,Ioo_subset_Ico_self,Ico_subset_Icc_self⟩
theorem edgeOC (h : a ≤ b) : Edges (Ioc a b) a b := ⟨h,Ioo_subset_Ioc_self,Ioc_subset_Icc_self⟩
theorem edgeOO (h : a ≤ b) : Edges (Ioo a b) a b := ⟨h,Subset.rfl,Ioo_subset_Icc_self⟩

theorem example_11_1_9 : width (Icc 3 5) = 2 ∧ width (Ioo 3 5) = 2 ∧
    width {5} = 0 ∧ width ∅ = 0 := by
  unfold width definition_11_1_8
  rw [(edgeCC (show (3:ℝ) ≤ 5 by norm_num)).value, (edgeOO (show (3:ℝ) ≤ 5 by norm_num)).value]
  norm_num
abbrev LengthExamples := example_11_1_9

structure Part (I : Set ℝ) (P : Finset (Set ℝ)) : Prop where
  base : Box I
  cell : ∀ J ∈ P, Box J
  sub : ∀ J ∈ P, J ⊆ I
  cover : ∀ x ∈ I, ∃ J ∈ P, x ∈ J
  unique : ∀ J ∈ P, ∀ K ∈ P, ∀ x ∈ J, x ∈ K → J = K

abbrev definition_11_1_10 := Part
abbrev IntervalPartition := definition_11_1_10
theorem remark_11_1_11 (p : Part I P) :
    (↑P : Set (Set ℝ)).Finite ∧ ∀ x ∈ I, ∃! J, J ∈ P ∧ x ∈ J := by
  refine ⟨P.finite_toSet, fun x m => ?_⟩
  obtain ⟨J,j,k⟩ := p.cover x m
  exact ⟨J,⟨j,k⟩,fun K h => p.unique K h.1 J j x h.2 k⟩
abbrev FiniteSetOfSets := @remark_11_1_11

theorem Part.one (i : Box I) : Part I {I} := by
  refine ⟨i,?_,?_,fun x m => ⟨I,Finset.mem_singleton_self _,m⟩,?_⟩
  · simpa using i
  · simp
  intro J j K k _ _ _
  exact (Finset.mem_singleton.mp j).trans (Finset.mem_singleton.mp k).symm

theorem p287_l04 (p : Part I ∅) : I = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  simpa using p.cover x h
abbrev EmptyPartitionForcesEmpty := @p287_l04
theorem p287_l06 (p : Part I {J}) : J = I := by
  exact Subset.antisymm (p.sub J (by simp)) (fun x h => by simpa using p.cover x h)
abbrev OnlyCellEqualsDomain := @p287_l06
theorem p287_l12 (p : Part I P) (h : I.Subsingleton) (j : J ∈ P) :
    J.Subsingleton ∧ ∀ α, inc α J = 0 := by
  have s : J.Subsingleton := fun ⦃x⦄ hx ⦃y⦄ hy => h (p.sub J j hx) (p.sub J j hy)
  refine ⟨s,fun α => ?_⟩
  rcases J.eq_empty_or_nonempty with rfl|⟨t,m⟩
  · exact inc_empty _
  rw [s.eq_singleton_of_mem m,inc_pt]
abbrev DegenerateCells := @p287_l12

theorem Part.last (p : Part I P) (n : I.Nonempty) :
    ∃ K ∈ P, K.Nonempty ∧ sSup K = sSup I ∧ (sSup I ∈ I → sSup I ∈ K) := by
  by_cases h : sSup I ∈ I
  · obtain ⟨K,k,m⟩ := p.cover _ h
    exact ⟨K,k,⟨_,m⟩,le_antisymm (csSup_le_csSup p.base.hi ⟨_,m⟩ (p.sub K k))
      (le_csSup (p.cell K k).hi m), fun _ => m⟩
  obtain ⟨J,j,m⟩ := p.cover _ n.some_mem
  obtain ⟨K,k,t⟩ := Finset.exists_max_image (P.filter Set.Nonempty) sSup
    ⟨J,Finset.mem_filter.mpr ⟨j,_,m⟩⟩
  obtain ⟨u,v⟩ := Finset.mem_filter.mp k
  refine ⟨K,u,v,le_antisymm (csSup_le_csSup p.base.hi v (p.sub K u))
    (csSup_le n fun x hx => ?_),fun e => (h e).elim⟩
  obtain ⟨L,l,r⟩ := p.cover _ hx
  exact (le_csSup (p.cell L l).hi r).trans (t L (Finset.mem_filter.mpr ⟨l,x,r⟩))

theorem openLast (j : Box J) (n : J.Nonempty) (s : J ⊆ Ico a b) (r : sSup J = b) :
    ∃ c ∈ Icc a b, J = Ioo c b ∨ J = Ico c b := by
  have e := exercise_11_1_1_hint j n
  rw [r] at e
  refine ⟨_,⟨le_csInf n fun x h => (s h).1,e.1⟩,?_⟩
  have z : b ∉ J := fun m => lt_irrefl _ (s m).2
  rcases e.forms with eq|eq|eq|eq
  · exact (z (eq.symm ▸ right_mem_Icc.mpr e.1)).elim
  · exact .inr eq
  · have d := nonempty_Ioc.mp (eq ▸ n)
    exact (z (eq.symm ▸ right_mem_Ioc.mpr d)).elim
  exact .inl eq

theorem exercise_11_1_3_hint (j : Box J) (s : J ⊆ Ico a b) (h : a < b)
    (k : ¬ ∃ c ∈ Icc a b, J = Ioo c b ∨ J = Ico c b) : sSup J < b := by
  have n : J.Nonempty := by
    by_contra t
    exact k ⟨b,right_mem_Icc.mpr h.le,.inl (by simp [not_nonempty_iff_eq_empty.mp t])⟩
  exact (csSup_le n (fun _ m => (s m).2.le)).lt_of_ne fun e => k (openLast j n s e)
abbrev MissingRightEndStrictBound := @exercise_11_1_3_hint

theorem exercise_11_1_3 (p : Part I P) (h : a < b) (f : I = Ioo a b ∨ I = Ico a b) :
    ∃ J ∈ P, ∃ c ∈ Icc a b, J = Ioo c b ∨ J = Ico c b := by
  have e : Edges I a b := f.elim (fun r => r.symm ▸ edgeOO h.le) (fun r => r.symm ▸ edgeCO h.le)
  have s : I ⊆ Ico a b := by rcases f with rfl|rfl; exact Ioo_subset_Ico_self; exact Subset.rfl
  have n := (nonempty_Ioo.mpr h).mono e.2.1
  obtain ⟨J,j,_,r,_⟩ := p.last n
  refine ⟨J,j,Classical.byContradiction fun k => ?_⟩
  exact (exercise_11_1_3_hint (p.cell J j) ((p.sub J j).trans s) h k).ne (r.trans (e.ends n).2)
abbrev FinalRightOpenCell := @exercise_11_1_3

theorem p287_l16 (i : Box I) (j : Box J) (s : J ⊆ I) (n : J.Nonempty)
    (r : sSup J = sSup I) (b : sSup I ∈ I → sSup I ∈ J) :
    Box (I \ J) ∧ Edges (I \ J) (sInf I) (sInf J) ∧
    ∀ α, inc α I = inc α J + inc α (I \ J) := by
  have m := n.mono s
  have u := exercise_11_1_1_hint i m
  have v := exercise_11_1_1_hint j n
  rw [r] at v
  have k (x : ℝ) (h : x ∈ I \ J) : x ≤ sInf J := by
    by_contra! t
    rcases (i.bounds h.1).2.eq_or_lt with e|l
    · exact h.2 (e.symm ▸ b (e ▸ h.1))
    exact h.2 (v.2.1 ⟨t,l⟩)
  have e : Edges (I \ J) (sInf I) (sInf J) := by
    refine ⟨csInf_le_csInf i.lo n s,fun x hx => ?_,fun x hx => ⟨(i.bounds hx.1).1,k x hx⟩⟩
    exact ⟨u.2.1 ⟨hx.1,hx.2.trans_le v.1⟩,fun z => hx.2.not_ge (j.bounds z).1⟩
  refine ⟨i.cut sdiff_subset (ordConnected_of_Ioo fun x hx y hy _ z hz =>
    ⟨i.mid.out hx.1 hy.1 ⟨hz.1.le,hz.2.le⟩,fun t => (hz.2.trans_le (k _ hy)).not_ge
      (j.bounds t).1⟩),e,fun α => ?_⟩
  rw [u.value,v.value,e.value]; ring
abbrev RemoveRightmostCell := @p287_l16

theorem p287_l24 (p : Part I P) (j : J ∈ P) (h : Box (I \ J)) : Part (I \ J) (P.erase J) := by
  refine ⟨h,fun K k => p.cell K (Finset.mem_erase.mp k).2,?_,?_,
    fun A a B b => p.unique A (Finset.mem_erase.mp a).2 B (Finset.mem_erase.mp b).2⟩
  · intro K k x m
    obtain ⟨u,v⟩ := Finset.mem_erase.mp k
    exact ⟨p.sub K v m,fun z => u (p.unique K v J j x m z)⟩
  intro x m
  obtain ⟨K,k,t⟩ := p.cover _ m.1
  exact ⟨K,Finset.mem_erase.mpr ⟨fun e => m.2 (e ▸ t),k⟩,t⟩
abbrev ErasePartitionCell := @p287_l24

theorem lemma_11_8_4 (p : Part I P) (α : ℝ → ℝ) : inc α I = ∑ J ∈ P, inc α J := by
  induction P using Finset.strongInductionOn generalizing I with
  | _ P ih =>
    rcases I.eq_empty_or_nonempty with rfl|n
    · rw [inc_empty]
      exact (Finset.sum_eq_zero fun J j => (p287_l12 p subsingleton_empty j).2 α).symm
    obtain ⟨J,j,m,r,b⟩ := p.last n
    obtain ⟨t,_,e⟩ := p287_l16 p.base (p.cell J j) (p.sub J j) m r b
    rw [e α, ih _ (Finset.erase_ssubset j) (p287_l24 p j t), Finset.add_sum_erase _ _ j]
abbrev AddIncrementsOverPartition := @lemma_11_8_4

theorem theorem_11_1_13 (p : Part I P) {n : ℕ} (_ : P.card = n) :
    width I = ∑ J ∈ P, width J := lemma_11_8_4 p id
abbrev AddIntervalLengths := @theorem_11_1_13

def definition_11_1_14 (Q P : Finset (Set ℝ)) := ∀ J ∈ Q, ∃ K ∈ P, J ⊆ K
abbrev Finer := definition_11_1_14
def definition_11_1_16 (P Q : Finset (Set ℝ)) := (P ×ˢ Q).image fun p => p.1 ∩ p.2
abbrev Common := definition_11_1_16

@[simp] theorem memCommon : J ∈ Common P Q ↔ ∃ K ∈ P, ∃ L ∈ Q, K ∩ L = J := by
  simp [Common,definition_11_1_16,Finset.mem_image,Finset.mem_product]
  aesop

theorem lemma_11_1_18 (p : Part I P) (q : Part I Q) :
    Part I (Common P Q) ∧ Finer (Common P Q) P ∧ Finer (Common P Q) Q := by
  refine ⟨⟨p.base,?_,?_,?_,?_⟩,?_,?_⟩
  · intro J j; obtain ⟨K,k,L,l,rfl⟩ := memCommon.mp j; exact (p.cell K k).inter (q.cell L l)
  · intro J j; obtain ⟨K,k,L,l,rfl⟩ := memCommon.mp j; exact inter_subset_left.trans (p.sub K k)
  · intro x h
    obtain ⟨J,j,u⟩ := p.cover x h
    obtain ⟨K,k,v⟩ := q.cover x h
    exact ⟨_,memCommon.mpr ⟨J,j,K,k,rfl⟩,u,v⟩
  · intro J j K k
    obtain ⟨A,a,B,b,rfl⟩ := memCommon.mp j
    obtain ⟨C,c,D,d,rfl⟩ := memCommon.mp k
    intro x u v
    rw [p.unique A a C c x u.1 v.1,q.unique B b D d x u.2 v.2]
  · intro J j; obtain ⟨K,k,L,l,rfl⟩ := memCommon.mp j; exact ⟨K,k,inter_subset_left⟩
  intro J j; obtain ⟨K,k,L,l,rfl⟩ := memCommon.mp j; exact ⟨L,l,inter_subset_right⟩
abbrev CommonRefinementLaws := @lemma_11_1_18
abbrev exercise_11_1_4 := @lemma_11_1_18
abbrev RefineByIntersections := @exercise_11_1_4

end Tao.Analysis1.Chapter11
