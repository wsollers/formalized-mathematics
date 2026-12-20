import Lebl.BasicAnalysis1.Chapter02.SeriesExercises

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x : Sequence} {a : ℝ}

def p102_l23 (x : Sequence) (σ : Equiv.Perm ℕ) := x ∘ σ
abbrev Rearrange := p102_l23
theorem unconditional (h : absolute x) (t : OrderedSum x a) : HasSum x a :=
  (hasSum_iff_tendsto_nat_of_summable_norm (absoluteBridge.mp h).norm).mpr t
theorem proposition_2_6_3 (h : absolute x) (t : OrderedSum x a) (σ : Equiv.Perm ℕ) :
    absolute (Rearrange x σ) ∧ OrderedSum (Rearrange x σ) a := by
  have s := σ.hasSum_iff.mpr (unconditional h t)
  exact ⟨absoluteBridge.mpr s.summable,s.tendsto_sum_nat⟩
abbrev AbsoluteRearrangement := @proposition_2_6_3

theorem p102_l62 (σ : Equiv.Perm ℕ) (m : ℕ) :
    ∃ k, ∀ n ≥ k, ∀ i < m, ∃ j < n, σ j = i := by
  let b := (Finset.range m).sup σ.symm
  refine ⟨b+1,fun n hn i hi => ⟨σ.symm i,?_,σ.apply_symm_apply i⟩⟩
  have t : σ.symm i ≤ b := Finset.le_sup (f := σ.symm) (Finset.mem_range.mpr hi)
  omega
abbrev FinitePrefixCapture := p102_l62

namespace Walk

-- Each phase consumes unused indices of one sign, in order, to cross a target.
def dir (k : ℕ) : ℝ := if k%2 = 0 then 1 else -1
def good (x : Sequence) (k i : ℕ) : Prop := if k%2 = 0 then 0 ≤ x i else x i < 0
def mass (x : Sequence) (k i : ℕ) := |x i| + dir k*x i
def crossed (k : ℕ) (s t : ℝ) := if k%2 = 0 then t < s else s ≤ t
theorem massPos (x : Sequence) (k i : ℕ) : 0 ≤ mass x k i := by
  unfold mass dir; split <;> linarith [le_abs_self (x i),neg_le_abs (x i)]
theorem zeroOff {i k} (h : ¬good x k i) : mass x k i = 0 := by
  unfold good at h
  unfold mass dir
  split <;> rename_i e <;> simp [e] at h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg h]; ring
theorem unboundedMass (h : Conditional x) (k : ℕ) (B : ℝ) :
    ∃ n, B < prefixSum (mass x k) n := by
  by_contra! q
  obtain ⟨a,t⟩ := h.1
  obtain ⟨b,u⟩ := (proposition_2_5_13 (massPos x k)).mpr
    ⟨B,by rintro _ ⟨i,rfl⟩; exact q i⟩
  have e : (fun i => mass x k i + (-dir k)*x i) = fun i => |x i| := by
    ext i; unfold mass; ring
  exact h.2 ⟨_,by rw [← e]; exact addOrdered u (scaleOrdered _ t)⟩

theorem available (h : Conditional x) (k : ℕ) (S : Finset ℕ) :
    ∃ i, i ∉ S ∧ good x k i := by
  obtain ⟨n,u⟩ := unboundedMass h k (∑ i ∈ S, mass x k i)
  by_contra! f
  apply u.not_ge
  calc
    _ ≤ ∑ i ∈ Finset.range n ∪ S, mass x k i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun i _ _ => massPos x k i)
    _ = _ := (Finset.sum_subset Finset.subset_union_right
      (fun i _ e => zeroOff (f i e))).symm

variable (h : Conditional x) (T : Sequence)
open Classical in
def pick (k : ℕ) (S : Finset ℕ) := Nat.find (available h k S)
open Classical in
theorem spec (k : ℕ) (S : Finset ℕ) :
    pick h k S ∉ S ∧ good x k (pick h k S) ∧
    ∀ i, i ∉ S → good x k i → pick h k S ≤ i := by
  have g := Nat.find_spec (available h k S)
  exact ⟨g.1,g.2,fun i u v => Nat.find_min' _ ⟨u,v⟩⟩

open Classical in
def run : ℕ → Finset ℕ × ℕ
  | 0 => (∅,0)
  | n+1 =>
    let z := run n
    let s := insert (pick h z.2 z.1) z.1
    (s, if crossed z.2 (∑ i ∈ s, x i) (T z.2) then z.2+1 else z.2)
abbrev used (n : ℕ) := (run h T n).1
abbrev phase (n : ℕ) := (run h T n).2
abbrev order (n : ℕ) := pick h (phase h T n) (used h T n)
abbrev total (n : ℕ) := ∑ i ∈ used h T n, x i
theorem insertStep (n : ℕ) :
    used h T (n+1) = insert (order h T n) (used h T n) := rfl
theorem step (n : ℕ) : total h T (n+1) = total h T n + x (order h T n) := by
  unfold total; rw [insertStep,Finset.sum_insert (spec h _ _).1,add_comm]
theorem asPrefix (n : ℕ) : prefixSum (x ∘ order h T) n = total h T n := by
  induction n with
  | zero => simp [prefixSum,total,used,run]
  | succ n ih => rw [remark_2_5_3,ih,step]; rfl
open Classical in
theorem phaseStep (n : ℕ) : phase h T (n+1) =
    if crossed (phase h T n) (total h T (n+1)) (T (phase h T n))
      then phase h T n + 1 else phase h T n := rfl
theorem image (n i : ℕ) : i ∈ used h T n ↔ ∃ j < n, order h T j = i := by
  induction n with
  | zero => simp [used,run]
  | succ n ih =>
    rw [insertStep,Finset.mem_insert,ih]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨j,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|l
      · exact .inl rfl
      · exact .inr ⟨j,l,rfl⟩
theorem injective : Function.Injective (order h T) := by
  have d (i j : ℕ) (l : i < j) : order h T i ≠ order h T j :=
    fun e => (spec h (phase h T j) (used h T j)).1
      ((image h T j _).mpr ⟨i,l,e⟩)
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (d i j l e).elim
  · exact l
  · exact (d j i l e.symm).elim
theorem escapes : Tendsto (order h T) atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using (injective h T).tendsto_cofinite

theorem advances (k N : ℕ) (start : phase h T N = k) :
    ∃ n ≥ N, phase h T n = k ∧ phase h T (n+1) = k+1 ∧ crossed k (total h T (n+1)) (T k) := by
  classical
  by_contra bad
  have frozen (n : ℕ) (l : N ≤ n) : phase h T n = k := by
    induction n,l using Nat.le_induction with
    | base => exact start
    | succ n l ih =>
      rw [phaseStep,ih]
      split
      · rename_i e
        exact (bad ⟨n,l,ih,by rw [phaseStep,ih,if_pos e],e⟩).elim
      · rfl
  have gain (n : ℕ) (l : N ≤ n) :
      (∑ i ∈ used h T n, mass x k i) =
      (∑ i ∈ used h T N, mass x k i) + 2*dir k*(total h T n-total h T N) := by
    induction n,l using Nat.le_induction with
    | base => ring
    | succ n l ih =>
      have g : good x k (order h T n) := by
        rw [← frozen n l]; exact (spec h _ _).2.1
      have a : mass x k (order h T n) = 2*dir k*x (order h T n) := by
        unfold mass dir; unfold good at g
        split <;> rename_i e <;> simp [e] at g
        · rw [abs_of_nonneg g]; ring
        · rw [abs_of_neg g]; ring
      rw [insertStep,Finset.sum_insert (spec h _ _).1,ih,step,a]; ring
  obtain ⟨m,hm⟩ := unboundedMass h k ((∑ i ∈ used h T N, mass x k i) +
    2*dir k*(T k-total h T N))
  obtain ⟨n,ln,hn⟩ := ((eventually_gt_atTop N).and
    ((escapes h T).eventually (eventually_ge_atTop m))).exists
  have bound : prefixSum (mass x k) m ≤ ∑ i ∈ used h T n, mass x k i := by
    calc
      _ ≤ ∑ i ∈ Finset.range m ∪ used h T n, mass x k i :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun i _ _ => massPos x k i)
      _ = _ := by
        symm; apply Finset.sum_subset Finset.subset_union_right
        intro i hi ne
        apply zeroOff
        intro g
        have l := Finset.mem_range.mp ((Finset.mem_union.mp hi).resolve_right ne)
        have q : good x (phase h T n) i := by rw [frozen _ ln.le]; exact g
        exact l.not_ge (hn.trans ((spec h _ _).2.2 i ne q))
  rw [gain n ln.le] at bound
  have pass : crossed k (total h T n) (T k) := by
    unfold crossed; unfold dir at hm bound
    split <;> rename_i e <;> simp [e] at hm bound <;> linarith
  cases n with
  | zero => omega
  | succ n =>
    have q := frozen n (by omega)
    exact bad ⟨n,by omega,q,by rw [phaseStep,q,if_pos pass],pass⟩

theorem hits (k : ℕ) : ∃ n ≥ k, phase h T n = k ∧
    phase h T (n+1) = k+1 ∧ crossed k (total h T (n+1)) (T k) := by
  induction k with
  | zero => exact advances h T 0 0 rfl
  | succ k ih =>
    obtain ⟨n,l,_,e,_⟩ := ih
    obtain ⟨m,g,t⟩ := advances h T _ _ e
    exact ⟨m,by omega,t⟩
theorem surjective : Function.Surjective (order h T) := by
  intro i
  obtain ⟨M,t⟩ := eventually_atTop.mp ((escapes h T).eventually (eventually_gt_atTop i))
  let k := if 0 ≤ x i then 2*M else 2*M+1
  have l : M ≤ k := by unfold k; split <;> omega
  obtain ⟨n,g,e,_⟩ := hits h T k
  have q : good x (phase h T n) i := by
    rw [e]; by_cases p : 0 ≤ x i <;> simp [good,k,p] <;> linarith
  by_cases u : i ∈ used h T n
  · obtain ⟨j,_,a⟩ := (image h T _ _).mp u; exact ⟨j,a⟩
  · exact ((t n (l.trans g)).not_ge ((spec h _ _).2.2 i u q)).elim
def perm := Equiv.ofBijective (order h T) ⟨injective h T,surjective h T⟩

theorem fixed (a : ℝ) : OrderedSum (Rearrange x (perm h (fun _ => a))) a := by
  let C : Sequence := fun _ => a
  have d (n : ℕ) : (phase h C (n+1)%2 = 0 ↔ total h C (n+1) ≤ a) := by
    rw [phaseStep]; unfold crossed; rw [show C (phase h C n) = a from rfl]
    by_cases e : phase h C n % 2 = 0
    · have l : (phase h C n+1)%2 = 1 := by omega
      by_cases u : a < total h C (n+1)
      · simp [e,l,u,u.not_ge]
      · simp [e,u,le_of_not_gt u]
    · have g : phase h C n % 2 = 1 := by omega
      have l : (phase h C n+1)%2 = 0 := by omega
      by_cases u : total h C (n+1) ≤ a <;> simp [g,l,u]
  have q (n : ℕ) : (phase h C n%2 = 0 → 0 ≤ x (order h C n)) ∧
      (phase h C n%2 ≠ 0 → x (order h C n) < 0) := by
    have g : good x (phase h C n) (order h C n) := (spec h _ _).2.1
    constructor <;> intro l <;> simpa [good,l] using g
  apply definition_2_1_2.mpr
  intro ε p
  obtain ⟨M,b⟩ := definition_2_1_2.mp ((proposition_2_5_9 h.1).comp (escapes h C)) ε p
  obtain ⟨n,l,e,_,u⟩ := hits h C (2*(M+1))
  have t (i : ℕ) (g : M ≤ i) : -ε < x (order h C i) ∧ x (order h C i) < ε := by
    simpa [Function.comp_def,abs_lt] using b i g
  have dirN (i : ℕ) (g : 0 < i) : phase h C i%2 = 0 ↔ total h C i ≤ a := by
    cases i with
    | zero => omega
    | succ i => exact d i
  refine ⟨n+1,fun j hj => ?_⟩
  change |prefixSum (x ∘ order h C) j-a| < ε
  rw [asPrefix,abs_lt]
  induction j,hj using Nat.le_induction with
  | base =>
    have z := (dirN n (by omega)).mp (by omega)
    have b' : a < total h C (n+1) := by simpa [crossed,C] using u
    rw [step] at b' ⊢; have := t n (by omega); constructor <;> linarith
  | succ j g ih =>
    rw [step]; have := t j (by omega)
    by_cases f : total h C j ≤ a
    · have := (q j).1 ((dirN j (by omega)).mpr f); constructor <;> linarith
    · have := (q j).2 (mt (dirN j (by omega)).mp f); constructor <;> linarith

def wide : Sequence := fun k => dir k * idx k
theorem everyLimit (a : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (fun i => total h wide (φ i + 1)) a := by
  have above (N : ℕ) : ∃ n ≥ N, a < total h wide (n+1) := by
    obtain ⟨k,l,g⟩ := ((eventually_ge_atTop N).and
      (idxTop.eventually (eventually_gt_atTop a))).exists
    obtain ⟨n,t,_,_,e⟩ := hits h wide (2*k)
    exact ⟨n,by omega,lt_trans (g.trans_le (idxMono (show k ≤ 2*k by omega)))
      (by simpa [wide,crossed,dir] using e)⟩
  have below (N : ℕ) : ∃ n ≥ N, total h wide (n+1) ≤ a := by
    obtain ⟨k,l,g⟩ := ((eventually_ge_atTop N).and
      (idxTop.eventually (eventually_gt_atTop (-a)))).exists
    obtain ⟨n,t,_,_,e⟩ := hits h wide (2*k+1)
    simp [wide,crossed,dir] at e
    exact ⟨n,by omega,by linarith [idxMono (show k ≤ 2*k+1 by omega)]⟩
  have f : ∃ᶠ i in atTop, total h wide i ≤ a ∧ a < total h wide (i+1) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,l,d⟩ := below N
    by_contra! bad
    obtain ⟨m,t,g⟩ := above n
    apply g.not_ge
    clear g
    induction m,t using Nat.le_induction with
    | base => exact d
    | succ m t ih => exact bad (m+1) (by omega) ih
  obtain ⟨φ,m,g⟩ := extraction_of_frequently_atTop f
  have z := (proposition_2_5_9 h.1).comp ((escapes h wide).comp m.tendsto_atTop)
  refine ⟨φ,m,lemma_2_2_1 tendsto_const_nhds
    (show Lim (fun i => a + x (order h wide (φ i))) a by simpa using z.const_add a)
    (fun i => (g i).2.le) (fun i => ?_)⟩
  rw [step]; exact add_le_add_left (g i).1 _

end Walk

theorem exercise_2_6_3 (h : Conditional x) (a : ℝ) :
    ∃ σ : Equiv.Perm ℕ, OrderedSum (Rearrange x σ) a := ⟨_,Walk.fixed h a⟩
abbrev ConditionalRearrangement := @exercise_2_6_3
def altH : Sequence := fun i => -alternating reciprocal i
theorem example_2_6_4 : Conditional altH ∧
    ∀ a, ∃ σ : Equiv.Perm ℕ, OrderedSum (Rearrange altH σ) a := by
  have h : Conditional altH := by
    obtain ⟨b,t⟩ := exercise_2_5_8
    exact ⟨⟨-b,by unfold altH; simpa using scaleOrdered (-1) t⟩,
      by simpa [absolute,altH] using p093_l34.2⟩
  exact ⟨h,exercise_2_6_3 h⟩
abbrev HarmonicEveryTarget := example_2_6_4

theorem p103_l114 : Tendsto (prefixSum (fun i => 1/(2*idx i-1))) atTop atTop ∧
    Tendsto (prefixSum (fun i => -1/(2*idx i))) atTop atBot := by
  have p (i) : 0 < 2*idx i-1 := by unfold idx; linarith
  refine ⟨(p092_l30 (fun i => (one_div_pos.mpr (p i)).le)).2.2 exercise_2_5_3_b,?_⟩
  have d := harmonicComparison (x := fun i => 1/(2*idx i))
    (fun i => by unfold idx; positivity) 2 (by intro i; unfold reciprocal idx; field_simp; exact le_rfl)
  have t := (p092_l30 (x := fun i => 1/(2*idx i))
    (fun i => by unfold idx; positivity)).2.2 d
  unfold prefixSum at *
  simpa [neg_div,Function.comp_def] using tendsto_neg_atTop_atBot.comp t
abbrev OppositeHarmonicTails := p103_l114

def harmonicTrace (a : ℝ) : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], _, _, _ => True
  | d :: ds, s, p, q =>
      if s ≤ a then d = p ∧ harmonicTrace a ds (s+1/p) (p+2) q
      else d = -q ∧ harmonicTrace a ds (s-1/q) p (q+2)

set_option maxHeartbeats 1200000 in
theorem p104_l16 :
    let ds : List ℝ := [1,3,-2,5,7,9,-4,11,13,-6,15,17,19,-8]
    harmonicTrace (6/5) ds 0 1 2 ∧ |(ds.map (fun d => 1/d)).sum - 6/5| ≤ (1:ℝ)/8 := by
  dsimp only
  constructor
  · repeat' (rw [harmonicTrace]; split <;> norm_num at *)
    exact True.intro
  norm_num [List.sum_cons,abs_le]
abbrev FourteenTermError := p104_l16

def wandering := Rearrange altH (Walk.perm example_2_6_4.1 Walk.wide)
theorem exercise_2_6_4_c (a : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (fun i => prefixSum wandering (φ i+1)) a := by
  obtain ⟨φ,m,g⟩ := Walk.everyLimit example_2_6_4.1 a
  exact ⟨φ,m,g.congr' (Eventually.of_forall fun i => (Walk.asPrefix _ _ _).symm)⟩
abbrev AllTargetsAsSublimits := exercise_2_6_4_c
theorem exercise_2_6_4_a {a b : ℝ} (e : a < b) :
    ∃ n : ℕ, prefixSum wandering (n+1) ∈ Ioo a b := by
  obtain ⟨c,l,u⟩ := exists_between e
  obtain ⟨φ,_,t⟩ := exercise_2_6_4_c c
  obtain ⟨i,g⟩ := (t.eventually_mem (Ioo_mem_nhds l u)).exists
  exact ⟨φ i,g⟩
abbrev DenseHarmonicPermutation := @exercise_2_6_4_a
theorem exercise_2_6_4_b : ¬seriesConv wandering := by
  rintro ⟨a,t⟩
  obtain ⟨φ,m,g⟩ := exercise_2_6_4_c (a+1)
  have e := tendsto_nhds_unique ((p087_l38.mp t).comp m.tendsto_atTop) g
  linarith
abbrev WanderingDiverges := exercise_2_6_4_b
theorem exercise_2_5_13_c : Lim wandering 0 ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (fun i => prefixSum wandering (φ i+1)) 0) ∧
    ¬seriesConv wandering :=
  ⟨(proposition_2_5_9 example_2_6_4.1.1).comp (Walk.escapes _ _),
    exercise_2_6_4_c 0,exercise_2_6_4_b⟩
abbrev NullStepsWithDivergentSums := exercise_2_5_13_c

end Lebl.BasicAnalysis1.Chapter02
