import Tao.Analysis1.Chapter07.Rearrangements
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Find

/-! The Riemann assertion in §7.4. A constant target gives a prescribed sum.
For divergence raise the target by the negative mass already consumed. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Finset Filter

namespace Greedy
variable {a : Stream} (h : OnlyConditional a)

def side (a : Stream) (i : ℕ) : Bool := decide (0 ≤ a i)
def part (a : Stream) (b : Bool) (i : ℕ) := if side a i = b then |a i| else 0
def mass (a : Stream) (b : Bool) (s : Finset ℕ) := ∑ i ∈ s, part a b i

theorem pos (a : Stream) (b : Bool) (i : ℕ) : 0 ≤ part a b i := by
  unfold part; split <;> simp

theorem difference (a : Stream) (s : Finset ℕ) :
    (∑ i ∈ s, a i) = mass a true s - mass a false s := by
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases p : 0 ≤ a i
  · simp [part,side,p,abs_of_nonneg p]
  · simp [part,side,p,abs_of_neg (lt_of_not_ge p)]

theorem unbounded (h : OnlyConditional a) (b : Bool) (M : ℝ) :
    ∃ k, M < Prefix (part a b) (k+1) := by
  by_contra! bound
  obtain ⟨y,t⟩ := (proposition_7_3_1 (pos a b)).mpr ⟨M,bound⟩
  obtain ⟨x,u⟩ := h.1
  let c : ℝ := if b then 1 else -1
  have e : (fun i => 2 * part a b i - c * a i) = (fun i => |a i|) := by
    funext i
    by_cases p : 0 ≤ a i
    · cases b <;> simp [c,part,side,p,abs_of_nonneg p] <;> ring
    · cases b <;> simp [c,part,side,p,abs_of_neg (lt_of_not_ge p)] <;> ring
  have v := subSums (proposition_7_2_14_b t 2) (proposition_7_2_14_b u c)
  rw [e] at v
  exact h.2 ⟨_,v⟩

theorem cover (s : Finset ℕ) (b : Bool) (k : ℕ)
    (hs : ∀ i ≤ k, side a i = b → i ∈ s) :
    Prefix (part a b) (k+1) ≤ mass a b s := by
  change (∑ i ∈ range (k+1), part a b i) ≤ _
  have H : (range (k+1)).filter (fun i => side a i = b) ⊆ s := by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact hs i (Nat.le_of_lt_succ (mem_range.mp u)) v
  calc
    _ = ∑ i ∈ (range (k+1)).filter (fun i => side a i = b), part a b i := by
      rw [sum_filter_of_ne]
      intro i _ ne
      by_contra r
      exact ne (if_neg r)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg H (fun i _ _ => pos a b i)

theorem supply (h : OnlyConditional a) (b : Bool) (s : Finset ℕ) :
    ∃ i, i ∉ s ∧ side a i = b := by
  by_contra! ex
  obtain ⟨k,hk⟩ := unbounded h b (mass a b s)
  exact hk.not_ge (cover s b k (fun i _ hi => Classical.byContradiction fun ni => ex i ni hi))

variable (B r : ℝ)

def want (a : Stream) (B r : ℝ) (s : Finset ℕ) : Bool :=
  decide ((∑ i ∈ s, a i) < B + r * mass a false s)

def pick (h : OnlyConditional a) (B r : ℝ) (s : Finset ℕ) :=
  Nat.find (supply h (want a B r s) s)

def used (h : OnlyConditional a) (B r : ℝ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => insert (pick h B r (used h B r n)) (used h B r n)

def order (h : OnlyConditional a) (B r : ℝ) (n : ℕ) := pick h B r (used h B r n)

theorem used_step (n : ℕ) : used h B r (n+1) = insert (order h B r n) (used h B r n) := rfl
theorem fresh (n : ℕ) : order h B r n ∉ used h B r n :=
  (Nat.find_spec (supply h (want a B r (used h B r n)) (used h B r n))).1
theorem chosen (n : ℕ) : side a (order h B r n) = want a B r (used h B r n) :=
  (Nat.find_spec (supply h (want a B r (used h B r n)) (used h B r n))).2

theorem history (n : ℕ) : used h B r n = (range n).image (order h B r) := by
  induction n with
  | zero => simp [used]
  | succ n ih => rw [used_step,range_add_one,image_insert,ih]

theorem inj : Function.Injective (order h B r) := by
  have aux (i j : ℕ) (lt : i < j) : order h B r i ≠ order h B r j := by
    intro e
    apply fresh h B r j
    rw [history,← e]
    exact mem_image_of_mem _ (mem_range.mpr lt)
  intro i j e
  exact le_antisymm (le_of_not_gt fun l => aux j i l e.symm) (le_of_not_gt fun l => aux i j l e)

theorem escape : Tendsto (order h B r) atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using (inj h B r).tendsto_cofinite

def balance (h : OnlyConditional a) (B r : ℝ) (n : ℕ) := Prefix (a ∘ order h B r) n
def ledger (h : OnlyConditional a) (B r : ℝ) (b : Bool) (n : ℕ) :=
  mass a b (used h B r n)

theorem total (n : ℕ) : balance h B r n = ∑ i ∈ used h B r n, a i := by
  rw [history]; exact p191_l54 a (inj h B r) n

theorem test (n : ℕ) :
    side a (order h B r n) = true ↔ balance h B r n < B + r * ledger h B r false n := by
  rw [chosen,total]
  simp [want,ledger]

theorem stable (b : Bool) (N : ℕ) (u : ∀ n ≥ N, side a (order h B r n) ≠ b)
    (n : ℕ) (hn : N ≤ n) : ledger h B r b n = ledger h B r b N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have zero : part a b (order h B r n) = 0 := if_neg (u n hn)
    unfold ledger mass at ih ⊢
    rw [used_step,sum_insert (fresh h B r n),zero,zero_add,ih]

theorem earlier (n i : ℕ) (small : i < order h B r n)
    (same : side a i = side a (order h B r n)) : i ∈ used h B r n := by
  by_contra missing
  exact Nat.find_min (supply h (want a B r (used h B r n)) (used h B r n)) small
    ⟨missing,same.trans (chosen h B r n)⟩

theorem noCap (b : Bool) (N : ℕ) (M : ℝ) (u : ∀ n ≥ N, side a (order h B r n) = b)
    (cap : ∀ n ≥ N, ledger h B r b n ≤ M) : False := by
  obtain ⟨k,hk⟩ := unbounded h b M
  obtain ⟨n,hn,large⟩ := ((eventually_ge_atTop N).and
    ((escape h B r).eventually (eventually_gt_atTop k))).exists
  exact hk.not_ge ((cover (used h B r n) b k fun i hi e =>
    earlier h B r n i (hi.trans_lt large) (e.trans (u n hn).symm)).trans (cap n hn))

theorem recurring (hr : 0 ≤ r) (b : Bool) (N : ℕ) :
    ∃ n ≥ N, side a (order h B r n) = b := by
  by_contra! u
  have eq (n : ℕ) : balance h B r n = ledger h B r true n - ledger h B r false n :=
    (total h B r n).trans (difference a _)
  cases b with
  | false =>
    have up (n) (hn : N ≤ n) : side a (order h B r n) = true := by simpa using u n hn
    apply noCap h B r true N (B + r * ledger h B r false N + ledger h B r false N) up
    intro n hn
    have H := (test h B r n).mp (up n hn)
    rw [eq,stable h B r false N u n hn] at H
    linarith
  | true =>
    have down (n) (hn : N ≤ n) : side a (order h B r n) = false := by simpa using u n hn
    apply noCap h B r false N (ledger h B r true N - B) down
    intro n hn
    have H := le_of_not_gt (mt (test h B r n).mpr (u n hn))
    rw [eq,stable h B r true N u n hn] at H
    have P : 0 ≤ ledger h B r false n := sum_nonneg fun i _ => pos a false i
    linarith [mul_nonneg hr P]

theorem onto (hr : 0 ≤ r) : Function.Surjective (order h B r) := by
  intro i
  obtain ⟨N,H⟩ := eventually_atTop.1 ((escape h B r).eventually (eventually_gt_atTop i))
  obtain ⟨n,hn,e⟩ := recurring h B r hr (side a i) N
  have m := earlier h B r n i (H n hn) e.symm
  rw [history] at m
  obtain ⟨j,_,hj⟩ := mem_image.mp m
  exact ⟨j,hj⟩

def permutation (hr : 0 ≤ r) : Equiv.Perm ℕ :=
  Equiv.ofBijective (order h B r) ⟨inj h B r,onto h B r hr⟩

theorem trap (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, |balance h B 0 n - B| ≤ ε := by
  have t : Approaches (a ∘ order h B 0) 0 := (exercise_7_2_3 h.1).comp (escape h B 0)
  obtain ⟨K,H⟩ := (WeakLimitCriterion ..).mp t ε he
  have step (n : ℕ) : balance h B 0 (n+1) = balance h B 0 n + a (order h B 0 n) :=
    prefix_succ _ _
  have decision (n : ℕ) : 0 ≤ a (order h B 0 n) ↔ balance h B 0 n < B := by
    simpa [side] using test h B 0 n
  have small (n : ℕ) (hn : K ≤ n) : -ε ≤ a (order h B 0 n) ∧ a (order h B 0 n) ≤ ε := by
    simpa using abs_le.mp (H n hn)
  obtain ⟨i,hi,up⟩ := recurring h B 0 le_rfl true K
  obtain ⟨j,hj,down⟩ := recurring h B 0 le_rfl false K
  have upper (n : ℕ) (hn : i ≤ n) : balance h B 0 n ≤ B + ε := by
    induction n, hn using Nat.le_induction with
    | base => have u := (test h B 0 i).mp up; simp at u; linarith
    | succ n hn ih =>
      rw [step]
      by_cases less : balance h B 0 n < B
      · linarith [(small n (hi.trans hn)).2]
      · linarith [lt_of_not_ge (mt (decision n).mp less)]
  have lower (n : ℕ) (hn : j ≤ n) : B-ε ≤ balance h B 0 n := by
    induction n, hn using Nat.le_induction with
    | base =>
      have d : ¬ balance h B 0 j < B := by
        intro l
        have T := (test h B 0 j).mpr (by simpa using l)
        simp [down] at T
      linarith
    | succ n hn ih =>
      rw [step]
      by_cases less : balance h B 0 n < B
      · linarith [(decision n).mpr less]
      · linarith [(small n (hj.trans hn)).1]
  exact ⟨max i j,fun n hn => abs_le.mpr
    ⟨by linarith [lower n (by omega)],by linarith [upper n (by omega)]⟩⟩

end Greedy

open Greedy

-- 194:21-24 Choose the first unused term of the required sign to reach any prescribed real limit.
theorem p194_l21 {a : Stream} (h : OnlyConditional a) (B : ℝ) :
    ∃ e : Equiv.Perm ℕ, SumsTo (a ∘ e) B :=
  ⟨permutation h B 0 le_rfl,(WeakLimitCriterion ..).mpr (trap h B)⟩
abbrev RiemannPrescribedSum := @p194_l21

-- 194:23-24 A target equal to accumulated negative mass gives unbounded prefixes and therefore divergence.
theorem p194_l23 {a : Stream} (h : OnlyConditional a) :
    ∃ e : Equiv.Perm ℕ, SeriesDiverges (a ∘ e) := by
  let e := permutation h 0 1 zero_le_one
  refine ⟨e,fun c => ?_⟩
  obtain ⟨M,_,bound⟩ := ConvergentMajorant _ c
  obtain ⟨k,hk⟩ := unbounded h false M
  obtain ⟨N,H⟩ := p193_l25 e k
  obtain ⟨n,hn,down⟩ := recurring h 0 1 zero_le_one false (N+1)
  have sub : range (k+1) ⊆ used h 0 1 n := by
    rw [history]
    exact (H N le_rfl).trans (image_subset_image (range_mono hn))
  have v : Prefix (part a false) (k+1) ≤ ledger h 0 1 false n :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos a false i)
  have big : ledger h 0 1 false n ≤ balance h 0 1 n := by
    have s := test h 0 1 n
    simpa [down] using s
  have u : balance h 0 1 n ≤ M := (le_abs_self _).trans (bound n)
  exact hk.not_ge (v.trans (big.trans u))
abbrev RiemannDivergentPermutation := @p194_l23

-- 194:25-31 Nonabsolute convergence still allows nontrivial sum-preserving permutations.
theorem p194_l25 {a : Stream} {x : ℝ} (h : SumsTo a x) :
    ∃ e : Equiv.Perm ℕ, e 0 ≠ 0 ∧ SumsTo (a ∘ e) x := by
  let e := Equiv.swap (0 : ℕ) 1
  refine ⟨e,by simp [e],?_⟩
  have eq (i : ℕ) (hi : 2 ≤ i) : a i = (a ∘ e) i := by
    simp [e,Equiv.swap_apply_def,show i ≠ 0 by omega,show i ≠ 1 by omega]
  have u : Prefix (a ∘ e) 2 = Prefix a 2 := by
    simp [Prefix,definition_7_2_2_prefix,Finset.sum_range_succ,e,add_comm]
  simpa [u] using (p186_l27 2 eq).mp h
abbrev FirstPairExchange := @p194_l25

end Tao.Analysis1.Chapter07
