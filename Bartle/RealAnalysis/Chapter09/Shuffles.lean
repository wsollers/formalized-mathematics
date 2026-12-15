import Bartle.RealAnalysis.Chapter09.Absolute

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset
open scoped Classical

def weave (a b : ℕ → Prop) (n : ℕ) :=
  if a n then Nat.nth b (Nat.count a n)
  else Nat.nth (fun i => ¬ b i) (Nat.count (fun i => ¬ a i) n)

theorem weave_inverse {a b : ℕ → Prop} (u : {i | b i}.Infinite)
    (v : {i | ¬ b i}.Infinite) : Function.LeftInverse (weave b a) (weave a b) := by
  intro n
  by_cases h : a n
  · simp only [weave,if_pos h,if_pos (Nat.nth_mem_of_infinite u _),
      Nat.count_nth_of_infinite u,Nat.nth_count h]
  · simp only [weave,if_neg h,if_neg (Nat.nth_mem_of_infinite v _),
      Nat.count_nth_of_infinite v,Nat.nth_count (p := fun i => ¬ a i) h]

def shuffle {a b : ℕ → Prop} (i : {n | a n}.Infinite) (j : {n | ¬ a n}.Infinite)
    (u : {n | b n}.Infinite) (v : {n | ¬ b n}.Infinite) : Equiv.Perm ℕ :=
  ⟨weave a b,weave b a,weave_inverse u v,weave_inverse i j⟩

-- 267:9-19 HarmonicPairSwap
theorem p267_l09 : rearr recips (pad (fun n => 1/(((if n%2 = 0 then n+1 else n-1 : ℕ):ℝ)+1))) := by
  let f := fun n : ℕ => if n%2 = 0 then n+1 else n-1
  have inv : Function.Involutive f := by intro n; unfold f; split_ifs <;> omega
  refine ⟨⟨f,f,inv,inv⟩,?_⟩
  rw [terms_pad]; ext n; simp [terms,recips,f]

theorem infSteps {p : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, p n) : {n | p n}.Infinite := by
  intro f
  obtain ⟨N,g⟩ := f.bddAbove
  obtain ⟨n,e,t⟩ := h (N+1)
  exact (not_lt_of_ge (g t)) e

def triangle (k : ℕ) := k*(k+1)/2
theorem further (n : ℕ) : ∃ k, n < triangle k := by
  refine ⟨2*n+2,?_⟩
  have : 2*n+2 ≤ (2*n+2)*(2*n+2+1) := by nlinarith
  unfold triangle; omega
def oddRun (n : ℕ) := Odd (Nat.find (further n))

theorem runIndex (k : ℕ) :
    Nat.find (further (triangle k)) = k+1 := by
  apply le_antisymm
  · apply Nat.find_min'; unfold triangle
    have : k*(k+1)+2 ≤ (k+1)*(k+1+1) := by nlinarith
    omega
  · apply Nat.succ_le_of_lt
    by_contra! h
    exact (Nat.find_spec (further (triangle k))).not_ge
      (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h)))

-- 267:19-21 IncreasingParityRuns
theorem p267_l19 : rearr recips (pad (terms recips ∘ weave oddRun Even)) := by
  have lower (k : ℕ) : k ≤ triangle k := by
    have : 2*k ≤ k*(k+1) := by cases k <;> nlinarith
    unfold triangle; omega
  have a : {n | oddRun n}.Infinite := infSteps fun n =>
    ⟨triangle (2*n),le_trans (by omega) (lower _),by unfold oddRun; rw [runIndex]; exact ⟨n,rfl⟩⟩
  have b : {n | ¬ oddRun n}.Infinite := infSteps fun n =>
    ⟨triangle (2*n+1),le_trans (by omega) (lower _),by
      unfold oddRun; rw [runIndex]; rintro ⟨m,h⟩; omega⟩
  have c : {n : ℕ | Even n}.Infinite := infSteps fun n => ⟨2*n,by omega,n,by omega⟩
  have d : {n : ℕ | ¬ Even n}.Infinite := infSteps fun n =>
    ⟨2*n+1,by omega,by rintro ⟨k,h⟩; omega⟩
  exact ⟨shuffle a b c d,terms_pad _⟩

-- 267:21-23 InfinitelyManyHarmonicOrders
theorem p267_l21 : {y | rearr recips y}.Infinite := by
  let f := fun n : ℕ => pad (terms recips ∘ Equiv.swap 0 n)
  have i : Function.Injective f := by
    intro n m e
    have u := congrFun e 1
    simpa [f,pad,terms,recips,one_div] using u
  exact (Set.infinite_range_of_injective i).mono (by
    rintro _ ⟨n,rfl⟩; exact ⟨Equiv.swap 0 n,terms_pad _⟩)

abbrev total (a : SeqR) (i : ℕ) := ∑ n ∈ range i, a n
structure Cursor where
  p : ℕ
  q : ℕ
  stage : ℕ
  up : Bool

def balance (a b : SeqR) (s : Cursor) := total a s.p - total b s.q

-- Zeros travel in the downward queue. A crossing is strict in either direction.
def step (a b goal : SeqR) (s : Cursor) : Cursor :=
  if s.up then
    let t := {s with p := s.p+1}
    {t with up := decide (balance a b t ≤ goal s.stage)}
  else
    let t := {s with q := s.q+1}
    if balance a b t < goal s.stage then {t with up := true, stage := s.stage+1} else t

def walk (a b goal : SeqR) : ℕ → Cursor
  | 0 => ⟨0,0,0,true⟩
  | n+1 => step a b goal (walk a b goal n)

section Path
variable {a b goal : SeqR}
local notation "w" => walk a b goal
local notation "B" => balance a b

theorem crossings (ha : Tendsto (total a) atTop atTop) (hb : Tendsto (total b) atTop atTop)
    (N : ℕ) : (∃ n ≥ N, (w n).up = true) ∧ (∃ n ≥ N, ¬ (w n).up = true) := by
  constructor
  · by_contra! h
    have E (m : ℕ) : (w (N+m)).q = (w N).q+m ∧ (w (N+m)).p = (w N).p ∧
        (w (N+m)).stage = (w N).stage := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ]
        have u := h (N+m+1) (by omega)
        simp only [walk,step,if_neg (h (N+m) (by omega))] at u ⊢
        split at u <;> simp_all [Nat.add_assoc] <;> split <;> grind
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hb.eventually
      (eventually_gt_atTop (total a (w N).p - goal (w N).stage)))
    have u := h (N+m+1) (by omega)
    simp only [walk,step,if_neg (h (N+m) (by omega)),balance,(E m).1,(E m).2.1,(E m).2.2] at u
    have z := hm ((w N).q+m+1) (by omega)
    split at u <;> simp_all <;> linarith
  · by_contra! h
    have E (m : ℕ) : (w (N+m)).p = (w N).p+m ∧ (w (N+m)).q = (w N).q ∧
        (w (N+m)).stage = (w N).stage := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ]
        simp only [walk,step,if_pos (h (N+m) (by omega)),ih.1,ih.2.1,ih.2.2,and_self,Nat.add_assoc,true_and,and_true]
    obtain ⟨K,t⟩ := eventually_atTop.mp (ha.eventually
      (eventually_gt_atTop (goal (w N).stage + total b (w N).q)))
    have u := h (N+K+1) (by omega)
    simp only [walk,step,if_pos (h (N+K) (by omega)),balance,(E K).1,(E K).2.1,
      (E K).2.2,decide_eq_true_eq] at u
    linarith [t ((w N).p+K+1) (by omega)]

theorem counters (n : ℕ) :
    (w n).p = Nat.count (fun i => (w i).up = true) n ∧
    (w n).q = Nat.count (fun i => ¬ (w i).up = true) n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk,step,Nat.count_succ,← ih.1,← ih.2]
    split_ifs <;> simp_all

theorem risingStages (ha : Tendsto (total a) atTop atTop) (hb : Tendsto (total b) atTop atTop) :
    Tendsto (fun n => (w n).stage) atTop atTop := by
  have m : Monotone (fun n => (w n).stage) := monotone_nat_of_le_succ fun n => by
    simp only [walk,step]; split_ifs <;> simp
  apply m.tendsto_atTop_atTop
  intro k
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨N,h⟩ := ih
    obtain ⟨n,e,d⟩ := (crossings (goal := goal) ha hb N).2
    obtain ⟨j,t,u⟩ := (crossings (goal := goal) ha hb n).1
    by_contra! l
    have g (i : ℕ) (hi : n ≤ i) : ¬ (w i).up = true := by
      induction i,hi using Nat.le_induction with
      | base => exact d
      | succ i hi ih =>
        have q := l (i+1)
        have r : k ≤ (w i).stage := h.trans (m (e.trans hi))
        simp only [walk,step,if_neg ih] at q ⊢
        split <;> simp_all <;> omega
    exact g j t u

theorem side (hg : Monotone goal) {n : ℕ} (hn : 0 < n) :
    if (w n).up then B (w n) ≤ goal (w n).stage else goal (w n).stage ≤ B (w n) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [walk,step]
    split_ifs <;> simp_all [balance] <;> first | linarith [hg (Nat.le_succ (w n).stage)] | grind

theorem corridor (hg : Monotone goal) {c : ℝ} {d : SeqR} (hd : Monotone d)
    {N : ℕ} (hN : 0 < N)
    (bounds : ∀ i ≥ N, 0 ≤ a (w i).p ∧ 0 ≤ b (w i).q ∧
      c + b (w i).q < goal (w i).stage ∧ goal (w i).stage + a (w i).p < d i)
    (ha : Tendsto (total a) atTop atTop) (hb : Tendsto (total b) atTop atTop) :
    ∀ᶠ i in atTop, c < B (w i) ∧ B (w i) < d i := by
  obtain ⟨j,hj,u⟩ := (crossings (goal := goal) ha hb N).1
  obtain ⟨k,hk,v⟩ := (crossings (goal := goal) ha hb N).2
  have upper (i : ℕ) (hi : j ≤ i) : B (w i) < d i := by
    induction i,hi using Nat.le_induction with
    | base =>
      have s := side (a := a) (b := b) hg (hN.trans_le hj)
      rw [if_pos u] at s
      linarith [(bounds _ hj).1,(bounds _ hj).2.2.2]
    | succ i hi ih =>
      have s := side (a := a) (b := b) hg (hN.trans_le (hj.trans hi))
      obtain ⟨_,p,_,r⟩ := bounds i (hj.trans hi)
      have di := hd (Nat.le_succ i)
      simp only [walk,step,balance,total,sum_range_succ] at s ih ⊢
      split_ifs at * <;> simp_all [balance,total,sum_range_succ] <;> linarith
  have lower (i : ℕ) (hi : k ≤ i) : c < B (w i) := by
    induction i,hi using Nat.le_induction with
    | base =>
      have s := side (a := a) (b := b) hg (hN.trans_le hk)
      rw [if_neg v] at s
      linarith [(bounds _ hk).2.1,(bounds _ hk).2.2.1]
    | succ i hi ih =>
      have s := side (a := a) (b := b) hg (hN.trans_le (hk.trans hi))
      obtain ⟨p,_,r,_⟩ := bounds i (hk.trans hi)
      simp only [walk,step,balance,total,sum_range_succ] at s ih ⊢
      split_ifs at * <;> simp_all [balance,total,sum_range_succ] <;> linarith
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop k] with i hi ti
  exact ⟨lower _ ti,upper _ hi⟩

end Path
abbrev HarmonicPairSwap := @p267_l09
abbrev IncreasingParityRuns := @p267_l19
abbrev InfinitelyManyHarmonicOrders := @p267_l21

end
end Bartle.RealAnalysis.Chapter09
