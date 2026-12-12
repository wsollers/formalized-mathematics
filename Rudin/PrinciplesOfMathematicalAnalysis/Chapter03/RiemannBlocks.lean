import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannShuffle
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

def helper_block_schedule (P Q : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k,P k+Q k ≤ n ∧ n < P (k+1)+Q k
abbrev AlternatingPositiveNegativeBlockSchedule := @helper_block_schedule

theorem helper_block_schedule_true (P Q : ℕ → ℕ) (k n : ℕ)
    (hlo : P k+Q k ≤ n) (hhi : n < P (k+1)+Q k) : helper_block_schedule P Q n := ⟨k,hlo,hhi⟩
abbrev PositionsInAPositiveBlockSelectPositiveTerms := @helper_block_schedule_true

theorem helper_block_schedule_false (P Q : ℕ → ℕ) (hP : Monotone P) (hQ : Monotone Q) (k n : ℕ)
    (hlo : P (k+1)+Q k ≤ n) (hhi : n < P (k+1)+Q (k+1)) : ¬helper_block_schedule P Q n := by
  rintro ⟨j,hjlo,hjhi⟩
  rcases le_or_gt j k with hj | hj
  · have h1 : P (j+1) ≤ P (k+1) := hP (by omega)
    have h2 := hQ hj
    omega
  · have h1 := hP (show k+1 ≤ j by omega)
    have h2 := hQ (show k+1 ≤ j by omega)
    omega
abbrev PositionsInANegativeBlockSelectNegativeTerms := @helper_block_schedule_false

theorem helper_count_true_interval (σ : ℕ → Prop) [DecidablePred σ] (m n : ℕ) (hmn : m ≤ n)
    (h : ∀ i,m ≤ i → i < n → σ i) : Nat.count σ n=Nat.count σ m+(n-m) := by
  have he : n=m+(n-m) := by omega
  conv_lhs => rw [he,Nat.count_add]
  congr 1
  apply Nat.count_iff_forall.mpr
  intro i hi
  exact h (m+i) (by omega) (by omega)
abbrev CountAdvancesAcrossAnEntirePositiveInterval := @helper_count_true_interval

theorem helper_count_false_interval (σ : ℕ → Prop) [DecidablePred σ] (m n : ℕ) (hmn : m ≤ n)
    (h : ∀ i,m ≤ i → i < n → ¬σ i) : Nat.count σ n=Nat.count σ m := by
  have he : n=m+(n-m) := by omega
  conv_lhs => rw [he,Nat.count_add]
  have hz : Nat.count (fun k => σ (m+k)) (n-m)=0 := by
    apply Nat.count_iff_forall_not.mpr
    intro i hi
    exact h (m+i) (by omega) (by omega)
  rw [hz,Nat.add_zero]
abbrev CountStaysConstantAcrossAnEntireNegativeInterval := @helper_count_false_interval

theorem helper_block_counts_start (P Q : ℕ → ℕ) (hP : StrictMono P) (hQ : StrictMono Q)
    (hP0 : P 0=0) (hQ0 : Q 0=0) (k : ℕ) :
    Nat.count (helper_block_schedule P Q) (P k+Q k)=P k ∧
    Nat.count (fun n => ¬helper_block_schedule P Q n) (P k+Q k)=Q k := by
  induction k with
  | zero => simp [hP0,hQ0]
  | succ k ih =>
    have hp : P k < P (k+1) := hP (by omega)
    have hq : Q k < Q (k+1) := hQ (by omega)
    have ht := helper_count_true_interval (helper_block_schedule P Q) (P k+Q k) (P (k+1)+Q k)
      (by omega) (fun i h1 h2 => helper_block_schedule_true P Q k i h1 h2)
    have hf := helper_count_false_interval (helper_block_schedule P Q) (P (k+1)+Q k) (P (k+1)+Q (k+1))
      (by omega) (fun i h1 h2 => helper_block_schedule_false P Q hP.monotone hQ.monotone k i h1 h2)
    have hnt := helper_count_false_interval (fun n => ¬helper_block_schedule P Q n) (P k+Q k) (P (k+1)+Q k)
      (by omega) (fun i h1 h2 => not_not.mpr (helper_block_schedule_true P Q k i h1 h2))
    have hnf := helper_count_true_interval (fun n => ¬helper_block_schedule P Q n) (P (k+1)+Q k) (P (k+1)+Q (k+1))
      (by omega) (fun i h1 h2 => helper_block_schedule_false P Q hP.monotone hQ.monotone k i h1 h2)
    constructor
    · rw [hf,ht,ih.1]
      omega
    · rw [hnf,hnt,ih.2]
      omega
abbrev SignCountsAtTheStartOfEachAlternatingBlockPair := @helper_block_counts_start

theorem helper_block_counts_middle (P Q : ℕ → ℕ) (hP : StrictMono P) (hQ : StrictMono Q)
    (hP0 : P 0=0) (hQ0 : Q 0=0) (k : ℕ) :
    Nat.count (helper_block_schedule P Q) (P (k+1)+Q k)=P (k+1) ∧
    Nat.count (fun n => ¬helper_block_schedule P Q n) (P (k+1)+Q k)=Q k := by
  have hi := helper_block_counts_start P Q hP hQ hP0 hQ0 k
  have hp : P k < P (k+1) := hP (by omega)
  have ht := helper_count_true_interval (helper_block_schedule P Q) (P k+Q k) (P (k+1)+Q k)
    (by omega) (fun i h1 h2 => helper_block_schedule_true P Q k i h1 h2)
  have hnt := helper_count_false_interval (fun n => ¬helper_block_schedule P Q n) (P k+Q k) (P (k+1)+Q k)
    (by omega) (fun i h1 h2 => not_not.mpr (helper_block_schedule_true P Q k i h1 h2))
  constructor
  · rw [ht,hi.1]
    omega
  · exact hnt.trans hi.2
abbrev SignCountsAtThePositiveToNegativeBlockTransition := @helper_block_counts_middle

theorem helper_block_schedule_infinite (P Q : ℕ → ℕ) (hP : StrictMono P) (hQ : StrictMono Q) :
    {n | helper_block_schedule P Q n}.Infinite ∧ {n | ¬helper_block_schedule P Q n}.Infinite := by
  have hT : StrictMono (fun k => P k+Q k) := fun i j h => Nat.add_lt_add (hP h) (hQ h)
  have hM : StrictMono (fun k => P (k+1)+Q k) := fun i j h => Nat.add_lt_add (hP (Nat.add_lt_add_right h 1)) (hQ h)
  constructor
  · apply (Set.infinite_range_of_injective hT.injective).mono
    rintro n ⟨k,rfl⟩
    exact helper_block_schedule_true P Q k _ le_rfl (by change P k+Q k < P (k+1)+Q k; exact Nat.add_lt_add_right (hP (by omega)) _)
  · apply (Set.infinite_range_of_injective hM.injective).mono
    rintro n ⟨k,rfl⟩
    exact helper_block_schedule_false P Q hP.monotone hQ.monotone k _ le_rfl (by change P (k+1)+Q k < P (k+1)+Q (k+1); exact Nat.add_lt_add_left (hQ (by omega)) _)
abbrev EveryStrictAlternatingBlockScheduleUsesBothSignsInfinitely := @helper_block_schedule_infinite

theorem helper_block_locate (T : ℕ → ℕ) (hT : StrictMono T) (h0 : T 0=0) (n : ℕ) :
    ∃ k,T k ≤ n ∧ n < T (k+1) := by
  have hex : ∃ j,n < T j := ⟨n+1,by have h : n+1 ≤ T (n+1) := hT.id_le (n+1); omega⟩
  let j := Nat.find hex
  have hj : n < T j := Nat.find_spec hex
  have hj0 : 0 < j := by
    by_contra h
    have hz : j=0 := by omega
    rw [hz,h0] at hj
    omega
  refine ⟨j-1,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min hex (show j-1 < j by omega))
  · simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hj
abbrev EveryPositionBelongsToOneFiniteBlock := @helper_block_locate
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
