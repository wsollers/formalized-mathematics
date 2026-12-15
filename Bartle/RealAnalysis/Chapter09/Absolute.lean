import Bartle.RealAnalysis.Chapter03.LogSeries
import Mathlib.Data.Nat.Nth

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset
variable {x y : SeqR} {s : ℝ}

-- 265:55-56 AbsoluteConvergence
def definition_9_1_1_a (x : SeqR) := ordered fun n => |x n|
abbrev Absolute := definition_9_1_1_a
-- 265:56-58 ConditionalConvergence
def definition_9_1_1_b (x : SeqR) := ordered x ∧ ¬ Absolute x
abbrev Conditional := definition_9_1_1_b

theorem absolute_iff : Absolute x ↔ Summable x :=
  (orderedNonneg (fun _ _ => abs_nonneg _)).trans summable_abs_iff

-- 265:29-53 AlternatingHarmonicIsConditional
theorem p265_l29 : Conditional (fun n => (-1:ℝ)^(n+1)/n) := by
  refine ⟨⟨_, example_3_7_6_f⟩, ?_⟩
  simpa [Absolute, definition_9_1_1_a, abs_div, abs_pow] using example_3_7_6_b.2

-- 266:3-5 PositiveAbsoluteIff
theorem p266_l03 (h : ∀ n ≥ 1, 0 ≤ x n) : Absolute x ↔ ordered x :=
  exercise_3_7_2 ((eventually_ge_atTop 1).mono fun n hn => abs_of_nonneg (h n hn))

-- 266:7-14 AbsoluteImpliesOrdered
theorem theorem_9_1_2 (h : Absolute x) : ordered x := orderedOfSummable (absolute_iff.mp h)

-- 266:20-22 ConsecutiveBlocks
def p266_l20 (x : SeqR) (k : ℕ → ℕ) : SeqR := fun i => ps x (k i) - ps x (k (i-1))
abbrev block := p266_l20

-- 266:33-46 BlockPartialSums
theorem p266_l33 (k : ℕ → ℕ) (z : k 0 = 0) (n : ℕ) :
    ps (block x k) n = ps x (k n) := by
  induction n with
  | zero => simp [z,ps,definition_3_7_1]
  | succ n ih => rw [(p101_l26 _).2, ih]; simp [block,p266_l20]

-- 266:30-46 GroupingTheorem
theorem theorem_9_1_3 (h : sumsTo x s) {k : ℕ → ℕ} (z : k 0 = 0) (m : StrictMono k) :
    sumsTo (block x k) s := by
  simpa only [sumsTo,p101_l37,Lim,funext (p266_l33 (x := x) k z),Function.comp_def] using
    h.comp m.tendsto_atTop

-- 266:22-28 HarmonicBlocks
theorem p266_l22 :
    let k : ℕ → ℕ := fun n => if n ≤ 2 then n else if n = 3 then 4 else
      if n ≤ 5 then n+3 else n+7
    StrictMono k ∧ sumsTo (block (fun n => (-1:ℝ)^(n+1)/n) k) (Real.log 2) := by
  intro k
  have m : StrictMono k := by intro a b h; unfold k; split_ifs <;> omega
  exact ⟨m, theorem_9_1_3 example_3_7_6_f rfl m⟩

-- 266:48-52 CancellingPairs
theorem p266_l48 :
    let a : SeqR := fun n => (-1:ℝ)^(n+1)
    divergent a ∧ sumsTo (block a (2 * ·)) 0 := by
  intro a
  constructor
  · intro h
    have t := (theorem_3_7_3 h).abs
    have u : Lim (fun _ => (1:ℝ)) 0 := by simpa [a,abs_pow] using t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds u)
  · have h (n : ℕ) : ps a (2*n) = 0 := by
      induction n with
      | zero => simp [ps,definition_3_7_1]
      | succ n ih =>
        rw [Nat.mul_succ, (p101_l26 _).2, (p101_l26 _).2, ih]
        simp [a,pow_succ]
    exact tendsto_const_nhds.congr' (.of_forall fun n => by rw [p266_l33 _ (by simp),h])

abbrev terms (x : SeqR) := fun n : ℕ => x (n+1)
def pad (a : SeqR) : SeqR := fun n => a (n-1)
theorem terms_pad (a : SeqR) : terms (pad a) = a := by ext; simp [terms,pad]
theorem absTerms : Absolute x ↔ Summable (terms x) :=
  absolute_iff.trans (summable_nat_add_iff 1).symm

-- 267:29-31 Rearrangement
def definition_9_1_4 (x y : SeqR) := ∃ e : Equiv.Perm ℕ, terms y = terms x ∘ e
abbrev rearr := definition_9_1_4

-- 267:49-268:6 RearrangementTheorem
theorem theorem_9_1_5 (a : Absolute x) (r : rearr x y) (h : sumsTo x s) : sumsTo y s := by
  obtain ⟨e,he⟩ := r
  have t := (absTerms.mp a).hasSum
  have eq := tendsto_nhds_unique t.tendsto_sum_nat h
  have u : HasSum (terms y) s := by rw [he,e.hasSum_iff,← eq]; exact t
  exact u.tendsto_sum_nat

-- 268:21-21 AbsoluteTailUse
theorem exercise_9_1_4 (a : Absolute x) {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ F : Finset ℕ, (∀ i ∈ F, N ≤ i) → |∑ i ∈ F, terms x i| < ε := by
  obtain ⟨N,h⟩ := theorem_3_7_4.mp a ε e
  refine ⟨N,fun F hf => ?_⟩
  let k := F.sup id + 1
  have sub : F ⊆ (range k).image (N + ·) := by
    intro i hi
    exact mem_image.mpr ⟨i-N,mem_range.mpr (by
      have : i ≤ F.sup id := le_sup (f := id) hi
      unfold k; omega),Nat.add_sub_of_le (hf _ hi)⟩
  refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => abs_nonneg _)).trans_lt ?_)
  rw [sum_image (by intro i _ j _ h; exact Nat.add_left_cancel h)]
  exact (le_abs_self _).trans_lt (h N le_rfl k (Nat.succ_pos _))

-- 268:23-24 PermutedAbsolute
theorem exercise_9_1_5 (a : Absolute x) (r : rearr x y) : Absolute y := by
  obtain ⟨e,h⟩ := r
  rw [absTerms,h,e.summable_iff]; exact absTerms.mp a

-- 385:35-39 EventuallyEqualTails
theorem hint_9_1_1 {P : ℕ} (h : ∀ i > P, 0 ≤ x i) {m n : ℕ} (hn : P < n) (hm : n < m) :
    ps (fun i => |x i|) m - ps (fun i => |x i|) n = ps x m - ps x n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  rw [p103_l11,p103_l11]
  exact sum_congr rfl fun i _ => abs_of_nonneg (h _ (by omega))

-- 268:12-13 FiniteNegativeTerms
theorem exercise_9_1_1 (h : ordered x) (f : {n | x n < 0}.Finite) : Absolute x := by
  obtain ⟨N,g⟩ := f.bddAbove
  apply (exercise_3_7_2 _).mpr h
  filter_upwards [eventually_gt_atTop N] with n hn
  exact abs_of_nonneg (not_lt.mp fun l => hn.not_ge (g l))

def plus (x : SeqR) : SeqR := fun n => max (x n) 0
def minus (x : SeqR) : SeqR := fun n => max (-x n) 0

-- 268:15-16 DivergentSignParts
theorem exercise_9_1_2 (h : Conditional x) : divergent (plus x) ∧ divergent (minus x) := by
  constructor
  · intro g
    have eq : (fun n => |x n|) = (fun n => 2 * plus x n) + (fun n => -1 * x n) := by
      ext n; simp only [Pi.add_apply,plus]; cases le_total (x n) 0 with
      | inl e => rw [max_eq_right e,abs_of_nonpos e]; ring
      | inr e => rw [max_eq_left e,abs_of_nonneg e]; ring
    exact h.2 (eq.symm ▸ exercise_3_7_4 (scaleSeries 2 g) (scaleSeries (-1) h.1) :
      ordered (fun n => |x n|))
  · intro g
    have eq : (fun n => |x n|) = (fun n => 2 * minus x n) + x := by
      ext n; simp only [Pi.add_apply,minus]; cases le_total (x n) 0 with
      | inl e => rw [max_eq_left (neg_nonneg.mpr e),abs_of_nonpos e]; ring
      | inr e => rw [max_eq_right (neg_nonpos.mpr e),abs_of_nonneg e]; ring
    exact h.2 (eq.symm ▸ exercise_3_7_4 (scaleSeries 2 g) h.1 : ordered (fun n => |x n|))

-- 267:38-40 InfinitelyManyBothSigns
theorem p267_l38 (h : Conditional x) :
    {i | 0 < terms x i}.Infinite ∧ {i | terms x i < 0}.Infinite := by
  have d := exercise_9_1_2 h
  constructor
  · intro f; apply d.1; apply orderedOfSummable; apply (summable_nat_add_iff 1).mp
    apply summable_of_finite_support; apply f.subset
    intro n hn; exact lt_of_not_ge fun e => hn (max_eq_right e)
  · intro f; apply d.2; apply orderedOfSummable; apply (summable_nat_add_iff 1).mp
    apply summable_of_finite_support; apply f.subset
    intro n hn; exact lt_of_not_ge fun e => hn (max_eq_right (neg_nonpos.mpr e))

abbrev AbsoluteConvergence := @definition_9_1_1_a
abbrev ConditionalConvergence := @definition_9_1_1_b
abbrev AlternatingHarmonicIsConditional := @p265_l29
abbrev PositiveAbsoluteIff := @p266_l03
abbrev AbsoluteImpliesOrdered := @theorem_9_1_2
abbrev ConsecutiveBlocks := @p266_l20
abbrev BlockPartialSums := @p266_l33
abbrev GroupingTheorem := @theorem_9_1_3
abbrev HarmonicBlocks := @p266_l22
abbrev CancellingPairs := @p266_l48
abbrev Rearrangement := @definition_9_1_4
abbrev RearrangementTheorem := @theorem_9_1_5
abbrev AbsoluteTailUse := @exercise_9_1_4
abbrev PermutedAbsolute := @exercise_9_1_5
abbrev EventuallyEqualTails := @hint_9_1_1
abbrev FiniteNegativeTerms := @exercise_9_1_1
abbrev DivergentSignParts := @exercise_9_1_2
abbrev InfinitelyManyBothSigns := @p267_l38

end
end Bartle.RealAnalysis.Chapter09
