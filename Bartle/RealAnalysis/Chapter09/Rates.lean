import Bartle.RealAnalysis.Chapter09.Tests

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Real
variable {x : SeqR} {s : ℝ}

def slower (x : SeqR) (s : ℝ) (n : ℕ) := √(s-ps x (n-1))-√(s-ps x n)
-- 275:22-24 TelescopingRootRemainders
theorem hint_9_2_19 (x : SeqR) (s : ℝ) (n : ℕ) : ps (slower x s) n = √s-√(s-ps x n) := by
  induction n with
  | zero => simp [ps,definition_3_7_1]
  | succ n ih => rw [(p101_l26 _).2,ih,slower,Nat.add_sub_cancel]; ring
-- 275:21-24 SlowerConvergentSeries
theorem exercise_9_2_19 (p : ∀ n ≥ 1, 0 < x n) (t : sumsTo x s) :
    ∃ y : SeqR, (∀ n ≥ 1, 0 < y n) ∧ sumsTo y (√s) ∧ Lim (fun n => x n/y n) 0 := by
  have m := (theorem_3_7_5 (fun n hn => (p n hn).le)).1
  have l (n) : 0 ≤ s-ps x n := sub_nonneg.mpr (ge_of_tendsto t
    ((eventually_ge_atTop n).mono fun i e => m e))
  have a (n : ℕ) : 0 < slower x s (n+1) := by
    rw [slower,Nat.add_sub_cancel,sub_pos]
    apply sqrt_lt_sqrt (l _)
    rw [(p101_l26 _).2]; linarith [p (n+1) (by omega)]
  have e := (t.const_sub s).sqrt
  rw [sub_self,sqrt_zero] at e
  refine ⟨slower x s,?_,?_,?_⟩
  · rintro (_|n) hn
    · omega
    · exact a n
  · have g := e.const_sub (√s)
    rw [sub_zero] at g
    exact g.congr' (.of_forall fun n => (hint_9_2_19 x s n).symm)
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have g := e.add ((tendsto_add_atTop_iff_nat 1).mpr e)
    rw [add_zero] at g
    apply g.congr'; filter_upwards with n
    rw [eq_div_iff (a n).ne',slower,Nat.add_sub_cancel]
    nlinarith [sq_sqrt (l n),sq_sqrt (l (n+1)),(p101_l26 x).2 n]

-- 275:28-29 RootGrowthMinorant
theorem hint_9_2_20 (p : ∀ n ≥ 1, 0 < x n) (n : ℕ) :
    √(ps x n) ≤ ps (fun i => x i/√(ps x i)) n := by
  have a := psPositive (fun i l => (p i l).le)
  induction n with
  | zero => simp [ps,definition_3_7_1]
  | succ n ih =>
    have e := (p101_l26 x).2 n
    have b : 0 < ps x (n+1) := by linarith [p (n+1) (by omega),a n]
    rw [(p101_l26 (fun i => x i/√(ps x i))).2]
    apply le_trans _ (add_le_add_left ih _)
    rw [← sub_le_iff_le_add',le_div_iff₀ (sqrt_pos.mpr b)]
    have g := sqrt_le_sqrt (show ps x n ≤ ps x (n+1) by linarith [p (n+1) (by omega)])
    nlinarith [sq_sqrt (a (n+1)),sq_sqrt (a n),sqrt_nonneg (ps x n)]

theorem positiveDivergence (p : ∀ n ≥ 1, 0 ≤ x n) (d : divergent x) :
    Tendsto (ps x) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := terms x) (fun i => p _ (by omega))).mp
  exact fun h => d (orderedOfSummable ((summable_nat_add_iff 1).mp h))
-- 275:26-29 SlowerDivergentSeries
theorem exercise_9_2_20 (m : definition_3_3_1_b x) (t : Lim x 0) (d : divergent x) :
    ∃ y : SeqR, (∀ n ≥ 1, 0 < y n) ∧ divergent y ∧ Lim (fun n => y n/x n) 0 := by
  have a (n : ℕ) (hn : 1 ≤ n) : 0 ≤ x n := le_of_tendsto t
    ((eventually_ge_atTop n).mono fun i e => m hn (hn.trans e) e)
  have p (n : ℕ) (hn : 1 ≤ n) : 0 < x n := by
    by_contra! h; apply d
    apply (exercise_3_7_2 _).mpr ⟨_,p107_l12.1⟩
    filter_upwards [eventually_ge_atTop n] with i e
    exact le_antisymm ((m hn (hn.trans e) e).trans h) (a i (by omega))
  have g := tendsto_sqrt_atTop.comp (positiveDivergence a d)
  refine ⟨fun i => x i/√(ps x i),fun n hn => div_pos (p n hn) (sqrt_pos.mpr ?_),?_,?_⟩
  · have q := (theorem_3_7_5 a).1 hn
    rw [(p101_l26 _).1] at q; exact (p 1 le_rfl).trans_le q
  · rintro ⟨_,l⟩
    exact not_tendsto_atTop_of_tendsto_nhds l (tendsto_atTop_mono (hint_9_2_20 p) g)
  · apply g.inv_tendsto_atTop.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,(p n hn).ne']

abbrev TelescopingRootRemainders := @hint_9_2_19
abbrev SlowerConvergentSeries := @exercise_9_2_19
abbrev RootGrowthMinorant := @hint_9_2_20
abbrev SlowerDivergentSeries := @exercise_9_2_20

end
end Bartle.RealAnalysis.Chapter09
