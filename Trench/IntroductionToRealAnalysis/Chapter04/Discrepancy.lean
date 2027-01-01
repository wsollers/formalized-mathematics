import Trench.IntroductionToRealAnalysis.Chapter04.Comparisons
import Trench.IntroductionToRealAnalysis.Chapter03.LogScales
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real MeasureTheory Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter05
open Chapter02 (p106_l63)
open Chapter03 (logProduct)
open scoped Topology Interval

lemma logFloor (k : ℕ) : ∀ᶠ x in atTop, ∀ i ≤ k, 1 ≤ p106_l63 i x := by
  have t (n : ℕ) : Tendsto (p106_l63 n) atTop atTop := by
    induction n with
    | zero => exact tendsto_id
    | succ n ih =>
      unfold p106_l63 at ih ⊢
      simpa only [Function.iterate_succ',Function.comp_def] using! tendsto_log_atTop.comp ih
  induction k with
  | zero => filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx i hi; simpa [Nat.eq_zero_of_le_zero hi,p106_l63]
  | succ k ih =>
    filter_upwards [ih,(t (k+1)).eventually (eventually_ge_atTop 1)] with x h e i hi
    rcases Nat.eq_or_lt_of_le hi with z|z
    · exact z.symm ▸ e
    exact h i (by omega)

def logScaleTerm (k : ℕ) (p x : ℝ) := 1/(logProduct (k+1) x*p106_l63 (k+1) x^p)

-- @240:3-8 IteratedLogarithmicSeriesCriterion
theorem exercise_4_3_11 (k : ℕ) (p : ℝ) :
    seriesConv (fun n => logScaleTerm k p n) ↔ 1 < p := by
  obtain ⟨u,t⟩ := eventually_atTop.mp (logFloor (k+1))
  obtain ⟨m,z⟩ := exists_nat_gt u
  have f (x : ℝ) (hx : (m:ℝ) ≤ x) (i : ℕ) (hi : i ≤ k+1) :
      0 < p106_l63 i x := zero_lt_one.trans_le (t x (z.le.trans hx) i hi)
  have l (x : ℝ) (hx : (m:ℝ) ≤ x) : 0 < logProduct (k+1) x :=
    Finset.prod_pos (fun i hi => f _ hx i (Finset.mem_range.mp hi).le)
  have b (s : ℝ) (hs : 0 ≤ s) : seriesConv (fun n => logScaleTerm k s n) ↔ 1 < s := by
    have d : AntitoneOn (logScaleTerm k s) (Ici (m:ℝ)) := by
      intro x hx y hy e
      have a (i : ℕ) (hi : i ≤ k+1) : p106_l63 i x ≤ p106_l63 i y := by
        induction i with
        | zero => exact e
        | succ i ih =>
          rw [p106_l63,p106_l63,Function.iterate_succ',Function.comp_apply,Function.comp_apply]
          exact log_le_log (f x hx i (by omega)) (ih (by omega))
      apply one_div_le_one_div_of_le (mul_pos (l x hx) (rpow_pos_of_pos (f x hx _ le_rfl) s))
      exact mul_le_mul (Finset.prod_le_prod
        (fun i h => (f x hx i (Finset.mem_range.mp h).le).le)
        (fun i h => a i (Finset.mem_range.mp h).le))
        (rpow_le_rpow (f x hx _ le_rfl).le (a _ le_rfl) hs)
        (rpow_pos_of_pos (f x hx _ le_rfl) s).le (l y hy).le
    have q (x : ℝ) (hx : (m:ℝ) ≤ x) : 0 ≤ logScaleTerm k s x :=
      (one_div_pos.mpr (mul_pos (l x hx) (rpow_pos_of_pos (f x hx _ le_rfl) s))).le
    have j := (theorem_4_3_10 (f := logScaleTerm k s) m (by simpa using d) (by simpa using q)).1
    rw [proposition_2_5_6 m,← Chapter03.exercise_3_4_10 (a := m) k s
      (fun x hx => f x hx _ le_rfl)]
    have eq : (samples (logScaleTerm k s) (m:ℝ)) = prefixSum (Tail (fun i => logScaleTerm k s i) m) := by
      funext n; simp [samples,prefixSum,Tail,definition_2_1_14,add_comm]
    unfold SampleSum at j
    push_cast at j
    rw [eq] at j
    unfold logScaleTerm at j
    simpa [seriesConv,OrderedSum,definition_2_5_1,Lim,prefixSum,Tail,definition_2_1_14,
      SampleSum,samples,logScaleTerm,add_comm] using! j
  rcases le_total 0 p with h|h
  · exact b p h
  refine iff_of_false (fun g => ?_) (by linarith)
  apply not_lt_of_ge zero_le_one ((b 0 le_rfl).mp ?_)
  apply eventualCompare _ g
  filter_upwards [eventually_ge_atTop m] with n hn
  have v : (m:ℝ) ≤ n := by exact_mod_cast hn
  have y := t n (z.le.trans v) (k+1) le_rfl
  have w := f _ v _ le_rfl
  have e := l _ v
  unfold logScaleTerm
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le y h) e.le)⟩

-- @217:53-218:20 DoubleLogarithmSeriesThreshold
theorem example_4_3_7_doubleLog (p : ℝ) :
    seriesConv (fun n => 1/((n:ℝ)*log n*log (log n)^p)) ↔ 1 < p := by
  simpa [logScaleTerm,logProduct,p106_l63,Finset.prod_range_succ,Function.iterate_succ_apply]
    using exercise_4_3_11 1 p

def discrepancy (f : ℝ → ℝ) (n : ℕ) :=
  (∑ i ∈ Finset.range (n+1), f (1+i)) - ∫ t in (1:ℝ)..1+n, f t

-- @240:33-45 StrictIntegralDiscrepancyLimit
theorem exercise_4_3_14_a (f : ℝ → ℝ) (h : StrictAntiOn f (Ici 1))
    (p : ∀ x ≥ 1, 0 < f x) :
    Antitone (discrepancy f) ∧ (∀ n, 0 ≤ discrepancy f n) ∧
    ∃ c ∈ Ioo 0 (f 1), Lim (discrepancy f) c := by
  have d : StrictAnti (discrepancy f) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    let x : ℝ := 1+n
    have b : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have u : x < x+1 := lt_add_one _
    have g {r s : ℝ} (i : 1 ≤ r) (j : r ≤ s) : IntervalIntegrable f volume r s := by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le j]
      exact h.antitoneOn.mono (fun _ e => i.trans e.1)
    have t : 0 < ∫ y in x..x+1, f y-f (x+1) := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on ((g b u.le).sub intervalIntegrable_const) _ u
      exact fun y hy => sub_pos.mpr (h (b.trans hy.1.le) (b.trans u.le) hy.2)
    rw [intervalIntegral.integral_sub (g b u.le) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,one_mul] at t
    unfold discrepancy
    rw [Finset.sum_range_succ _ (n+1),Nat.cast_succ,← add_assoc (1:ℝ) (n:ℝ),
      ← intervalIntegral.integral_add_adjacent_intervals (g le_rfl b) (g b u.le)]
    unfold x at t; linarith
  let e (n : ℕ) := (∑ i ∈ Finset.range n, f (1+i)) - ∫ t in (1:ℝ)..1+n, f t
  have m : StrictMono e := by
    apply strictMono_nat_of_lt_succ
    intro n
    let x : ℝ := 1+n
    have b : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have u : x < x+1 := lt_add_one _
    have g {r s : ℝ} (i : 1 ≤ r) (j : r ≤ s) : IntervalIntegrable f volume r s := by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le j]
      exact h.antitoneOn.mono (fun _ e => i.trans e.1)
    have t : 0 < ∫ y in x..x+1, f x-f y := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_const.sub (g b u.le)) _ u
      exact fun y hy => sub_pos.mpr (h b (b.trans hy.1.le) hy.1)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (g b u.le),
      intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,one_mul] at t
    unfold e
    rw [Finset.sum_range_succ,Nat.cast_succ,← add_assoc (1:ℝ) (n:ℝ),
      ← intervalIntegral.integral_add_adjacent_intervals (g le_rfl b) (g b u.le)]
    unfold x at t; linarith
  have l (n) : e n < discrepancy f n := by
    unfold discrepancy e
    rw [Finset.sum_range_succ]
    linarith [p (1+n) (le_add_of_nonneg_right (Nat.cast_nonneg n))]
  have z : e 0 = 0 := by simp [e]
  have a (n) : 0 ≤ discrepancy f n :=
    (z.symm.le.trans (m.monotone (Nat.zero_le n))).trans (l n).le
  have w := tendsto_atTop_ciInf d.antitone (show BddBelow (range (discrepancy f)) from
    ⟨0,by rintro _ ⟨n,rfl⟩; exact a n⟩)
  refine ⟨d.antitone,a,_,⟨?_,?_⟩,w⟩
  · apply lt_of_lt_of_le (z.symm.trans_lt (m (show 0 < 1 by decide)))
    exact ge_of_tendsto w ((eventually_ge_atTop 1).mono fun n hn =>
      (m.monotone hn).trans (l n).le)
  apply lt_of_le_of_lt (le_of_tendsto w ((eventually_ge_atTop 1).mono fun n hn => d.antitone hn))
  simpa [discrepancy] using d (show 0 < 1 by decide)

-- @240:46-60 HarmonicLogarithmDifference
theorem exercise_4_3_14_b : Lim (fun n => (harmonic n : ℝ)-log n) eulerMascheroniConstant ∧
    eulerMascheroniConstant ∈ Ioo (0:ℝ) 1 := by
  have d : StrictAntiOn (fun x : ℝ => 1/x) (Ici 1) :=
    fun _ hx _ _ h => one_div_lt_one_div_of_lt (one_pos.trans_le hx) h
  obtain ⟨c,p,t⟩ := (exercise_4_3_14_a _ d
    (fun _ h => one_div_pos.mpr (one_pos.trans_le h))).2.2
  have v : Lim (fun n => (harmonic n : ℝ)-log n) c := by
    unfold Lim
    rw [← tendsto_add_atTop_iff_nat 1]
    refine t.congr' (Eventually.of_forall fun n => ?_)
    rw [discrepancy,integral_one_div_of_pos one_pos (by positivity),div_one]
    simp [harmonic,add_comm,one_div]
  have e := tendsto_nhds_unique v tendsto_harmonic_sub_log
  rw [← e]
  exact ⟨v,by simpa using p⟩

abbrev IteratedLogarithmicSeriesCriterion := @exercise_4_3_11 -- 240:3-8
abbrev DoubleLogarithmSeriesThreshold := @example_4_3_7_doubleLog -- 217:53-218:20
abbrev StrictIntegralDiscrepancyLimit := @exercise_4_3_14_a -- 240:33-45
abbrev HarmonicLogarithmDifference := @exercise_4_3_14_b -- 240:46-60

end Trench.IntroductionToRealAnalysis.Chapter04
