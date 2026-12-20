import Lebl.BasicAnalysis1.Chapter02.SeriesExercises
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Real
open scoped Topology

theorem exercise_2_5_15 {x : Sequence} (p : ∀ i, 0 < x i) (m : Antitone x) :
    seriesConv x ↔ seriesConv (fun k => 2^(k+1)*x (2^(k+1)-1)) := by
  let f : Sequence := fun n => x (n-1)
  have h := summable_condensed_iff_of_eventually_nonneg (f := f)
    (Eventually.of_forall fun n => (p (n-1)).le)
    (Eventually.of_forall fun n => m (by omega : n-1 ≤ n+1-1))
  have t := ((summable_nat_add_iff 1).trans h).trans (summable_nat_add_iff 1).symm
  rw [nonnegBridge (fun i => (p i).le),nonnegBridge
    (fun k => mul_nonneg (by positivity) (p _).le)]
  simpa [f] using t.symm
abbrev CauchyCondensation := @exercise_2_5_15

theorem p099_l46 {f : Sequence} (h : ∀ᶠ n in atTop, 0 ≤ f n)
    (m : ∀ᶠ n in atTop, f (n+1) ≤ f n) (k : ℕ) (p : ∀ i, 0 ≤ f (i+k)) :
    seriesConv (Tail f k) ↔ Summable (fun n : ℕ => (2:ℝ)^n*f (2^n)) :=
  (nonnegBridge p).trans ((summable_nat_add_iff k).trans
    (summable_condensed_iff_of_eventually_nonneg h m).symm)
abbrev EventualCondensation := @p099_l46
theorem p099_l48 (k : ℕ) : log ((2:ℝ)^k) = k*log 2 := log_pow ..
abbrev LogarithmOfDyadicPower := p099_l48
theorem exercise_2_5_16_a :
    seriesConv (fun i => log (idx i)/idx i^2) := by
  let f : Sequence := fun n => log n / (n:ℝ)^2
  have p (n : ℕ) (h : 1 ≤ n) : 0 ≤ f n :=
    div_nonneg (log_nonneg (by exact_mod_cast h)) (sq_nonneg _)
  have m : ∀ᶠ n in atTop, f (n+1) ≤ f n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (exp (2:ℝ)⁻¹))] with n hn
    have d : (n:ℝ) ≤ ↑(n+1) := by exact_mod_cast Nat.le_succ n
    simpa [f] using log_div_self_rpow_antitoneOn (show (0:ℝ) < 2 by norm_num)
      hn (le_trans hn d) d
  have s := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2:ℝ)⁻¹)
    (by norm_num)).mul_left (log 2)
  have t : seriesConv (Tail f 1) := by
    apply (p099_l46 ((eventually_ge_atTop 1).mono p) m 1 (fun _ => p _ (by omega))).mpr
    apply s.congr
    intro n
    simp [f,p099_l48,inv_pow]
    field_simp
    <;> ring
  convert t using 1
  funext i
  simp [Tail,definition_2_1_14,f,idx]
abbrev LogOverSquare := exercise_2_5_16_a

abbrev logTerm (j n : ℕ) : ℝ := 1 / ((n:ℝ)*(log n)^j)
theorem condLog (j : ℕ) :
    seriesConv (Tail (logTerm j) 2) ↔ Summable (fun n : ℕ => 1/(n:ℝ)^j) := by
  have p (n : ℕ) (h : 2 ≤ n) : 0 ≤ logTerm j n := by
    have hl := log_pos (show (1:ℝ) < n by exact_mod_cast h)
    unfold logTerm; positivity
  have m : ∀ᶠ n in atTop, logTerm j (n+1) ≤ logTerm j n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have q : (1:ℝ) < n := by exact_mod_cast hn
    have hl := log_pos q
    apply one_div_le_one_div_of_le (by positivity)
    have d : (n:ℝ) ≤ ↑(n+1) := by exact_mod_cast Nat.le_succ n
    exact mul_le_mul d (pow_le_pow_left₀ hl.le (log_le_log (by linarith) d) _)
      (by positivity) (by positivity)
  rw [p099_l46 ((eventually_ge_atTop 2).mono p) m 2 (fun i => p _ (by omega))]
  have e (n : ℕ) : (2:ℝ)^n * logTerm j (2^n) = ((log 2)^j)⁻¹ * (1/(n:ℝ)^j) := by
    simp [logTerm,p099_l48,mul_pow,mul_inv_rev,← mul_assoc,mul_comm,mul_left_comm]
  simp only [e]
  have nz : (log 2)^j ≠ 0 := pow_ne_zero _ (log_pos (by norm_num : (1:ℝ)<2)).ne'
  exact ⟨fun t => by simpa [← mul_assoc,nz] using t.mul_left ((log 2)^j),
    fun t => t.mul_left _⟩
theorem exercise_2_5_16_b : ¬seriesConv (Tail (logTerm 1) 2) := by
  rw [condLog,Real.summable_one_div_nat_pow]; norm_num
abbrev LogHarmonicDiverges := exercise_2_5_16_b
theorem exercise_2_5_16_c : seriesConv (Tail (logTerm 2) 2) := by
  rw [condLog,Real.summable_one_div_nat_pow]; norm_num
abbrev SquaredLogHarmonic := exercise_2_5_16_c

abbrev iterLogTerm (n : ℕ) := 1 / ((n:ℝ)*log n*(log (log n))^2)
theorem exercise_2_5_16_d : seriesConv (Tail iterLogTerm 2) := by
  have p (n : ℕ) (h : 2 ≤ n) : 0 ≤ iterLogTerm n := by
    have := log_pos (show (1:ℝ) < n by exact_mod_cast h)
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (sq_nonneg _))
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have m : ∀ᶠ n in atTop, iterLogTerm (n+1) ≤ iterLogTerm n := by
    filter_upwards [t.eventually (eventually_gt_atTop 1),eventually_ge_atTop 2] with n hn h
    have l := log_pos hn
    have d : (n:ℝ) ≤ ↑(n+1) := by exact_mod_cast Nat.le_succ n
    have u : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have v := log_le_log u d
    apply one_div_le_one_div_of_le (by positivity)
    have hl : 0 < log n := by linarith
    exact mul_le_mul (mul_le_mul d v hl.le (by positivity))
      (pow_le_pow_left₀ l.le (log_le_log hl v) _) (sq_nonneg _)
      (mul_nonneg (by positivity) (hl.le.trans v))
  rw [p099_l46 ((eventually_ge_atTop 2).mono p) m 2 (fun i => p _ (by omega))]
  have l := log_pos (by norm_num : (1:ℝ)<2)
  have s : Summable (logTerm 2) := by
    apply (summable_nat_add_iff 2).mp
    apply (nonnegBridge _).mp exercise_2_5_16_c
    intro i; exact div_nonneg zero_le_one (mul_nonneg (by positivity) (sq_nonneg _))
  apply Summable.of_norm_bounded_eventually (s.mul_left (4/log 2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t.eventually (eventually_gt_atTop (2*|log (log 2)|)),
    eventually_ge_atTop 2] with n h hn
  have u : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have v := log_pos (show (1:ℝ)<n by exact_mod_cast hn)
  have w : 0 < log n + log (log 2) := by linarith [neg_le_abs (log (log 2))]
  have q : log n ^ 2 ≤ 4*(log n+log (log 2))^2 := by
    nlinarith [pow_le_pow_left₀ v.le
      (show log n ≤ 2*(log n+log (log 2)) by linarith [neg_le_abs (log (log 2))]) 2]
  simp only [Real.norm_eq_abs,iterLogTerm,Nat.cast_pow,Nat.cast_ofNat,p099_l48,
    log_mul u.ne' l.ne',logTerm]
  rw [abs_of_pos (by positivity)]
  field_simp
  <;> nlinarith
abbrev IteratedLogHarmonic := exercise_2_5_16_d

end Lebl.BasicAnalysis1.Chapter02
