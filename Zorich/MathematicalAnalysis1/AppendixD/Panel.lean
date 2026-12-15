import Zorich.MathematicalAnalysis1.AppendixD.Operators
import Zorich.MathematicalAnalysis1.Chapter06.PanelErrors

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Set MeasureTheory intervalIntegral Finset Filter
open scoped Topology

abbrev Jet := ℕ → ℝ → ℝ

-- Values at an endpoint are the continuous extensions from the interior.
def p595_l27 (f : Jet) (m : ℕ) (a b : ℝ) :=
  ∀ i < m, Chapter06.JetStep (f i) (f (i+1)) a b
abbrev Ladder := @p595_l27

variable {f : Jet} {m : ℕ} {a b : ℝ}

lemma restrictLadder (h : Ladder f m a b) {c d : ℝ} (l : a ≤ c) (r : d ≤ b) :
    Ladder f m c d := fun i hi => (h i hi).restrict l r

def W (k : ℕ) (x : ℝ) := bernoulliFun k x / k.factorial
def B (k : ℕ) := (bernoulli k : ℝ) / k.factorial
def correction (f : Jet) (m : ℕ) (a b : ℝ) :=
  ∑ i ∈ range m, B (i+1) * (f i b - f i a)
def panel (f : Jet) (m : ℕ) := ∫ x in (0 : ℝ)..1, W m x * f m x

lemma w_zero (k) : W k 0 = B k := by rw [W, B, bernoulliFun_eval_zero]
lemma w_one (k) (hk : k ≠ 1) : W k 1 = B k := by
  rw [W, bernoulliFun_endpoints_eq_of_ne_one hk, bernoulliFun_eval_zero, B]
lemma w_cont (k) : Continuous (W k) := (continuous_bernoulliFun k).div_const _
lemma w_deriv (k x) : HasDerivAt (W (k+1)) (W k x) x := by
  convert! (hasDerivAt_bernoulliFun (k+1) x).div_const (((k+1).factorial : ℕ) : ℝ) using 1
  unfold W
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]; field_simp

lemma parts (f : Jet) (k : ℕ) (h : Chapter06.JetStep (f k) (f (k+1)) 0 1) :
    panel f k + panel f (k+1) = W (k+1) 1 * f k 1 - W (k+1) 0 * f k 0 := by
  have A := ((w_cont k).continuousOn.mul h.1).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have C := ((w_cont (k+1)).continuousOn.mul h.2.1).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  unfold panel
  simp only [Pi.mul_def] at A C
  rw [← integral_add A C]
  apply integral_eq_sub_of_hasDerivAt_of_le zero_le_one ((w_cont (k+1)).continuousOn.mul h.1)
    _ (A.add C)
  exact fun x hx => (w_deriv k x).mul (h.2.2 x hx)

lemma signB {k : ℕ} (hk : 1 < k) : (-1 : ℝ)^k * B k = B k := by
  rcases Nat.even_or_odd k with e|o
  · rw [e.neg_one_pow, one_mul]
  · simp [B, bernoulli_eq_zero_of_odd o hk]

theorem problem_d_4_4 (hm : 0 < m) (h : Ladder f m 0 1) :
    f 0 0 = (∫ x in (0 : ℝ)..1, f 0 x) + correction f m 0 1 +
      (-1 : ℝ)^(m+1) * panel f m := by
  change 1 ≤ m at hm
  induction m, hm using Nat.le_induction with
  | base =>
    have e := parts f 0 (h 0 zero_lt_one)
    simp only [panel, W, bernoulliFun_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, bernoulliFun_one] at e
    norm_num [correction, B, panel, W] at e ⊢
    linarith
  | succ k hk ih =>
    have p := ih (fun i hi => h i (by omega))
    have e := parts f k (h k (by omega))
    rw [w_one _ (by omega), w_zero] at e
    rw [show correction f (k+1) 0 1 = correction f k 0 1 +
      B (k+1)*(f k 1-f k 0) by rw [correction, sum_range_succ, correction]]
    rw [p, pow_succ (-1 : ℝ) (k+1)]
    have r := congrArg (fun t => (-1 : ℝ)^(k+1)*t) e
    simp only [mul_sub, ← mul_assoc, signB (show 1 < k+1 by omega)] at r
    linarith
abbrev SinglePanelEulerMaclaurin := @problem_d_4_4

def shift (f : Jet) (a : ℝ) : Jet := fun i t => f i (a+t)

lemma shiftLadder (h : Ladder f m a (a+1)) : Ladder (shift f a) m 0 1 := by
  intro i hi
  obtain ⟨u,v,d⟩ := h i hi
  have c : ContinuousOn (fun x : ℝ => a+x) (Set.Icc 0 1) := by fun_prop
  have r : MapsTo (fun x => a+x) (Set.Icc 0 1) (Set.Icc a (a+1)) :=
    fun x hx => ⟨le_add_of_nonneg_right hx.1, by linarith [hx.2]⟩
  exact ⟨u.comp c r, v.comp c r, fun x hx =>
    HasDerivAt.comp_const_add a x (d _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)⟩

theorem p594_l51_corrected (f : Jet) (a : ℝ)
    (h : ∀ m, Ladder f m a (a+1))
    (r : Tendsto (fun m => (-1 : ℝ)^(m+1)*panel (shift f a) m) atTop (𝓝 0)) :
    Tendsto (fun m => p594_l25 (fun x => (∫ t in a..x, f 0 t) +
      ∑ i ∈ range m, B (i+1)*f i x) a) atTop (𝓝 (f 0 a)) := by
  have l := (tendsto_const_nhds (x := f 0 a)).sub r
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have e := problem_d_4_4 hm (shiftLadder (h m))
  simp only [correction, shift, add_zero, integral_comp_add_left, mul_sub,
    sum_sub_distrib] at e
  simp only [p594_l25, fwdDiff, integral_same, zero_add, shift]
  linarith
abbrev CorrectedSummationOperator := @p594_l51_corrected

theorem p594_l53 (f : Jet) (S : ℝ → ℝ) (base : ℝ) (c : Continuous (f 0))
    (h : ∀ a m, Ladder f m a (a+1))
    (r : ∀ a, Tendsto (fun m => (-1 : ℝ)^(m+1)*panel (shift f a) m) atTop (𝓝 0))
    (s : ∀ x, Tendsto (fun m => ∑ i ∈ range m, B (i+1)*f i x) atTop (𝓝 (S x))) :
    p594_l25 (fun x => (∫ t in base..x, f 0 t) + S x) = f 0 := by
  ext x
  have l := ((s (x+1)).const_add (∫ t in base..(x+1), f 0 t)).sub
    ((s x).const_add (∫ t in base..x, f 0 t))
  refine tendsto_nhds_unique l ((p594_l51_corrected f x (h x) (r x)).congr fun m => ?_)
  simp only [p594_l25, fwdDiff, integral_same, zero_add]
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable base x)
    (c.intervalIntegrable x (x+1))]
  ring
abbrev ConvergentSeriesAntidifference := @p594_l53

theorem p594_l68_obstruction :
    (∑ j ∈ range 2, (j : ℝ)) ≠
      (∫ t in (0 : ℝ)..2, t) + B 1 * (1 - 0) ∧
    ∀ i : ℕ, 0 < i → ∀ a b : ℝ,
      iteratedDeriv i (fun x => x^1) a = iteratedDeriv i (fun x => x^1) b := by
  refine ⟨by norm_num [B, sum_range_succ, integral_id], ?_⟩
  intro i hi a b
  rw [p594_l51_obstruction.1 i hi a, p594_l51_obstruction.1 i hi b]
abbrev WrongEndpointsForTwoPanels := @p594_l68_obstruction

end
end Zorich.MathematicalAnalysis1.AppendixD
