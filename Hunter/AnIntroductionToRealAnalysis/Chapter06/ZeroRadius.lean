import Hunter.AnIntroductionToRealAnalysis.Chapter06.Taylor
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Real
open scoped Nat ContDiff ENNReal

private def envelope (k n : ℕ) := ((n : ℝ) ^ 2) ^ k * (1 / 2 : ℝ) ^ n

private def mode (k n : ℕ) (x : ℝ) :=
  envelope k n * cos ((n : ℝ) ^ 2 * x + k * (π / 2))

private def layer (k : ℕ) (x : ℝ) := ∑' n, mode k n x

private lemma envelope_sum (k : ℕ) : Summable (envelope k) := by
  unfold envelope
  simp only [← pow_mul]
  exact summable_pow_mul_geometric_of_norm_lt_one _ (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)

private lemma mode_bound (k n : ℕ) (x : ℝ) : ‖mode k n x‖ ≤ envelope k n := by
  have hp : 0 ≤ envelope k n := by unfold envelope; positivity
  rw [mode, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (abs_cos_le_one _)

private lemma mode_deriv (k n : ℕ) (x : ℝ) :
    HasDerivAt (mode k n) (mode (k + 1) n x) x := by
  have hd := ((((hasDerivAt_id' x).const_mul ((n : ℝ) ^ 2)).add_const
    ((k : ℝ) * (π / 2))).cos).const_mul (envelope k n)
  have e : (n : ℝ) ^ 2 * x + (↑(k + 1 : ℕ) : ℝ) * (π / 2) =
      ((n : ℝ) ^ 2 * x + k * (π / 2)) + π / 2 := by push_cast; ring
  unfold mode
  rw [e, Real.cos_add_pi_div_two]
  convert! hd using 1
  unfold envelope
  rw [pow_succ]
  ring

private lemma layer_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (layer k) (layer (k + 1) x) x :=
  hasDerivAt_tsum (g := mode k) (g' := mode (k + 1)) (y₀ := 0) (envelope_sum _)
    (mode_deriv k) (mode_bound _) (Summable.of_norm_bounded (envelope_sum k)
      (fun n => mode_bound k n 0)) x

private lemma layers (k : ℕ) : iteratedDeriv k (layer 0) = layer k := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (layer_deriv k x).deriv

private lemma even_lower (j : ℕ) :
    envelope (2 * j) (2 * j) ≤ |iteratedDeriv (2 * j) (layer 0) 0| := by
  have e (n : ℕ) : mode (2 * j) n 0 = envelope (2 * j) n * (-1 : ℝ) ^ j := by
    rw [mode, mul_zero, zero_add, show (↑(2 * j : ℕ) : ℝ) * (π / 2) = j * π by
      push_cast; ring, cos_nat_mul_pi]
  have hp (n : ℕ) : 0 ≤ envelope (2 * j) n := by unfold envelope; positivity
  rw [layers, layer]
  simp only [e, tsum_mul_right, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (tsum_nonneg hp)]
  exact (envelope_sum _).le_tsum _ (fun n _ => hp n)

private lemma taylor_large {x : ℝ} (j : ℕ) (hx : 2 ≤ ((2 * j : ℕ) : ℝ) * |x|) :
    1 ≤ |Terms (TaylorData (layer 0) 0) 0 (2 * j) x| := by
  let k := 2 * j
  have h₁ : 1 ≤ ((k : ℝ) * |x| * (1 / 2)) ^ k :=
    one_le_pow₀ (by unfold k; linarith)
  have h₂ : (k ! : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  rw [p077_l07, TaylorData, p089_l31, Chapter04.TaylorCoefficient, Chapter04.p057_l41,
    abs_mul, abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (k !) by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  calc
    _ ≤ (k : ℝ) ^ k * ((k : ℝ) * |x| * (1 / 2)) ^ k :=
      h₂.trans (le_mul_of_one_le_right (by positivity) h₁)
    _ = envelope k k * |x| ^ k := by
      unfold envelope
      rw [show ((k : ℝ) ^ 2) ^ k = ((k : ℝ) ^ k) ^ 2 by
        rw [← pow_mul, ← pow_mul, mul_comm 2 k]]
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (even_lower j) (by positivity)

theorem p089_l33 :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ radius (TaylorData f 0) = 0 ∧
      ∀ x ≠ 0, ¬ Converges (atPoint (TaylorData f 0) 0 x) := by
  have hd : ContDiff ℝ ∞ (layer 0) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro k _
    rw [layers]
    exact fun x => (layer_deriv k x).differentiableAt
  have hn (x : ℝ) (hx : x ≠ 0) : ¬ Converges (atPoint (TaylorData (layer 0) 0) 0 x) := by
    intro h
    have ht := (theorem_6_30 h).abs
    rw [abs_zero] at ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / |x|)
    have he : 2 / |x| ≤ (↑(2 * (N + m) : ℕ) : ℝ) :=
      hm.le.trans (by exact_mod_cast (show m ≤ 2 * (N + m) by omega))
    exact (hN (2 * (N + m)) (by omega)).not_ge
      (taylor_large _ ((div_le_iff₀ (abs_pos.mpr hx)).mp he))
  refine ⟨layer 0, hd, ?_, hn⟩
  rw [p079_l03 _ 0]
  apply le_antisymm _ bot_le
  refine iSup_le fun x => iSup_le fun hx => ?_
  have he := not_ne_iff.mp (fun h => hn x h hx)
  simp [he]

abbrev SmoothDivergentTaylorWitness := p089_l33

end Hunter.AnIntroductionToRealAnalysis.Chapter06
