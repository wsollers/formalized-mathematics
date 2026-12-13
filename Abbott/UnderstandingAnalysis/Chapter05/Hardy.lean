import Abbott.UnderstandingAnalysis.Chapter05.Cosine
import Abbott.UnderstandingAnalysis.Chapter05.Frequency

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

open Real
variable {a b x : ℝ}

theorem rescaledRemainder {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d x)
    (ha : 0 < a) (hb : 1 < b) (hab : 1 ≤ a*b) (t : ℝ) :
    Tendsto (fun n : ℕ => (f (x+t/b^n)-f x-d*(t/b^n))/a^n) atTop (𝓝 0) := by
  have p : 0 < b := by linarith
  have l : Tendsto (fun n : ℕ => t/b^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,u⟩ := linearError h (show 0 < ε/(|t|+1) by positivity)
  filter_upwards [Metric.tendsto_nhds.mp l δ hδ] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  have k := u (x+t/b^n) (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left,abs_div,abs_of_pos (pow_pos p n)] at k
  rw [abs_div,abs_of_pos (pow_pos ha n),div_lt_iff₀ (pow_pos ha n)]
  refine k.trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos p n),mul_assoc ε,← mul_pow]
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right he.le (one_le_pow₀ hab))
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; linarith

theorem nullModes (ha : 0 < a) (hu : a < 1) (hb : 1 < b) (hab : 1 ≤ a*b)
    (h : DifferentiableAt ℝ (weierstrass a b) x) : NullSeries (modes a b x) := by
  refine ⟨fun n t => (amplitudeSum ha hu hb hab).of_norm_bounded fun k => by
    rw [Real.norm_eq_abs]; exact modeBound ha b x n t k,fun t => ?_⟩
  have r := rescaledRemainder h.hasDerivAt ha hb hab
  have e := (((r t).const_mul 2).sub (r (t+1))).sub (r (t-1))
  simp only [mul_zero,sub_zero] at e
  refine e.congr fun n => ?_
  rw [modeIdentity ha hu (by linarith : 0 < b)]
  ring


theorem theorem_P177L031 (ha : 0 < a) (hu : a < 1) (hab : 1 ≤ a*b) :
    Continuous (weierstrass a b) ∧ ∀ x, ¬ DifferentiableAt ℝ (weierstrass a b) x := by
  refine ⟨theorem_P174L027 ha hu b,fun x h => ?_⟩
  have hb : 1 < b := by by_contra! e; nlinarith
  have e : ∀ s : ℝ, ∀ n t k, modes a b x n (t+s) k + modes a b x n (t-s) k =
      2*cos (b^k*s)*modes a b x n t k := by
    intro s n t k
    unfold modes
    split
    · rw [← add_assoc,← add_sub_assoc,mul_add _ (b^n*x+t),mul_sub _ (b^n*x+t),cos_add,cos_sub]
      ring
    ring
  have p := isolateFrequency hb (nullModes ha hu hb hab h) e
    (amplitudeSum ha hu hb hab) (modeBound ha b x)
  have hn : amplitude a b 0 ≠ 0 := by
    have j := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) (show (1:ℝ) ∈ Icc 0 π from
      ⟨zero_le_one,by linarith [pi_gt_three]⟩) zero_lt_one
    simp [amplitude]; rw [cos_zero] at j; linarith
  have q (t : ℝ) : Tendsto (fun n : ℕ => cos (b^n*x+t)) atTop (𝓝 0) := by
    have l := (p t).div_const (amplitude a b 0)
    rw [zero_div] at l
    exact l.congr fun n => by simp [modes,mul_div_cancel_left₀ _ hn]
  have c := ((q 0).pow 2).add ((q (π/2)).pow 2)
  have z : (0:ℝ)^2+0^2 = 1 := tendsto_nhds_unique c (tendsto_const_nhds.congr fun n => by
    simp [cos_add_pi_div_two,cos_sq_add_sin_sq])
  norm_num at z
abbrev HardyCosineSeries := @theorem_P177L031

theorem theorem_P177L024 (ha : 0 < a) (hu : a < 1) (m : ℤ) (_hm : Odd m)
    (h : 1+3*π/2 < a*m) : Continuous (weierstrass a m) ∧
    ∀ x, ¬ DifferentiableAt ℝ (weierstrass a m) x :=
  theorem_P177L031 ha hu (by linarith [pi_pos])
abbrev WeierstrassCosineSeries := @theorem_P177L024

end Abbott.UnderstandingAnalysis.Chapter05
