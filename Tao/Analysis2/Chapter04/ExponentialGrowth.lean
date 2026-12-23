import Tao.Analysis2.Chapter04.LogarithmLaws

/-! Exercises 4.5.7–8 (PDF 95). Use logarithmic differentiation for
uniqueness and iterate the eventual lower bound on the unit-step ratio. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

theorem exercise_4_5_7 {f : ℝ → ℝ} (hp : ∀ x, 0 < f x)
    (_ha : RealAnalyticOn univ f) (hd : ∀ x, HasDerivAt f (f x) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, f x = C * eulerNumber ^ x := by
  let g := fun x => seriesLog (f x) - x
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    have hh := ((theorem_4_5_6_a_derivative (hp x)).comp x (hd x)).sub (hasDerivAt_id' x)
    rw [one_div,inv_mul_cancel₀ (hp x).ne',sub_self] at hh
    exact hh
  refine ⟨f 0,hp 0,fun x => ?_⟩
  have hc := is_const_of_deriv_eq_zero (f := g) (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) x 0
  change seriesLog (f x) - x = seriesLog (f 0) - 0 at hc
  have he := congrArg seriesExp (sub_eq_iff_eq_add.mp hc)
  rwa [sub_zero,theorem_4_5_2_d,seriesExpLog (hp x),seriesExpLog (hp 0),exercise_4_5_3] at he

abbrev AnalyticExponentialUniqueness := @exercise_4_5_7

def expQuotient (m : ℕ) (x : ℝ) := seriesExp x / x^m

theorem exercise_4_5_8_hint (m : ℕ) :
    Tendsto (fun x : ℝ => expQuotient m (x+1) / expQuotient m x)
      atTop (𝓝 eulerNumber) := by
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
  rw [add_zero] at ht
  have h := (tendsto_const_nhds (x := eulerNumber)).div (ht.pow m) (by simp)
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hn := (seriesExpPositive x).ne'
  have he : 1+x⁻¹ = (x+1)/x := by field_simp
  rw [Pi.div_apply,expQuotient,expQuotient,theorem_4_5_2_d,he,div_pow]
  unfold eulerNumber definition_4_5_3
  field_simp

abbrev ExponentialGrowthRatio := exercise_4_5_8_hint

theorem expQuotientUnbounded (m : ℕ) : Tendsto (expQuotient m) atTop atTop := by
  obtain ⟨q,hq,he⟩ := exists_between p093_l27
  have hq' : 0 < q := zero_lt_one.trans hq
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((exercise_4_5_8_hint m).eventually (lt_mem_nhds he)).and (eventually_ge_atTop (1:ℝ)))
  have hn : 0 < N := zero_lt_one.trans_le (hN N le_rfl).2
  let A := seriesExp N / (N+1)^m
  have hp : 0 < A := div_pos (seriesExpPositive _) (by positivity)
  have hb (n : ℕ) (x : ℝ) (hx : N+n ≤ x) (hu : x ≤ N+n+1) :
      q^n * A ≤ expQuotient m x := by
    induction n generalizing x with
    | zero =>
      rw [Nat.cast_zero,add_zero] at hx hu
      rw [pow_zero,one_mul]
      exact div_le_div₀ (seriesExpPositive _).le (seriesExpStrictMono.monotone hx)
        (pow_pos (hn.trans_le hx) _) (pow_le_pow_left₀ (hn.trans_le hx).le hu m)
    | succ n ih =>
      rw [Nat.cast_succ] at hx hu
      have h : N ≤ x-1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have hf : 0 < expQuotient m (x-1) :=
        div_pos (seriesExpPositive _) (pow_pos (hn.trans_le h) _)
      have hs := (lt_div_iff₀ hf).mp (hN (x-1) h).1
      rw [sub_add_cancel] at hs
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (x-1) (by linarith) (by linarith)) hq'.le).trans hs.le
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (eventually_ge_atTop (b/A))).exists
  filter_upwards [eventually_ge_atTop (N+k)] with x hx
  have h : k ≤ ⌊x-N⌋₊ := Nat.le_floor (by linarith)
  apply ((div_le_iff₀ hp).mp (hk.trans (pow_le_pow_right₀ hq.le h))).trans
  exact hb _ x (by linarith [Nat.floor_le (show 0 ≤ x-N by
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])]) (by linarith [Nat.lt_floor_add_one (x-N)])

theorem exercise_4_5_8 (m : ℕ) (_hm : 0 < m) :
    Tendsto (fun x : ℝ => eulerNumber^x / x^m) atTop atTop := by
  apply (expQuotientUnbounded m).congr
  intro x
  rw [expQuotient,exercise_4_5_3]

abbrev ExponentialDominatesPowers := exercise_4_5_8

end

end Tao.Analysis2.Chapter04
