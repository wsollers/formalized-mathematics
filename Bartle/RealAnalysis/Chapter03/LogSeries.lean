import Bartle.RealAnalysis.Chapter03.SeriesExercises

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology

def descendingTail (f : ℝ → ℝ) :=
  ∀ᶠ a in atTop, 0 < f a ∧ ∀ b ≥ a, f b ≤ f a

def logTier (f : ℝ → ℝ) (x : ℝ) := f (Real.log x)/x
def sample (f : ℝ → ℝ) : SeqR := fun n => f n

private theorem sample_eq (f : ℝ → ℝ) : sample f = (fun n : ℕ => f n) := rfl
variable {f : ℝ → ℝ} {c : ℝ}

theorem descendingPowers (hc : 0 < c) : descendingTail (fun x : ℝ => 1/x^c) := by
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact ⟨by positivity,fun b hb => one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow ha.le hb hc.le)⟩

theorem descendingLog (h : descendingTail f) : descendingTail (logTier f) := by
  obtain ⟨K,p⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually (eventually_ge_atTop K)] with a ha e
  refine ⟨div_pos (p _ e).1 ha,fun b hb => ?_⟩
  have k := Real.log_le_log ha hb
  exact div_le_div₀ (p _ e).1.le ((p _ e).2 _ k) ha hb

theorem sampledOrdered (h : descendingTail f) : ordered (sample f) ↔ Summable (sample f) := by
  let g : SeqR := fun n => max 0 (sample f n)
  have e : ∀ᶠ n in atTop, sample f n = g n :=
    (example_3_6_2_a.eventually h).mono fun _ p => (max_eq_right p.1.le).symm
  rw [exercise_3_7_2 e,orderedNonneg (fun _ _ => le_max_left _ _)]
  exact summable_congr_atTop (e.mono fun _ he => he.symm)

theorem scaleLog (h : descendingTail f) :
    Summable (fun n : ℕ => f (n*Real.log 2)) ↔ Summable (sample f) := by
  have a : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have b : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have k : Tendsto (fun n : ℕ => n*Real.log 2) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (by linarith : 0 < Real.log 2)).mpr example_3_6_2_a
  obtain ⟨K,p⟩ := eventually_atTop.mp h
  constructor
  · intro t
    refine t.of_norm_bounded_eventually_nat ?_
    filter_upwards [k.eventually (eventually_ge_atTop K),example_3_6_2_a.eventually
      (eventually_ge_atTop K)] with n hn e
    rw [Real.norm_eq_abs,sample,abs_of_pos (p _ e).1]
    exact (p _ hn).2 _ (mul_le_of_le_one_right (by positivity) b.le)
  intro t
  have g (d : ℕ) : Summable (fun n : ℕ => f (((2*n+d:ℕ):ℝ)*Real.log 2)) := by
    refine t.of_norm_bounded_eventually_nat ?_
    filter_upwards [example_3_6_2_a.eventually (eventually_ge_atTop K)] with n hn
    have e : (n:ℝ) ≤ ((2*n+d:ℕ):ℝ)*Real.log 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs,abs_of_pos (p _ (hn.trans e)).1]
    exact (p _ hn).2 _ e
  exact Summable.even_add_odd (by simpa only [Nat.add_zero] using g 0) (g 1)

-- 107:72-83 LogarithmicCondensation
theorem p107_l72 (h : descendingTail f) : ordered (sample (logTier f)) ↔ ordered (sample f) := by
  have g := descendingLog h
  have t := example_3_6_2_a.eventually g
  have q : 0 ≤ᶠ[atTop] sample (logTier f) := t.mono fun _ e => e.1.le
  have m : ∀ᶠ n in atTop, sample (logTier f) (n+1) ≤ sample (logTier f) n :=
    t.mono fun n e => e.2 _ (by simp)
  have e : condensed (sample (logTier f)) = fun n : ℕ => f (n*Real.log 2) := by
    funext n
    simp only [condensed,sample,logTier,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    field_simp
  rw [sampledOrdered g,sampledOrdered h,← summable_condensed_iff_of_eventually_nonneg q m]
  change Summable (condensed (sample (logTier f))) ↔ _
  rw [e,scaleLog h]

theorem cancelLeadingPower (n : ℕ) (y : ℝ) :
    (2:ℝ)^n*(1/(2^n*y)) = 1/y := by
  rw [mul_comm ((2:ℝ)^n) y,← div_div,mul_div_cancel₀ _ (by positivity)]

-- 376:79-80 CondensedLogHarmonic
theorem hint_3_7_14_a (n : ℕ) : (2:ℝ)^n * (1/(2^n*Real.log (2^n))) = 1/(n*Real.log 2) := by
  rw [Real.log_pow,cancelLeadingPower]
-- 107:72-76 OneLogDiverges
theorem exercise_3_7_14_a : divergent (fun n => 1/((n:ℝ)*Real.log n)) := by
  have t := mt (p107_l72 (descendingPowers (c := 1) one_pos)).mp
    (by simpa [sample_eq] using example_3_7_6_b.2)
  simpa [sample_eq,logTier,div_eq_mul_inv,mul_comm,divergent] using t
-- 107:75-76 TwoLogsDiverge
theorem exercise_3_7_14_b : divergent (fun n => 1/((n:ℝ)*Real.log n*Real.log (Real.log n))) := by
  have t := mt (p107_l72 (descendingLog (descendingPowers (c := 1) one_pos))).mp
    (by simpa [sample_eq,logTier,div_eq_mul_inv,mul_comm,divergent] using exercise_3_7_14_a)
  simpa [sample_eq,logTier,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,divergent] using t
-- 107:77-78 ThreeLogsDiverge
theorem exercise_3_7_14_c : divergent (fun n =>
    1/((n:ℝ)*Real.log n*Real.log (Real.log n)*Real.log (Real.log (Real.log n)))) := by
  have t := mt (p107_l72 (descendingLog (descendingLog (descendingPowers (c := 1) one_pos)))).mp
    (by simpa [sample_eq,logTier,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,divergent] using exercise_3_7_14_b)
  simpa [sample_eq,logTier,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,divergent] using t

-- 377:3-4 CondensedLogPower
theorem hint_3_7_15_a (c : ℝ) (n : ℕ) :
    (2:ℝ)^n * (1/(2^n*(Real.log (2^n))^c)) = 1/(n:ℝ)^c*(1/(Real.log 2)^c) := by
  rw [Real.log_pow,Real.mul_rpow (by positivity) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  rw [one_div_mul_one_div,cancelLeadingPower]
-- 107:80-83 LogPowerConverges
theorem exercise_3_7_15_a (p : 1 < c) : ordered (fun n => 1/((n:ℝ)*(Real.log n)^c)) := by
  have t := (p107_l72 (descendingPowers (zero_lt_one.trans p))).mpr (example_3_7_6_d p)
  simpa [sample_eq,logTier,div_eq_mul_inv,mul_comm] using t
-- 107:80-83 IteratedLogPowerConverges
theorem exercise_3_7_15_b (p : 1 < c) :
    ordered (fun n => 1/((n:ℝ)*Real.log n*(Real.log (Real.log n))^c)) := by
  have t := (p107_l72 (descendingLog (descendingPowers (zero_lt_one.trans p)))).mpr
    (by simpa [sample_eq,logTier,div_eq_mul_inv,mul_comm] using exercise_3_7_15_a p)
  simpa [sample_eq,logTier,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using t

abbrev LogarithmicCondensation := @p107_l72
abbrev CondensedLogHarmonic := @hint_3_7_14_a
abbrev OneLogDiverges := @exercise_3_7_14_a
abbrev TwoLogsDiverge := @exercise_3_7_14_b
abbrev ThreeLogsDiverge := @exercise_3_7_14_c
abbrev CondensedLogPower := @hint_3_7_15_a
abbrev LogPowerConverges := @exercise_3_7_15_a
abbrev IteratedLogPowerConverges := @exercise_3_7_15_b

end
end Bartle.RealAnalysis.Chapter03
