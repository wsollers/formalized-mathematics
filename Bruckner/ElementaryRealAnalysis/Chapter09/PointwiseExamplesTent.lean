import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! §9.2. The shrinking tents have proper tagged integrals. We first compute
their areas on the three closed pieces, then use the Chapter 8 bridge. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter MeasureTheory Chapter08
open scoped Topology

noncomputable section

abbrev p564_l10 (n : ℕ) (x : ℝ) : ℝ :=
  let r := (n : ℝ) + 1
  max 0 (min (4 * r ^ 2 * x) (4 * r - 4 * r ^ 2 * x))

abbrev MovingTent := p564_l10

private theorem tentContinuous (n : ℕ) : Continuous (MovingTent n) := by
  let r := (n : ℝ) + 1
  have h : Continuous (fun x : ℝ => 4 * r ^ 2 * x) := continuous_const.mul continuous_id
  exact continuous_const.max (h.min (continuous_const.sub h))

theorem figure_9_2 (n : ℕ) :
    let r := (n : ℝ) + 1
    0 < 1 / (2 * r) ∧ 1 / (2 * r) < 1 / r ∧ 1 / r ≤ 1 ∧
      MovingTent n 0 = 0 ∧ MovingTent n (1 / (2 * r)) = 2 * r ∧ MovingTent n (1 / r) = 0 ∧
      EqOn (MovingTent n) (fun x => 4 * r ^ 2 * x) (Icc 0 (1 / (2 * r))) ∧
      EqOn (MovingTent n) (fun x => 4 * r - 4 * r ^ 2 * x) (Icc (1 / (2 * r)) (1 / r)) ∧
      EqOn (MovingTent n) (fun _ => 0) (Icc (1 / r) 1) := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hr₂ : 0 < 2 * r := by positivity
  have ha : 0 < 1 / (2 * r) := by positivity
  have hab : 1 / (2 * r) < 1 / r := one_div_lt_one_div_of_lt hr (by linarith)
  have hb : 1 / r ≤ 1 := by
    rw [div_le_iff₀ hr, one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hl : EqOn (MovingTent n) (fun x => 4 * r ^ 2 * x) (Icc 0 (1 / (2 * r))) := by
    intro x hx
    have he := (le_div_iff₀ hr₂).mp hx.2
    have h : 4 * r ^ 2 * x ≤ 4 * r - 4 * r ^ 2 * x := by
      nlinarith [mul_le_mul_of_nonneg_left he hr.le]
    have h' : 0 ≤ 4 * r ^ 2 * x := mul_nonneg (by positivity) hx.1
    change max 0 (min (4 * r ^ 2 * x) (4 * r - 4 * r ^ 2 * x)) = 4 * r ^ 2 * x
    rw [min_eq_left h, max_eq_right h']
  have hm : EqOn (MovingTent n) (fun x => 4 * r - 4 * r ^ 2 * x)
      (Icc (1 / (2 * r)) (1 / r)) := by
    intro x hx
    have h₁ := (div_le_iff₀ hr₂).mp hx.1
    have h₂ := (le_div_iff₀ hr).mp hx.2
    have h : 4 * r - 4 * r ^ 2 * x ≤ 4 * r ^ 2 * x := by
      nlinarith [mul_le_mul_of_nonneg_left h₁ hr.le]
    have h' : 0 ≤ 4 * r - 4 * r ^ 2 * x := by
      nlinarith [mul_le_mul_of_nonneg_left h₂ hr.le]
    change max 0 (min (4 * r ^ 2 * x) (4 * r - 4 * r ^ 2 * x)) = 4 * r - 4 * r ^ 2 * x
    rw [min_eq_right h, max_eq_right h']
  have hz : EqOn (MovingTent n) (fun _ => 0) (Icc (1 / r) 1) := by
    intro x hx
    have he := (div_le_iff₀ hr).mp hx.1
    have h : 4 * r - 4 * r ^ 2 * x ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left he hr.le]
    exact max_eq_left ((min_le_right _ _).trans h)
  refine ⟨ha, hab, hb, ?_, ?_, hz (left_mem_Icc.mpr hb), hl, hm, hz⟩
  · simpa only [mul_zero] using hl (left_mem_Icc.mpr ha.le)
  · rw [hl (right_mem_Icc.mpr ha.le)]
    field_simp <;> ring

abbrev ShrinkingTentVerticesAndAffinePieces := figure_9_2

private theorem tentArea (n : ℕ) : (∫ x in (0 : ℝ)..1, MovingTent n x) = 1 := by
  let r := (n : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨ha, hab, hb, _, _, _, hl, hm, hz⟩ := figure_9_2 n
  have hi (a b : ℝ) := (tentContinuous n).intervalIntegrable (μ := volume) a b
  have hleft : (∫ x in (0 : ℝ)..(1 / (2 * r)), MovingTent n x) = 1 / 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..(1 / (2 * r)), 4 * r ^ 2 * x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ha.le]
        exact hl
      _ = 1 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        field_simp <;> ring
  have hright : (∫ x in (1 / (2 * r))..(1 / r), MovingTent n x) = 1 / 2 := by
    have hlin : IntervalIntegrable (fun x : ℝ => 4 * r ^ 2 * x) volume (1 / (2 * r)) (1 / r) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    calc
      _ = ∫ x in (1 / (2 * r))..(1 / r), 4 * r - 4 * r ^ 2 * x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        exact hm
      _ = 1 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hlin,
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
          integral_id]
        field_simp <;> ring
  have htail : (∫ x in (1 / r)..1, MovingTent n x) = 0 := by
    calc
      _ = ∫ _ in (1 / r)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hb]
        exact hz
      _ = 0 := intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / r)) (hi (1 / r) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / (2 * r)))
      (hi (1 / (2 * r)) (1 / r)), hleft, hright, htail]
  norm_num

theorem example_9_6 :
    (∀ n, ContinuousOn (MovingTent n) (Icc 0 1)) ∧
      PointwiseLimitOn MovingTent (fun _ => 0) (Icc 0 1) ∧
      (∀ n, HasRiemannIntegral (MovingTent n) 0 1 1) ∧
      HasRiemannIntegral (fun _ => 0) 0 1 0 ∧
      ∀ (A : ℕ → ℝ) (I : ℝ), (∀ n, HasRiemannIntegral (MovingTent n) 0 1 (A n)) →
        HasRiemannIntegral (fun _ => 0) 0 1 I → Tendsto A atTop (𝓝 1) ∧ ¬ Tendsto A atTop (𝓝 I) := by
  have hi (n : ℕ) : HasRiemannIntegral (MovingTent n) 0 1 1 := by
    have h := continuous_hasRiemannIntegral zero_lt_one (tentContinuous n).continuousOn
    rwa [tentArea n] at h
  have hz : HasRiemannIntegral (fun _ => 0) 0 1 0 := by
    simpa only [intervalIntegral.integral_zero] using
      (continuous_hasRiemannIntegral (f := fun _ => 0) zero_lt_one continuousOn_const)
  refine ⟨fun n => (tentContinuous n).continuousOn, ?_, hi, hz, ?_⟩
  · intro x hx
    apply tendsto_const_nhds.congr'
    rcases hx.1.eq_or_lt with he | hp
    · subst x
      exact Eventually.of_forall fun n => (figure_9_2 n).2.2.2.1.symm
    · have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
      obtain ⟨_, _, _, _, _, _, _, _, htail⟩ := figure_9_2 n
      exact (htail (show x ∈ Icc (1 / ((n : ℝ) + 1)) 1 from ⟨hn.le, hx.2⟩)).symm
  · intro A I hA hI
    have ht : Tendsto A atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => exercise_8_2_2 (hi n) (hA n))
    exact ⟨ht, fun h => one_ne_zero ((tendsto_nhds_unique ht h).trans (exercise_8_2_2 hI hz))⟩

abbrev ShrinkingUnitAreaTentsConvergePointwiseToZero := example_9_6

/-- The integrability question has a separate existence clause. These
continuous regularizations approach the reciprocal off zero and vanish at zero. -/
theorem p563_l06 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, ContinuousOn (F n) (Icc 0 1)) ∧
      (∀ n, RiemannIntegrable (F n) 0 1) ∧ PointwiseLimitOn F f (Icc 0 1) ∧
      ¬ RiemannIntegrable f 0 1 := by
  let F := fun (n : ℕ) (x : ℝ) => x / (x ^ 2 + 1 / ((n : ℝ) + 1))
  let f := fun x : ℝ => x / x ^ 2
  have hc (n : ℕ) : ContinuousOn (F n) (Icc 0 1) := by
    have hn (x : ℝ) : x ^ 2 + 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (continuous_id.div₀ ((continuous_pow 2).add continuous_const) hn).continuousOn
  refine ⟨F, f, hc, fun n => p533_l42 zero_lt_one (hc n), ?_, ?_⟩
  · intro x _
    by_cases hx : x = 0
    · subst x
      simpa only [F, f, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hd : Tendsto (fun n : ℕ => x ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x ^ 2)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := x ^ 2)).add ht
      exact (tendsto_const_nhds (x := x)).div hd (pow_ne_zero 2 hx)
  · apply exercise_8_2_14
    rintro ⟨M, hM⟩
    let r := |M| + 1
    have hr : 0 < r := by unfold r; positivity
    have hx : 1 / r ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_iff₀ hr).mpr ?_⟩
      rw [one_mul]
      exact le_add_of_nonneg_left (abs_nonneg M)
    have he : f (1 / r) = r := by
      unfold f
      field_simp <;> ring
    have hb := hM _ hx
    rw [he, abs_of_pos hr] at hb
    unfold r at hb
    linarith [le_abs_self M]

abbrev ContinuousApproximantsCanHaveNoProperRiemannLimitIntegral := p563_l06

end

end Bruckner.ElementaryRealAnalysis.Chapter09
