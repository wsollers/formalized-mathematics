import Copson.MetricSpaces.Chapter04.IntegralMetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set Filter Topology MeasureTheory
namespace Copson.MetricSpaces.Chapter04
open Chapter01

variable {a b center : ℝ}

def p064_l06 (a b center : ℝ) (n : ℕ) : C(Icc a b, ℝ) :=
  ⟨fun t => min 1 (max 0 (((n : ℝ) + 1) * (t.val - center))), by fun_prop⟩
abbrev Ramp := p064_l06

lemma rampBounds (n : ℕ) (t : Icc a b) :
    0 ≤ Ramp a b center n t ∧ Ramp a b center n t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma rampBefore (n : ℕ) (t : Icc a b) (before : t.val ≤ center) :
    Ramp a b center n t = 0 := by
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n : ℝ) + 1)
    (sub_nonpos.mpr before)
  simp [Ramp, p064_l06, max_eq_left nonpos]

lemma rampAfter (n : ℕ) (t : Icc a b) (after : 1 / ((n : ℝ) + 1) ≤ t.val - center) :
    Ramp a b center n t = 1 := by
  have large := (div_le_iff₀' (by positivity : 0 < (n : ℝ) + 1)).mp after
  exact min_eq_left (large.trans (le_max_right _ _))

theorem p064_l08 (n : ℕ) (t : Icc (-1 : ℝ) 1) :
    (t.val ≤ 0 → Ramp (-1) 1 0 n t = 0) ∧
    (0 ≤ t.val → t.val ≤ 1 / ((n : ℝ) + 1) → Ramp (-1) 1 0 n t = ((n : ℝ) + 1) * t.val) ∧
    (1 / ((n : ℝ) + 1) ≤ t.val → Ramp (-1) 1 0 n t = 1) := by
  refine ⟨rampBefore n t, fun positive small => ?_, fun large => rampAfter n t (by simpa using large)⟩
  have upper := (le_div_iff₀' (by positivity : 0 < (n : ℝ) + 1)).mp small
  simp [Ramp, p064_l06, max_eq_right (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) positive),
    min_eq_right upper]
abbrev RampPieces := p064_l08

private lemma vanishingPart {c d : ℝ} (ordered : c ≤ d) {error : ℝ → ℝ}
    (vanishes : ∀ x ∈ Icc c d, error x = 0) : (∫ t in c..d, error t) = 0 := by
  have equal : EqOn error (fun _ => 0) (uIcc c d) := by
    rw [uIcc_of_le ordered]
    exact vanishes
  rw [intervalIntegral.integral_congr equal]
  simp

theorem p064_l14 (left : a < center) (right : center < b) :
    CauchyFor (RootIntegratedSquare (left.trans right).le) (Ramp a b center) := by
  intro ε positive
  obtain ⟨width, valid, short⟩ := exists_between (lt_min (sub_pos.mpr right) (pow_pos positive 2))
  have endpoint : center + width ≤ b := by linarith [(lt_min_iff.mp short).1]
  obtain ⟨start, narrow⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds valid))
  refine ⟨start, fun m lateM n lateN => ?_⟩
  let ordered := (left.trans right).le
  let error := errorSquare ordered (Ramp a b center m) (Ramp a b center n)
  have integrable (c d : ℝ) : IntervalIntegrable error volume c d :=
    (continuousError _ _ _).intervalIntegrable _ _
  have before : (∫ t in a..center, error t) = 0 := by
    apply vanishingPart left.le
    intro t member
    have inside : t ∈ Icc a b := ⟨member.1, member.2.trans right.le⟩
    simp only [error, errorSquare, projIcc_of_mem _ inside, rampBefore m ⟨t, inside⟩ member.2,
      rampBefore n ⟨t, inside⟩ member.2, sub_self,
      zero_pow (by decide : 2 ≠ 0)]
  have after : (∫ t in center + width..b, error t) = 0 := by
    apply vanishingPart endpoint
    intro t member
    have inside : t ∈ Icc a b := ⟨by linarith [member.1], member.2⟩
    have full (i : ℕ) (late : i ≥ start) : Ramp a b center i ⟨t, inside⟩ = 1 :=
      rampAfter i _ (by change 1 / ((i : ℝ) + 1) ≤ t - center; linarith [member.1, narrow i late])
    simp only [error, errorSquare, projIcc_of_mem _ inside, full m lateM, full n lateN, sub_self,
      zero_pow (by decide : 2 ≠ 0)]
  have middle : (∫ t in center..center + width, error t) ≤ width := by
    calc
      _ ≤ ∫ _t in center..center + width, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by linarith) (integrable _ _)
          intervalIntegrable_const
        intro t _
        let point := projIcc a b ordered t
        obtain ⟨lowM, highM⟩ := rampBounds (center := center) m point
        obtain ⟨lowN, highN⟩ := rampBounds (center := center) n point
        change (Ramp a b center m point - Ramp a b center n point) ^ 2 ≤ 1
        nlinarith [mul_nonneg (sub_nonneg.mpr (show Ramp a b center m point -
          Ramp a b center n point ≤ 1 by linarith)) (show 0 ≤ 1 +
          (Ramp a b center m point - Ramp a b center n point) by linarith)]
      _ = width := by simp
  have nonnegative : 0 ≤ RootIntegratedSquare ordered (Ramp a b center m) (Ramp a b center n) :=
    Real.sqrt_nonneg _
  apply (sq_lt_sq₀ nonnegative positive.le).mp
  rw [integratedSquare]
  change (∫ t in a..b, error t) < ε ^ 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable a center) (integrable center b), before, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (integrable center (center + width))
      (integrable (center + width) b), after, add_zero]
  exact middle.trans_lt (lt_min_iff.mp short).2
abbrev RampsCauchyInIntegralMetric := @p064_l14

private lemma plateauLimit {ordered : a ≤ b} {terms : ℕ → C(Icc a b, ℝ)}
    {limit : C(Icc a b, ℝ)}
    (converges : Tendsto (fun n => RootIntegratedSquare ordered (terms n) limit) atTop (𝓝 0))
    {c d value : ℝ} (left : a ≤ c) (strict : c < d) (right : d ≤ b)
    (plateau : ∀ᶠ n in atTop, ∀ t ∈ Icc c d, terms n (projIcc a b ordered t) = value) :
    ∀ t ∈ Icc c d, limit (projIcc a b ordered t) = value := by
  let error := fun t => (value - limit (projIcc a b ordered t)) ^ 2
  have constant : Tendsto (fun _ : ℕ => ∫ t in c..d, error t) atTop (𝓝 0) := by
    apply (p064_l18 ordered terms limit converges left strict.le right).congr'
    filter_upwards [plateau] with n flat
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le strict.le]
    intro t member
    simp only [errorSquare, flat t member, error]
  have zero : (∫ t in c..d, error t) = 0 := tendsto_nhds_unique tendsto_const_nhds constant
  intro t member
  by_contra different
  have continuous : Continuous error :=
    (continuous_const.sub (limit.continuous.comp continuous_projIcc)).pow 2
  exact (intervalIntegral.integral_pos strict continuous.continuousOn (fun _ _ => sq_nonneg _)
    ⟨t, member, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm different))⟩).ne' zero

theorem p064_l21 (left : a < center) (right : center < b) (limit : C(Icc a b, ℝ))
    (converges : Tendsto (fun n => RootIntegratedSquare (left.trans right).le
      (Ramp a b center n) limit) atTop (𝓝 0)) :
    ∀ t ∈ Icc a center, limit (projIcc a b (left.trans right).le t) = 0 := by
  apply plateauLimit converges le_rfl left right.le
  refine Eventually.of_forall fun n t member => ?_
  rw [projIcc_of_mem _ (show t ∈ Icc a b from ⟨member.1, member.2.trans right.le⟩)]
  exact rampBefore _ _ member.2
abbrev LeftPlateauLimit := @p064_l21

theorem p064_l26 (left : a < center) (right : center < b) (limit : C(Icc a b, ℝ))
    (converges : Tendsto (fun n => RootIntegratedSquare (left.trans right).le
      (Ramp a b center n) limit) atTop (𝓝 0)) :
    ∀ t ∈ Ioc center b, limit (projIcc a b (left.trans right).le t) = 1 := by
  intro t member
  obtain ⟨c, greater, smaller⟩ := exists_between member.1
  refine plateauLimit converges (left.trans greater).le (smaller.trans_le member.2) le_rfl
    ?_ t ⟨smaller.le, member.2⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (sub_pos.mpr greater))] with n narrow x inside
  rw [projIcc_of_mem _ (show x ∈ Icc a b from ⟨(left.trans greater).le.trans inside.1, inside.2⟩)]
  apply rampAfter
  change 1 / ((n : ℝ) + 1) ≤ x - center
  linarith [inside.1]
abbrev RightPlateauLimit := @p064_l26

theorem p065_l06 (left : a < center) (right : center < b) :
    ¬∃ limit : C(Icc a b, ℝ), Tendsto (fun n => RootIntegratedSquare (left.trans right).le
      (Ramp a b center n) limit) atTop (𝓝 0) := by
  rintro ⟨limit, converges⟩
  have vanishes := p064_l21 left right limit converges center (right_mem_Icc.mpr left.le)
  have closed : IsClosed {t | limit (projIcc a b (left.trans right).le t) = 1} :=
    isClosed_eq (limit.continuous.comp continuous_projIcc) continuous_const
  have full := closure_minimal (show Ioc center b ⊆ {t | limit
    (projIcc a b (left.trans right).le t) = 1} from fun t => p064_l26 left right limit converges t)
    closed
  rw [closure_Ioc right.ne] at full
  exact zero_ne_one (vanishes.symm.trans (full (left_mem_Icc.mpr right.le)))
abbrev NoContinuousRampLimit := @p065_l06

theorem p064_l05 (ordered : a < b) : ¬CompleteFor (RootIntegratedSquare ordered.le) := by
  obtain ⟨center, left, right⟩ := exists_between ordered
  exact fun complete => p065_l06 left right (complete _ (p064_l14 left right))
abbrev IncompleteIntegratedContinuousFunctions := @p064_l05

end Copson.MetricSpaces.Chapter04
