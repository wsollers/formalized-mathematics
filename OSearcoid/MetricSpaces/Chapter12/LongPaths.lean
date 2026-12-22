import OSearcoid.MetricSpaces.Chapter12.Length
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter Real Metric Chapter03 Chapter11
open scoped Topology NNReal ENNReal

def wave (x : ℝ) := x * cos (π/x)

theorem p234_l05 : Continuous wave := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases zero : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε positive
    refine ⟨ε, positive, fun {t} near => ?_⟩
    simpa [wave, Real.dist_eq, abs_mul] using
      (mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one (π/t))).trans_lt
        (show |t| < ε by simpa [Real.dist_eq] using near)
  exact continuousAt_id.mul (Real.continuous_cos.continuousAt.comp
    (continuousAt_const.div continuousAt_id zero))
abbrev DampedCosineIsContinuousEvenAtTheOrigin := p234_l05

def tick (i : ℕ) := 1 / ((i : ℝ) + 1)

theorem p234_l06 (i : ℕ) : wave (tick i) = tick i * (-1)^(i+1) := by
  unfold wave tick
  rw [one_div ((i : ℝ) + 1), div_inv_eq_mul, mul_comm π, ← Nat.cast_add_one, Real.cos_nat_mul_pi]
abbrev ReciprocalTimesSampleAlternatingExtrema := p234_l06

theorem p234_l06_gap (i : ℕ) : tick i < |wave (tick i) - wave (tick (i+1))| := by
  rw [p234_l06, p234_l06, pow_succ _ (i+1), show
    tick i * (-1)^(i+1) - tick (i+1) * ((-1)^(i+1)* -1) =
      (tick i + tick (i+1)) * (-1)^(i+1) by ring, abs_mul, abs_pow]
  have positive (i) : 0 < tick i := by unfold tick; positivity
  simpa [abs_of_pos (add_pos (positive i) (positive (i+1)))] using
    (lt_add_of_pos_right (tick i) (positive (i+1)))
abbrev EachSuccessiveVerticalOscillationExceedsItsFirstReciprocalTime := p234_l06_gap

theorem reciprocalCrossings {X : Type*} [MetricSpace X] (f : unitInterval → X)
    (x : unitInterval → ℝ) (regular : Continuous x) (origin : x 0 = 0) (ends : 0 < x 1)
    (vertical : ∀ t u, |wave (x t) - wave (x u)| ≤ dist (f u) (f t)) :
    PathLength f = ∞ := by
  by_contra finite
  have decreasing : Antitone tick := fun i j before =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right before 1)
  have positive (n) : 0 < tick n := by unfold tick; positivity
  have tends : Tendsto tick atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, small⟩ := (tends.eventually (gt_mem_nhds ends)).exists
  let partialSums (n : ℕ) := ∑ i ∈ Finset.range n, tick i
  have diverges : Tendsto partialSums atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have crossing (n : ℕ) (later : k ≤ n) :
      ∃ t, x t = tick n ∧ distanceRun f t + partialSums n ≤ distanceRun f 1 + partialSums k := by
    induction n, later using Nat.le_induction with
    | base =>
      obtain ⟨t, member, value⟩ := intermediate_value_Icc
        (show (0 : unitInterval) ≤ 1 from zero_le_one) regular.continuousOn
        (show tick k ∈ Icc (x 0) (x 1) from ⟨origin.trans_le (positive k).le, small.le⟩)
      exact ⟨t, value, add_le_add (p235_l48 finite member.2) le_rfl⟩
    | succ n later previous =>
      obtain ⟨t, value, bound⟩ := previous
      obtain ⟨u, member, next⟩ := intermediate_value_Icc
        (show 0 ≤ t from unitInterval.nonneg') regular.continuousOn
        (show tick (n+1) ∈ Icc (x 0) (x t) from
          ⟨origin.trans_le (positive _).le, (decreasing (Nat.le_succ n)).trans_eq value.symm⟩)
      have gap := vertical t u
      rw [value, next] at gap
      refine ⟨u, next, ?_⟩
      rw [show partialSums (n+1) = partialSums n + tick n from Finset.sum_range_succ tick n]
      linarith [p234_l06_gap n, runBound finite member.2]
  obtain ⟨n, later, large⟩ := ((eventually_ge_atTop k).and
    (diverges.eventually (eventually_gt_atTop (distanceRun f 1 + partialSums k)))).exists
  obtain ⟨t, _, bound⟩ := crossing n later
  have nonnegative : 0 ≤ distanceRun f t := by rw [distanceRunEq]; exact ENNReal.toReal_nonneg
  linarith

theorem example_12_9_2 :
    Continuous (fun t : unitInterval => wave t) ∧ PathLength (fun t : unitInterval => wave t) = ∞ :=
  ⟨p234_l05.comp continuous_subtype_val, reciprocalCrossings _ (fun t => t.val)
    continuous_subtype_val rfl zero_lt_one (fun t u => by rw [dist_comm, Real.dist_eq])⟩
abbrev AContinuousRealPathWithInfiniteLength := example_12_9_2

def waveGraph := range (fun t : unitInterval => (!₂[t.val, wave t] : Plane))

theorem example_12_9_3_connected : IsPathConnected waveGraph := by
  unfold waveGraph
  exact isPathConnected_iff.mpr ⟨range_nonempty _, example_11_8_6
    (planeMap continuous_subtype_val (p234_l05.comp continuous_subtype_val))⟩
abbrev TheDampedOscillationGraphIsPathConnected := example_12_9_3_connected

theorem example_12_9_3_length (f : C(unitInterval, Plane)) (inside : ∀ t, f t ∈ waveGraph)
    (start : f 0 = 0) (finish : f 1 ≠ 0) : PathLength f = ∞ := by
  have coordinate (t) : wave (f t 0) = f t 1 := by
    obtain ⟨v, value⟩ := inside t
    rw [← value]; rfl
  have positive : 0 < f 1 0 := by
    obtain ⟨v, value⟩ := inside 1
    rw [← value]
    change 0 < v.val
    apply lt_of_le_of_ne v.property.1
    intro equal
    apply finish
    rw [← value]
    ext i; fin_cases i <;> simp [wave, ← equal]
  apply reciprocalCrossings f (fun t => f t 0) (by fun_prop) (by simp [start]) positive
  intro t u
  rw [coordinate, coordinate]
  exact (planeGaps (f u) (f t)).2
abbrev NoNontrivialPathFromTheOriginInTheGraphIsRectifiable := @example_12_9_3_length

def exteriorArc (t : unitInterval) := (-2 : ℂ) * Complex.exp (Complex.I * (↑(π*t.val) : ℂ))

theorem example_12_9_4_path :
    exteriorArc 0 = -2 ∧ exteriorArc 1 = 2 ∧
      (∀ t, 1 < ‖exteriorArc t‖) ∧ Continuous exteriorArc ∧ PathLength exteriorArc ≠ ∞ := by
  let k : ℝ≥0 := ⟨2*π, by positivity⟩
  have speed : LipschitzWith k exteriorArc := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    let z (t : unitInterval) := Complex.exp (Complex.I * (↑(π*t.val) : ℂ))
    have factor : exteriorArc t - exteriorArc u =
        -2 * z u * (Complex.exp (Complex.I * (↑(π*(t.val-u.val)) : ℂ)) - 1) := by
      unfold exteriorArc z
      rw [mul_sub π, Complex.ofReal_sub, mul_sub Complex.I, mul_sub, mul_one,
        mul_assoc (-2 : ℂ), ← Complex.exp_add, add_comm _ (_ - _), sub_add_cancel]
    rw [dist_eq_norm, factor, norm_mul, norm_mul, show ‖z u‖ = 1 from Complex.norm_exp_I_mul_ofReal _]
    have bound := Real.norm_exp_I_mul_ofReal_sub_one_le (x := π * (t.val-u.val))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos pi_pos] at bound
    rw [norm_neg, Complex.norm_two, mul_one, Subtype.dist_eq, Real.dist_eq]
    change 2 * _ ≤ (2 * π) * |t.val - u.val|
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨by simp [exteriorArc], by simp [exteriorArc, mul_comm Complex.I, Complex.exp_pi_mul_I],
    fun t => by
      rw [exteriorArc, norm_mul, Complex.norm_exp_I_mul_ofReal, norm_neg, Complex.norm_two]
      norm_num,
    speed.continuous, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exercise_12_15 speed 1)⟩
abbrev ARectifiableExteriorArcFromMinusTwoToTwo := example_12_9_4_path

private def diameterPoint (t : unitInterval) : ℂ := ((4*t.val-2 : ℝ) : ℂ)

private theorem diameterBound (t : unitInterval) : ‖diameterPoint t‖ ≤ 2 := by
  rw [diameterPoint, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [t.property.1, t.property.2]

private theorem diameterSpeed (t u : unitInterval) :
    dist (diameterPoint t) (diameterPoint u) = 4 * dist t u := by
  rw [dist_eq_norm, diameterPoint, diameterPoint, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, show 4*t.val-2-(4*u.val-2) = 4*(t.val-u.val) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), Subtype.dist_eq, Real.dist_eq]

private theorem strictExteriorLength (f : C(unitInterval, ℂ)) (start : f 0 = -2)
    (finish : f 1 = 2) (outside : ∀ t, 1 < ‖f t‖) (finite : PathLength f ≠ ∞) :
    4 < (PathLength f).toReal := by
  obtain ⟨t, _, crosses⟩ := intermediate_value_Icc
    (show (0 : unitInterval) ≤ 1 from zero_le_one)
    (show Continuous (fun u => (f u).re) by fun_prop).continuousOn
    (show (0 : ℝ) ∈ Icc (f 0).re (f 1).re by norm_num [start, finish])
  change (f t).re = 0 at crosses
  have vertical : (f t).im ≠ 0 := by
    intro zero
    have vanishes : f t = 0 := Complex.ext crosses zero
    have := outside t
    norm_num [vanishes] at this
  have first : 2 < dist (f 0) (f t) := by
    rw [dist_eq_norm, start]
    simpa [crosses] using (Complex.abs_re_lt_norm (z := -2 - f t)).mpr (by simp [vertical])
  have last : 2 < dist (f t) (f 1) := by
    rw [dist_eq_norm, finish]
    simpa [crosses] using (Complex.abs_re_lt_norm (z := f t - 2)).mpr (by simp [vertical])
  have fromStart := runBound finite (show (0 : unitInterval) ≤ t from unitInterval.nonneg')
  have toFinish := runBound finite (show t ≤ (1 : unitInterval) from unitInterval.le_one')
  rw [show distanceRun f 0 = 0 from variationOnFromTo.self _ _ _] at fromStart
  change 4 < (PrefixLength f 1).toReal
  rw [← distanceRunEq]
  linarith

theorem example_12_9_4_shorter (f : C(unitInterval, ℂ)) (start : f 0 = -2)
    (finish : f 1 = 2) (outside : ∀ t, 1 < ‖f t‖) (finite : PathLength f ≠ ∞) :
    ∃ h : C(unitInterval, ℂ), h 0 = -2 ∧ h 1 = 2 ∧
      (∀ t, 1 < ‖h t‖) ∧ PathLength h < PathLength f := by
  let L := (PathLength f).toReal
  have longer : 4 < L := strictExteriorLength f start finish outside finite
  obtain ⟨g, begins, ends, trace, speed, _⟩ := theorem_12_9_7 f finite (by linarith)
  obtain ⟨s, _, minimum⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set unitInterval).Nonempty) f.continuous.norm.continuousOn
  let radius := ‖f s‖
  have room : 1 < radius := outside s
  let weight := (radius-1)/(2*(radius+2))
  have denom : 0 < 2*(radius+2) := by linarith
  have positive : 0 < weight := div_pos (sub_pos.mpr room) denom
  have small : 0 < 1-weight := sub_pos.mpr ((div_lt_one denom).mpr (by linarith))
  have slack : 1 < (1-weight)*radius - weight*2 := by
    have scale : weight * (2*(radius+2)) = radius-1 := div_mul_cancel₀ _ denom.ne'
    nlinarith
  let h : C(unitInterval, ℂ) := ⟨fun t => (1-weight) • g t + weight • diameterPoint t,
    by unfold diameterPoint; fun_prop⟩
  have endpoints (z : ℂ) : (1-weight) • z + weight • z = z := by
    rw [← add_smul, sub_add_cancel, one_smul]
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · change (1-weight) • g 0 + weight • diameterPoint 0 = _
    rw [begins, start, show diameterPoint 0 = -2 by norm_num [diameterPoint], endpoints]
  · change (1-weight) • g 1 + weight • diameterPoint 1 = _
    rw [ends, finish, show diameterPoint 1 = 2 by norm_num [diameterPoint], endpoints]
  · intro t
    have low : radius ≤ ‖g t‖ := by
      obtain ⟨u, equal⟩ := (show g t ∈ range f from trace ▸ mem_range_self t)
      rw [← equal]; exact isMinOn_iff.mp minimum u trivial
    apply slack.trans_le
    apply (sub_le_sub (mul_le_mul_of_nonneg_left low small.le)
      (mul_le_mul_of_nonneg_left (diameterBound t) positive.le)).trans
    have lowerBound := norm_sub_norm_le ((1-weight) • g t) (-(weight • diameterPoint t))
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos small, abs_of_pos positive, sub_neg_eq_add] at lowerBound
    exact lowerBound
  let k : ℝ≥0 := ⟨(1-weight)*L + weight*4,
    add_nonneg (mul_nonneg small.le ENNReal.toReal_nonneg) (by positivity)⟩
  have estimate : LipschitzWith k h := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    change dist ((1-weight) • g t + weight • diameterPoint t)
      ((1-weight) • g u + weight • diameterPoint u) ≤ ((1-weight)*L + weight*4)*dist t u
    rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos small,
      abs_of_pos positive, ← dist_eq_norm, ← dist_eq_norm, diameterSpeed, add_mul,
      mul_assoc, mul_assoc weight]
    exact add_le_add (mul_le_mul_of_nonneg_left (speed.dist_le_mul t u) small.le) le_rfl
  apply lt_of_le_of_lt (exercise_12_15 estimate 1)
  rw [Set.Icc.coe_one, mul_one]
  have improved : (k : ℝ) < L := by
    change (1-weight)*L + weight*4 < L
    linarith [mul_lt_mul_of_pos_left longer positive]
  exact ((ENNReal.ofReal_lt_ofReal_iff (show 0 < L by linarith)).mpr improved).trans_eq
    (ENNReal.ofReal_toReal finite)
abbrev EveryRectifiableExteriorCrossingAdmitsAShorterExteriorCrossing :=
  example_12_9_4_shorter

end OSearcoid.MetricSpaces.Chapter12
