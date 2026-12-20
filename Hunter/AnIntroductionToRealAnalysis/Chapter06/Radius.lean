import Hunter.AnIntroductionToRealAnalysis.Chapter06.UpperLimits
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Filter.ENNReal

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Chapter05 FormalMultilinearSeries
open scoped NNReal ENNReal Polynomial

def definition_6_1 (a : ℕ → ℝ) (c : ℝ) (n : ℕ) (x : ℝ) := a n * (x - c) ^ n

abbrev Terms := definition_6_1
abbrev atPoint (a : ℕ → ℝ) (c x : ℝ) := fun n => Terms a c n x
abbrev radius (a : ℕ → ℝ) := (ofScalars ℝ a).radius
def value (a : ℕ → ℝ) (c x : ℝ) := ∑' n, Terms a c n x
def p079_l55 (a : ℕ → ℝ) (c : ℝ) := {x | Converges (atPoint a c x)}
abbrev ConvergenceInterval := p079_l55

def definition_6_3 (a : ℕ → ℝ) (c : ℝ) (R : ℝ≥0∞) :=
  (∀ x, ‖x - c‖ₑ < R → Converges (atPoint a c x)) ∧
  (∀ x, R < ‖x - c‖ₑ → ¬ Converges (atPoint a c x))

abbrev IsRadius := definition_6_3

variable {a b : ℕ → ℝ} {c x y : ℝ} {r : ℝ≥0} {R : ℝ≥0∞}

theorem p077_l07 (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : Terms a 0 n x = a n * x ^ n := by
  simp [Terms, definition_6_1]

abbrev OriginTerm := p077_l07

theorem p077_l13 (h : ∀ᶠ n in atTop, a n = 0) :
    radius a = ⊤ ∧ ∃ p : ℝ[X], ∀ x, Ordered (atPoint a 0 x) (p.eval x) := by
  refine ⟨(ofScalars ℝ a).radius_eq_top_of_eventually_eq_zero
    (h.mono fun n hn => ofScalars_eq_zero_of_scalar_zero ℝ hn), ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (a n) * Polynomial.X ^ n, fun t => ?_⟩
  apply ordered_of_hasSum
  have eq : Polynomial.eval t (∑ n ∈ Finset.range N, Polynomial.C (a n) * Polynomial.X ^ n) =
      ∑ n ∈ Finset.range N, atPoint a 0 t n := by
    change (Polynomial.evalRingHom t) _ = _
    rw [map_sum]
    simp [atPoint, p077_l07]
  rw [eq]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    simp [atPoint, p077_l07, hN n (by simpa using hn)]

abbrev FiniteCoefficientsPolynomial := @p077_l13

theorem p078_l34 (a : ℕ → ℝ) (c x : ℝ) :
    atPoint a c x = atPoint a 0 (x - c) := by
  funext n
  simp [atPoint, Terms, definition_6_1]

abbrev TranslateArgument := p078_l34

lemma center_sum (a : ℕ → ℝ) (c : ℝ) : Ordered (atPoint a c c) (a 0) := by
  apply ordered_of_hasSum
  have h : ∀ n ∉ ({0} : Finset ℕ), atPoint a c c n = 0 := by
    intro n hn
    simp [atPoint, Terms, definition_6_1, zero_pow (show n ≠ 0 by simpa using hn)]
  simpa [atPoint, Terms, definition_6_1] using
    (show HasSum (atPoint a c c) _ from hasSum_sum_of_ne_finset_zero h)

lemma norm_power (a : ℕ → ℝ) (c x : ℝ) (n : ℕ) :
    ‖Terms a c n x‖ = ‖ofScalars ℝ a n‖ * (‖x - c‖₊ : ℝ) ^ n := by
  rw [Terms, definition_6_1, norm_mul, norm_pow, ofScalars_norm]
  rfl

theorem p078_l56 (h : Converges (atPoint a c y)) :
    Tendsto (atPoint a c y) atTop (𝓝 0) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, |Terms a c n y| ≤ M) ∧ ‖y - c‖ₑ ≤ radius a := by
  have ht := theorem_6_30 h
  have hu := ht.norm
  obtain ⟨M, hM⟩ := hu.bddAbove_range
  refine ⟨ht, ⟨M, (norm_nonneg _).trans (hM (mem_range_self 0)),
    fun n => hM (mem_range_self n)⟩, ?_⟩
  apply (ofScalars ℝ a).le_radius_of_tendsto (r := ‖y - c‖₊) (l := ‖(0 : ℝ)‖)
  simpa only [atPoint, norm_power] using hu

abbrev OrderedBoundOnRadius := @p078_l56

theorem p078_l61 (hy : y ≠ c) (h : Converges (atPoint a c y)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |x - c| < |y - c| →
      |(x - c) / (y - c)| < 1 ∧ ∀ n,
        |Terms a c n x| ≤ M * |(x - c) / (y - c)| ^ n := by
  obtain ⟨M, hp, hM⟩ := (p078_l56 h).2.1
  have hne := sub_ne_zero.mpr hy
  refine ⟨M, hp, fun t ht => ⟨by rw [abs_div]; exact (div_lt_one (abs_pos.mpr hne)).mpr ht,
    fun n => ?_⟩⟩
  have he : Terms a c n t = Terms a c n y * ((t - c) / (y - c)) ^ n := by
    unfold Terms definition_6_1
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hne]
  rw [he, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

abbrev GeometricMajorization := @p078_l61

lemma inside_sum (h : ‖x - c‖ₑ < radius a) :
    HasSum (atPoint a c x) (value a c x) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simp only [atPoint, norm_power]
  exact (ofScalars ℝ a).summable_norm_mul_pow (r := ‖x - c‖₊) h

theorem p078_l91 (h : Converges (atPoint a c y)) (hx : |x - c| < |y - c|) :
    Absolute (atPoint a c x) := by
  have e : ‖x - c‖ₑ < ‖y - c‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr hx
  exact absolute_iff.mpr (inside_sum (e.trans_le (p078_l56 h).2.2)).summable

abbrev SmallerDistancesAbsolute := @p078_l91

theorem p079_l18 {s r : ℝ} (hr : 0 ≤ r) (hr' : r < s)
    (hs : ENNReal.ofReal s < radius a) (c : ℝ) :
    r / s < 1 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |x - c| ≤ r → ∀ n,
      |Terms a c n x| ≤ |a n * s ^ n| * (r / s) ^ n ∧
        |a n * s ^ n| * (r / s) ^ n ≤ M * (r / s) ^ n := by
  have hp := hr.trans_lt hr'
  have he : ‖s - (0 : ℝ)‖ₑ < radius a := by
    rwa [sub_zero, Real.enorm_eq_ofReal_abs, abs_of_pos hp]
  have hu : Converges (atPoint a 0 s) := ⟨_, ordered_of_hasSum (inside_sum he)⟩
  obtain ⟨M, hM, hb⟩ := (p078_l56 hu).2.1
  refine ⟨(div_lt_one hp).mpr hr', M, hM, ?_⟩
  intro t ht n
  constructor
  · rw [Terms, definition_6_1, abs_mul, abs_pow, abs_mul, abs_pow, abs_of_pos hp,
      mul_assoc, ← mul_pow, mul_div_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht n) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by simpa only [p077_l07] using hb n) (by positivity)

abbrev UniformGeometricMajorant := @p079_l18

lemma scalar_ball (a : ℕ → ℝ) (c : ℝ) (hr : 0 < radius a) :
    HasFPowerSeriesOnBall (value a c) (ofScalars ℝ a) c (radius a) := by
  refine ⟨le_rfl, hr, fun {z} hz => ?_⟩
  have h : ‖c + z - c‖ₑ < radius a := by simpa [edist_eq_enorm_sub] using hz
  have hs := inside_sum h
  unfold atPoint Terms definition_6_1 at hs
  simpa only [add_sub_cancel_left, ofScalars_apply_eq, smul_eq_mul] using hs

theorem p079_l17 (a : ℕ → ℝ) (c : ℝ) (hr : (r : ℝ≥0∞) < radius a) :
    uniformSum (Terms a c) (value a c) {t | |t - c| ≤ (r : ℝ)} ∧
    ContinuousOn (value a c) {t | |t - c| ≤ (r : ℝ)} := by
  have hu : uniformSum (Terms a c) (value a c) {t | |t - c| ≤ (r : ℝ)} := by
    apply tendstoUniformlyOn_tsum_nat ((ofScalars ℝ a).summable_norm_mul_pow hr)
    intro n y hy
    rw [norm_power]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
  refine ⟨hu, theorem_5_16 (fun n => ?_) hu⟩
  unfold Prefix p069_l33 Terms definition_6_1
  fun_prop

abbrev UniformOnClosedSubradius := @p079_l17

theorem theorem_6_2 (a : ℕ → ℝ) (c : ℝ) :
    IsRadius a c (radius a) ∧
    (∀ x, ‖x - c‖ₑ < radius a → Absolute (atPoint a c x)) ∧
    (∀ r : ℝ≥0, (r : ℝ≥0∞) < radius a →
      uniformSum (Terms a c) (value a c) {t | |t - c| ≤ (r : ℝ)}) ∧
    ContinuousOn (value a c) (Metric.eball c (radius a)) := by
  refine ⟨⟨fun x h => ⟨_, ordered_of_hasSum (inside_sum h)⟩,
    fun x h hc => h.not_ge (p078_l56 hc).2.2⟩,
    fun x h => absolute_iff.mpr (inside_sum h).summable, fun _ h => (p079_l17 a c h).1, ?_⟩
  intro t ht
  have hp : 0 < radius a := bot_le.trans_lt (Metric.mem_eball.mp ht)
  exact ((scalar_ball a c hp).analyticOnNhd t ht).continuousAt.continuousWithinAt

abbrev PowerSeriesRadiusTheorem := theorem_6_2

lemma point_dist (c : ℝ) (r : ℝ≥0) : ‖c + (r : ℝ) - c‖ₑ = (r : ℝ≥0∞) := by simp

theorem p079_l03 (a : ℕ → ℝ) (c : ℝ) :
    radius a = ⨆ x ∈ ConvergenceInterval a c, ‖x - c‖ₑ := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    have h := (theorem_6_2 a c).1.1 (c + (r : ℝ)) (by rwa [point_dist])
    exact le_iSup_of_le (c + (r : ℝ)) (le_iSup_of_le h (point_dist c r).ge)
  · exact iSup_le fun _ => iSup_le fun h => (p078_l56 h).2.2

abbrev SupremumOfConvergentDistances := p079_l03

theorem p079_l48 : IsRadius a c R ↔ radius a = R := by
  refine ⟨fun h => le_antisymm ?_ ?_, fun he => he ▸ (theorem_6_2 a c).1⟩
  · rw [p079_l03 a c]
    exact iSup_le fun x => iSup_le fun hx => le_of_not_gt fun ht => h.2 x ht hx
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    rw [← point_dist c r]
    exact (p078_l56 (h.1 _ (by rwa [point_dist]))).2.2

abbrev UniqueRadius := @p079_l48

theorem p079_l11 (h : radius a = 0) (c : ℝ) : ConvergenceInterval a c = {c} := by
  ext t
  constructor
  · intro ht
    have he := (p078_l56 (a := a) (c := c) (y := t) ht).2.2
    simpa [h, sub_eq_zero] using he
  · rintro rfl
    exact ⟨_, center_sum _ _⟩

abbrev RadiusZeroSingleton := @p079_l11

theorem p079_l15 (h : radius a = ⊤) (c x : ℝ) : Absolute (atPoint a c x) :=
  (theorem_6_2 a c).2.1 x (by rw [h]; exact ENNReal.coe_lt_top)

abbrev InfiniteRadiusEntire := @p079_l15

lemma dist_lt_iff {t : ℝ} : ‖t - c‖ₑ < (r : ℝ≥0∞) ↔ |t - c| < (r : ℝ) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.coe_nnreal_eq,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)]

theorem p079_l57 (h : radius a = (r : ℝ≥0∞)) (c : ℝ) :
    let D := ConvergenceInterval a c
    let l := c - (r : ℝ)
    let u := c + (r : ℝ)
    D = Ioo l u ∨ D = Ioc l u ∨ D = Ico l u ∨ D = Icc l u := by
  intro D l u
  have hi : Ioo l u ⊆ D := by
    intro t ht
    apply (theorem_6_2 a c).1.1
    rw [h, dist_lt_iff, abs_lt]
    unfold l u at ht
    constructor <;> linarith [ht.1, ht.2]
  have ho : D ⊆ Icc l u := by
    intro t ht
    have he := (p078_l56 (a := a) (c := c) (y := t) ht).2.2
    rw [h, Real.enorm_eq_ofReal_abs, ENNReal.coe_nnreal_eq,
      ENNReal.ofReal_le_ofReal_iff r.coe_nonneg, abs_le] at he
    unfold l u
    constructor <;> linarith [he.1, he.2]
  by_cases hl : l ∈ D <;> by_cases hu : u ∈ D
  · right; right; right
    exact Subset.antisymm ho (fun t ht => by
      rcases ht.1.eq_or_lt with e | e
      · exact e ▸ hl
      rcases ht.2.eq_or_lt with f | f
      · exact f.symm ▸ hu
      exact hi ⟨e, f⟩)
  · right; right; left
    exact Subset.antisymm (fun t ht => ⟨(ho ht).1, (ho ht).2.lt_of_ne
      (fun e => hu (e ▸ ht))⟩) (fun t ht => by
        rcases ht.1.eq_or_lt with e | e
        · exact e ▸ hl
        exact hi ⟨e, ht.2⟩)
  · right; left
    exact Subset.antisymm (fun t ht => ⟨(ho ht).1.lt_of_ne (fun e => hl (e.symm ▸ ht)),
      (ho ht).2⟩) (fun t ht => by
        rcases ht.2.eq_or_lt with e | e
        · exact e.symm ▸ hu
        exact hi ⟨ht.1, e⟩)
  · left
    exact Subset.antisymm (fun t ht => ⟨(ho ht).1.lt_of_ne (fun e => hl (e.symm ▸ ht)),
      (ho ht).2.lt_of_ne (fun e => hu (e ▸ ht))⟩) hi

abbrev FiniteIntervalAlternatives := @p079_l57

def inverseRatio (a : ℕ → ℝ) (n : ℕ) := ENNReal.ofReal |a n / a (n + 1)|

theorem theorem_6_4 (hn : ∀ᶠ n in atTop, a n ≠ 0)
    (ht : Tendsto (inverseRatio a) atTop (𝓝 R)) : radius a = R := by
  have hi : Tendsto (fun n => (inverseRatio a n)⁻¹) atTop (𝓝 R⁻¹) := tendsto_inv_iff.mpr ht
  rw [← inv_inv R]
  apply ofScalars_radius_eq_inv_of_tendsto_ENNReal
  apply hi.congr'
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hn] with n h
  have hp : 0 < |a (n + 1)| := abs_pos.mpr h
  rw [inverseRatio, abs_div, ENNReal.ofReal_div_of_pos hp, ENNReal.inv_div
    (.inl ENNReal.ofReal_ne_top) (.inl (ENNReal.ofReal_pos.mpr hp).ne')]
  simp [Real.norm_eq_abs]

abbrev CoefficientRatioRadius := @theorem_6_4

theorem p080_l03 (hn : ∀ᶠ n in atTop, a n ≠ 0)
    (ht : Tendsto (inverseRatio a) atTop (𝓝 R)) (c x : ℝ) :
    Tendsto (ratio (atPoint a c x)) atTop (𝓝 (‖x - c‖ₑ * R⁻¹)) := by
  have hi : Tendsto (fun n => (inverseRatio a n)⁻¹) atTop (𝓝 R⁻¹) :=
    tendsto_inv_iff.mpr ht
  rw [Real.enorm_eq_ofReal_abs]
  apply (ENNReal.Tendsto.const_mul hi (.inr ENNReal.ofReal_ne_top)).congr'
  filter_upwards [hn, (tendsto_add_atTop_nat 1).eventually hn] with n h h'
  by_cases hx : x = c
  · simp [hx, ratio, atPoint, Terms, definition_6_1]
  have hp := abs_pos.mpr (show a n / a (n + 1) ≠ 0 from div_ne_zero h h')
  have he : atPoint a c x (n + 1) / atPoint a c x n =
      (x - c) * (a n / a (n + 1))⁻¹ := by
    unfold atPoint Terms definition_6_1
    have := sub_ne_zero.mpr hx
    rw [pow_succ]
    field_simp
  rw [ratio, he, abs_mul, abs_inv, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_inv_of_pos hp]
  rfl

abbrev RatioAtTranslatedPoint := @p080_l03

theorem theorem_6_5 (a : ℕ → ℝ) : radius a = (rootRate a)⁻¹ := by
  have e (n : ℕ) : ‖ofScalars ℝ a n‖₊ = ‖a n‖₊ :=
    NNReal.eq (ofScalars_norm ℝ a n)
  have h := (ofScalars ℝ a).radius_inv_eq_limsup
  simp only [e] at h
  exact (inv_inv (radius a)).symm.trans (congrArg Inv.inv h)

abbrev CauchyHadamardRadius := theorem_6_5

theorem p080_l46 (a : ℕ → ℝ) (c x : ℝ) :
    rootRate (atPoint a c x) = ‖x - c‖ₑ * rootRate a := by
  unfold rootRate
  rw [← ENNReal.limsup_mul_const_of_ne_top (show ‖x - c‖ₑ ≠ ⊤ from ENNReal.coe_ne_top)]
  apply limsup_congr
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [rootSize, atPoint, Terms, definition_6_1, nnnorm_mul, nnnorm_pow,
    NNReal.mul_rpow, one_div, NNReal.pow_rpow_inv_natCast _ hn.ne', ENNReal.coe_mul]
  <;> rfl

abbrev RootRateAtTranslatedPoint := p080_l46

theorem p080_l45 (a : ℕ → ℝ) :
    (rootRate a = ⊤ → radius a = 0) ∧ (rootRate a = 0 → radius a = ⊤) := by
  rw [theorem_6_5]
  constructor <;> intro h <;> simp [h]

abbrev HadamardExtremes := p080_l45

end Hunter.AnIntroductionToRealAnalysis.Chapter06
