import Bartle.RealAnalysis.Chapter09.FunctionSeries
import Bartle.RealAnalysis.Chapter09.Growth
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Chapter08 Filter Topology FormalMultilinearSeries Set
open scoped ENNReal NNReal
variable {a b : SeqR} {x y L : ℝ}

-- 280:33-37 PowerSeriesAround
def definition_9_4_7 (a : SeqR) (c : ℝ) : Family := fun n x => a n*(x-c)^n
abbrev power (a : SeqR) : Family := fun n x => a n*x^n
abbrev valueAt (a : SeqR) (x : ℝ) := ∑' n, power a n x
abbrev converges (a : SeqR) (x : ℝ) := ∃ s, seriesLimit (fun n => power a n x) s
-- 280:39-46 TranslateToOrigin
theorem p280_l39 (a : SeqR) (c x : ℝ) :
    (fun i => definition_9_4_7 a c i x) = (fun i => power a i (x-c)) := rfl

theorem zeroTermTest {u : SeqR} (h : ∃ s, seriesLimit u s) : Lim u 0 := by
  obtain ⟨s,h⟩ := h
  have l := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa [Function.comp_def,Finset.sum_range_succ] using l
theorem atCenter (a : SeqR) : HasSum (fun n => power a n 0) (a 0) := by
  convert hasSum_single (f := fun n => power a n 0) 0 (fun i hi => by simp [power,hi]) using 1
  simp [power]

-- 281:3-5 OriginAlwaysConverges
theorem p281_l03 (a : SeqR) : converges a 0 := ⟨_,(atCenter a).tendsto_sum_nat⟩

-- 281:7-9 EventualUpperInfimum
abbrev p281_l07 (b : SeqR) := limsup b atTop
-- 281:9-11 LimitSuperiorThresholds
theorem p281_l09 (p : ∀ n ≥ 1, 0 ≤ b n) (h : definition_3_2_1 b) :
    p281_l07 b = sInf {v | ∀ᶠ n in atTop, b n ≤ v} ∧
    (∀ v > p281_l07 b, ∀ᶠ n in atTop, b n ≤ v) ∧
    ∀ w < p281_l07 b, ∃ᶠ n in atTop, w ≤ b n := by
  obtain ⟨B,_,g⟩ := h
  have u : IsBoundedUnder (· ≤ ·) atTop b :=
    ⟨B,(eventually_ge_atTop 1).mono fun n hn => (le_abs_self _).trans (g n hn)⟩
  have l : IsBoundedUnder (· ≥ ·) atTop b := ⟨0,(eventually_ge_atTop 1).mono p⟩
  exact ⟨rfl,fun _ e => (eventually_lt_of_limsup_lt e u).mono fun _ t => t.le,
    fun _ e => (frequently_lt_of_lt_limsup l.isCoboundedUnder_le e).mono fun _ t => t.le⟩

-- 281:13-15 ExtendedRootGrowth
def p281_l13 (a : SeqR) := limsup (fun n => ENNReal.ofReal (root a n)) atTop
abbrev growth := p281_l13
-- 281:13-19 ReciprocalGrowthRadius
def definition_9_4_8 (a : SeqR) : ℝ≥0∞ := (growth a)⁻¹
abbrev rad := definition_9_4_8
-- 281:21-21 OpenConvergenceInterval
def p281_l21 (a : SeqR) := {x : ℝ | ↑‖x‖₊ < rad a}
abbrev inside := p281_l21

theorem posRoot (a : SeqR) (n) : 0 ≤ root a n := Real.rpow_nonneg (abs_nonneg _) _
theorem boundedRoot : definition_3_2_1 (root a) ↔ growth a ≠ ∞ := by
  constructor
  · rintro ⟨B,_,h⟩
    exact ne_of_lt ((limsup_le_of_le (u := fun n => ENNReal.ofReal (root a n))
      (a := ENNReal.ofReal B) (h := (eventually_ge_atTop 1).mono fun i hi =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h i hi)))).trans_lt ENNReal.ofReal_lt_top)
  · intro h
    obtain ⟨r,l,u⟩ := exists_between (lt_top_iff_ne_top.mpr h)
    obtain ⟨N,w⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt l)
    obtain ⟨C,b⟩ := ((Set.finite_Iic N).image (root a)).bddAbove
    refine ⟨max C r.toReal + 1,by linarith [le_max_right C r.toReal,ENNReal.toReal_nonneg (a := r)],?_⟩
    intro i _
    rw [abs_of_nonneg (posRoot _ _)]
    rcases le_total i N with k|k
    · exact (b ⟨i,Set.mem_Iic.mpr k,rfl⟩).trans (by linarith [le_max_left C r.toReal])
    · have t := ENNReal.toReal_mono u.ne (w i k).le
      rw [ENNReal.toReal_ofReal (posRoot a i)] at t
      linarith [le_max_right C r.toReal]

-- 281:13-21 RadiusConventions
theorem p281_l15 (a : SeqR) :
    (definition_3_2_1 (root a) → growth a = ENNReal.ofReal (p281_l07 (root a))) ∧
    (¬ definition_3_2_1 (root a) → growth a = ∞ ∧ rad a = 0) ∧
    (growth a = 0 ↔ rad a = ∞) := by
  refine ⟨?_,?_,by simp [rad,definition_9_4_8]⟩
  · rintro ⟨B,p,h⟩
    exact (Monotone.map_limsup_of_continuousAt ENNReal.ofReal_mono (root a)
      ENNReal.continuous_ofReal.continuousAt
      ⟨B,(eventually_ge_atTop 1).mono fun i hi => (le_abs_self _).trans (h i hi)⟩
      ((show IsBoundedUnder (· ≥ ·) atTop (root a) from ⟨0,Filter.eventually_map.mpr (Eventually.of_forall (posRoot a))⟩).isCoboundedUnder_le)).symm
  · intro e
    have u := not_not.mp (mt boundedRoot.mpr e)
    exact ⟨u,by simp [rad,definition_9_4_8,u]⟩

-- 281:24-26 ScalarSeriesRadiusBridge
theorem p281_l24 (a : SeqR) : rad a = (ofScalars ℝ a).radius := by
  rw [rad,definition_9_4_8,inv_eq_iff_eq_inv,radius_inv_eq_limsup]
  apply limsup_congr
  filter_upwards with n
  rw [← ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_rpow,coe_nnnorm,ofScalars_norm,Real.norm_eq_abs,root]

theorem radiusBound (h : converges a x) : ↑‖x‖₊ ≤ rad a := by
  rw [p281_l24]
  apply le_radius_of_tendsto (l := 0)
  simpa only [ofScalars_norm,coe_nnnorm,Real.norm_eq_abs,power,abs_mul,abs_pow,abs_zero]
    using (zeroTermTest h).abs
theorem radSum (h : x ∈ inside a) : Summable (fun n => |a n| * |x|^n) := by
  change ↑‖x‖₊ < rad a at h
  rw [p281_l24] at h
  simpa only [ofScalars_norm,coe_nnnorm,Real.norm_eq_abs] using
    (ofScalars ℝ a).summable_norm_mul_pow h

-- 281:24-39 CauchyHadamard
theorem theorem_9_4_9 (a : SeqR) (x : ℝ) :
    (x ∈ inside a → Summable (fun n => power a n x)) ∧
    (rad a < ↑‖x‖₊ → ¬ converges a x) :=
  ⟨fun h => summable_abs_iff.mp (by simpa [power,abs_mul,abs_pow] using radSum h),
    fun l g => l.not_ge (radiusBound g)⟩

-- 281:37-39 FrequentLargePowerTerms
theorem p281_l37 (e : rad a < ↑‖x‖₊) : ∃ᶠ n in atTop, 1 < |power a n x| := by
  intro h
  apply e.not_ge
  rw [p281_l24]
  apply le_radius_of_eventually_le _ 1
  simpa only [ofScalars_norm,coe_nnnorm,Real.norm_eq_abs,power,abs_mul,abs_pow,not_lt] using h

-- 284:46-46 ExtremePowerRadii
theorem exercise_9_4_4 (a : SeqR) :
    (rad a = 0 → ∀ x, converges a x ↔ x = 0) ∧
    (rad a = ∞ → ∀ x, Summable (fun n => power a n x)) := by
  constructor
  · exact fun e x => ⟨fun h => by simpa [e] using radiusBound h,fun e => e ▸ p281_l03 a⟩
  · exact fun e x => (theorem_9_4_9 a x).1 (by change ↑‖x‖₊ < rad a; simp [e])

-- 387:21-23 UnboundedRootHint
theorem hint_9_4_4 (e : ¬ definition_3_2_1 (root a)) (p : x ≠ 0) :
    ∃ᶠ n in atTop, 1/|x| < |a n| ∧ 1 < |power a n x| := by
  let y := min |x| 1
  have h : 0 < y := lt_min (abs_pos.mpr p) one_pos
  have u : rad a < ↑‖y‖₊ := by simp [((p281_l15 a).2.1 e).2,h.ne']
  refine ((p281_l37 u).and_eventually (eventually_ge_atTop 1)).mono fun n ⟨g,l⟩ => ?_
  rw [power,abs_mul,abs_pow,abs_of_pos h] at g
  have b : y^n ≤ |x| := (pow_le_of_le_one h.le (min_le_right _ _) (by omega : n ≠ 0)).trans
    (min_le_left _ _)
  exact ⟨(div_lt_iff₀ (abs_pos.mpr p)).mpr (g.trans_le (mul_le_mul_of_nonneg_left b (abs_nonneg _))),
    by rw [power,abs_mul,abs_pow]; exact g.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h.le (min_le_left _ _) _) (abs_nonneg _))⟩

theorem ratioRadius (h : ∀ᶠ n in atTop, a n ≠ 0) {R : ℝ≥0∞}
    (l : Tendsto (fun n => ENNReal.ofReal |a n/a (n+1)|) atTop (𝓝 R)) : rad a = R := by
  rw [p281_l24,← inv_inv R]
  apply ofScalars_radius_eq_inv_of_tendsto_ENNReal
  apply (tendsto_inv_iff.2 l).congr'
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n u v
  rw [abs_div,ENNReal.ofReal_div_of_pos (abs_pos.mpr v),
    ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl (by simp [v])),Real.norm_eq_abs,Real.norm_eq_abs]

-- 282:3-16 PowerRatioFormula
theorem p282_l03 (h : ∀ᶠ n in atTop, a n ≠ 0) (t : Lim (fun n => |a n/a (n+1)|) L) :
    rad a = ENNReal.ofReal L := ratioRadius h (ENNReal.continuous_ofReal.continuousAt.tendsto.comp t)

-- 387:25-27 RatioRadiusSeparation
theorem hint_9_4_5 (h : ∀ᶠ n in atTop, a n ≠ 0) (t : Lim (fun n => |a n/a (n+1)|) L)
    (p : 0 < L) (x) : (|x| < L → converges a x) ∧ (L < |x| → ¬ converges a x) := by
  have r : (↑‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal |x| := by rw [← Real.norm_eq_abs, ofReal_norm_eq_enorm]; rfl
  exact ⟨fun u => ⟨_,((theorem_9_4_9 a x).1 (by
    change ↑‖x‖₊ < rad a; rw [r,p282_l03 h t]; exact (ENNReal.ofReal_lt_ofReal_iff p).mpr u)).hasSum.tendsto_sum_nat⟩,
    fun u => (theorem_9_4_9 a x).2 (by rw [r,p282_l03 h t]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg p.le).mpr u)⟩

abbrev PowerSeriesAround := @definition_9_4_7
abbrev TranslateToOrigin := @p280_l39
abbrev OriginAlwaysConverges := @p281_l03
abbrev EventualUpperInfimum := @p281_l07
abbrev LimitSuperiorThresholds := @p281_l09
abbrev ExtendedRootGrowth := @p281_l13
abbrev ReciprocalGrowthRadius := @definition_9_4_8
abbrev OpenConvergenceInterval := @p281_l21
abbrev RadiusConventions := @p281_l15
abbrev ScalarSeriesRadiusBridge := @p281_l24
abbrev CauchyHadamard := @theorem_9_4_9
abbrev FrequentLargePowerTerms := @p281_l37
abbrev ExtremePowerRadii := @exercise_9_4_4
abbrev UnboundedRootHint := @hint_9_4_4
abbrev PowerRatioFormula := @p282_l03
abbrev RatioRadiusSeparation := @hint_9_4_5

end
end Bartle.RealAnalysis.Chapter09
