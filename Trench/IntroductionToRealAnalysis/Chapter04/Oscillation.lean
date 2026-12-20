import Trench.IntroductionToRealAnalysis.Chapter04.Separation
import Trench.IntroductionToRealAnalysis.Chapter04.Integrals

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real MeasureTheory Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology Interval ENNReal

def chirp (n : ℕ) (x : ℝ) := x^(n+1)*sin ((x^n)⁻¹)
def chirpSlope (n : ℕ) (x : ℝ) :=
  idx n*x^n*sin ((x^n)⁻¹) - n*cos ((x^n)⁻¹)

-- @253:33-38 DecayOnInteriorCompactSets
theorem example_4_4_9 {S : Set ℝ} (h : IsCompact S) (s : S ⊆ Ioo 0 1) :
    UC chirp (fun _ => 0) S := by
  rcases S.eq_empty_or_nonempty with e|e
  · subst S; exact p229_l35.mpr fun _ _ => ⟨0,by simp⟩
  obtain ⟨r,p,k⟩ := h.exists_isMaxOn e continuousOn_id
  apply smallOn ((tendsto_pow_atTop_nhds_zero_of_lt_one (s p).1.le (s p).2).comp
    (tendsto_add_atTop_nat 1))
  filter_upwards with n x hx
  rw [chirp,sub_zero,abs_mul,abs_pow,abs_of_pos (s hx).1]
  exact (mul_le_of_le_one_right (by have := (s hx).1; positivity) (abs_sin_le_one _)).trans
    (pow_le_pow_left₀ (s hx).1.le (show x ≤ r from k hx) _)

-- @253:39-44 RapidPhaseDerivative
theorem p253_l39 (n : ℕ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (chirp n) (chirpSlope n x) x := by
  apply (((hasDerivAt_id' x).pow (n+1)).mul
    ((((hasDerivAt_id' x).pow n).inv (pow_ne_zero _ h.ne')).sin)).congr_deriv
  cases n with
  | zero => simp [chirpSlope,idx]
  | succ n =>
    simp only [Pi.inv_apply,Pi.pow_apply,Pi.mul_apply,chirpSlope,idx,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,pow_succ]
    field_simp; ring

-- @253:45-46 DoublingPhaseForbidsDerivativeConvergenceAtHalf
theorem p253_l45_half : ¬conv (fun n => chirpSlope n (1/2)) := by
  rintro ⟨L,t⟩
  let c := fun n : ℕ => cos ((2:ℝ)^n)
  have p := (example_4_1_8 (1/2)).1 (by norm_num)
  have q := scaledPower (x := 1/2) (by norm_num)
  have k : Lim (fun n => idx n*(1/2:ℝ)^n*sin (((1/2:ℝ)^n)⁻¹)) 0 := by
    have b : Lim (fun n => idx n*(1/2:ℝ)^n) 0 := by
      simpa [idx,add_mul] using q.add p
    apply (exercise_2_1_7_a).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      (fun _ => abs_nonneg _) (fun n => ?_)
    rw [abs_mul,abs_of_nonneg (by unfold idx; positivity : 0 ≤ idx n*(1/2:ℝ)^n)]
    exact mul_le_of_le_one_right (by unfold idx; positivity) (abs_sin_le_one _)
  have z : Lim c 0 := by
    have b := (k.sub t).mul invN
    rw [mul_zero] at b
    refine b.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [chirpSlope,sub_sub_cancel,← inv_pow,inv_div,div_one,c]; field_simp
  have e : Lim (fun n => c (n+1)) (-1) := by
    have l := ((z.pow 2).const_mul 2).sub_const 1
    norm_num at l
    exact l.congr' (Eventually.of_forall fun n => by simp only [c,pow_succ',cos_two_mul])
  exact (by norm_num : (0:ℝ) ≠ -1)
    (tendsto_nhds_unique (z.comp (tendsto_add_atTop_nat 1)) e)

lemma peakFirst {n : ℕ} (p : 0 < (n:ℝ)) {x : ℝ} (h : x ∈ Icc 0 (1/(n:ℝ))) :
    peak n x = (n:ℝ)^2*x := by
  have a := mul_nonneg p.le h.1
  have b := (le_div_iff₀ p).mp h.2
  simp only [peak,if_pos (show |(n:ℝ)*x| ≤ 2 by rw [abs_of_nonneg a]; nlinarith)]
  rw [min_eq_left (show (n:ℝ)*x ≤ 2-n*x by nlinarith),max_eq_right (show -2-n*x ≤ n*x by nlinarith),
    min_eq_right (by nlinarith),max_eq_right (by linarith)]
  ring

-- @253:18-26 FirstSpikeClippedAtRightEndpoint
theorem p253_l18_counterexample : (∫ x in (0:ℝ)..1, peak 1 x) = 1/2 := by
  rw [intervalIntegral.integral_congr (g := fun x => x) (by
    rw [uIcc_of_le zero_le_one]
    intro x hx; simpa using peakFirst (n := 1) (by norm_num) (x := x) (by simpa using hx))]
  norm_num [integral_id]

-- @253:18-26 UnitSpikeAreaFromSecondIndex
theorem p253_l18_corrected (n : ℕ) (h : 2 ≤ n) :
    (∫ x in (0:ℝ)..1, peak n x) = 1 ∧ peak n (1/n) = n := by
  have j : 2 ≤ (n:ℝ) := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  have a : 0 ≤ 1/(n:ℝ) := by positivity
  have b : 1/(n:ℝ) ≤ 2/n := by gcongr; norm_num
  have d : 2/(n:ℝ) ≤ 1 := (div_le_one p).mpr j
  have i : EqOn (peak n) (fun x => (n:ℝ)^2*x) (uIcc 0 (1/n)) := by
    rw [uIcc_of_le a]; exact fun _ hx => peakFirst p hx
  have k : EqOn (peak n) (fun x => n*(2-n*x)) (uIcc (1/n) (2/n)) := by
    rw [uIcc_of_le b]
    intro x hx
    have v := (div_le_iff₀ p).mp hx.1
    have w := (le_div_iff₀ p).mp hx.2
    simp only [peak,if_pos (show |(n:ℝ)*x| ≤ 2 by rw [abs_le]; constructor <;> nlinarith),
      mul_one]
    rw [min_eq_right (show 2-n*x ≤ (n:ℝ)*x by nlinarith),max_eq_right (show -2-n*x ≤ 2-n*x by linarith),
      min_eq_right (by nlinarith),max_eq_right (by nlinarith)]
  have l : EqOn (peak n) (fun _ => 0) (uIcc (2/n) 1) := by
    rw [uIcc_of_le d]
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x
      rw [k (by rw [uIcc_of_le b]; exact ⟨b,le_rfl⟩)]
      field_simp; ring
    exact peakAway _ _ ((show 2 < (n:ℝ)*x by nlinarith [(div_lt_iff₀ p).mp e]).trans_le
      (mul_le_mul_of_nonneg_left (le_abs_self _) p.le))
  have f : IntervalIntegrable (peak n) volume 0 (1/n) :=
    ((show Continuous (fun x : ℝ => (n:ℝ)^2*x) by fun_prop).continuousOn.congr i).intervalIntegrable
  have g : IntervalIntegrable (peak n) volume (1/n) (2/n) :=
    ((show Continuous (fun x : ℝ => n*(2-n*x)) by fun_prop).continuousOn.congr k).intervalIntegrable
  have z : IntervalIntegrable (peak n) volume (2/n) 1 :=
    (continuousOn_const.congr l).intervalIntegrable
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (f.trans g) z,
      ← intervalIntegral.integral_add_adjacent_intervals f g,intervalIntegral.integral_congr i,
      intervalIntegral.integral_congr k,intervalIntegral.integral_congr l,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun x : ℝ => n*x) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,integral_id,integral_id]
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_zero]
    field_simp; ring
  rw [peakFirst p ⟨a,le_rfl⟩]; field_simp

-- @253:27-28 DenominatorOneMissesAnInterval
theorem p253_l27_counterexample :
    p246_l35 (Icc (1/3) (2/3)) (denominatorFlag 1) = 0 := by
  apply le_antisymm _ bot_le
  apply mag_le
  intro x hx
  have e : ¬∃ q : ℚ, (q:ℝ) = x ∧ q.den ≤ 1 := by
    rintro ⟨q,rfl,h⟩
    have d : q.den = 1 := by have := q.den_pos; omega
    simp only [mem_Icc,Rat.cast_def,d,Nat.cast_one,div_one] at hx
    have a : 0 < q.num := by exact_mod_cast (show 0 < (q.num:ℝ) by linarith [hx.1])
    have b : q.num < 1 := by exact_mod_cast (show (q.num:ℝ) < 1 by linarith [hx.2])
    omega
  simp [denominatorFlag,p245_l47,e]

-- @253:27-28 AllCutoffsHaveUniformUnitBound
theorem p253_l27_corrected (S : Set ℝ) (n : ℕ) : p246_l35 S (denominatorFlag n) ≤ 1 := by
  apply mag_le
  intro x _
  unfold denominatorFlag p245_l47; split <;> simp

-- @264:56-59 EndpointFactorOnExactlyTheUnitSubsets
theorem p264_l56 :
    ∀ S : Set ℝ, UC (fun n x => x^n*(1-x^2)) (fun _ => 0) S ↔ S ⊆ Icc (-1) 1 := by
  intro S
  exact ⟨fun h x hx => abs_le.mp ((exercise_4_4_1_a x).1.mp ⟨_,h.tendsto_at hx⟩),
    fun h => exercise_4_4_7_a.mono h⟩

abbrev DecayOnInteriorCompactSets := @example_4_4_9 -- 253:33-38
abbrev RapidPhaseDerivative := @p253_l39 -- 253:39-44
abbrev DoublingPhaseForbidsDerivativeConvergenceAtHalf := @p253_l45_half -- 253:45-46
abbrev FirstSpikeClippedAtRightEndpoint := @p253_l18_counterexample -- 253:18-26
abbrev UnitSpikeAreaFromSecondIndex := @p253_l18_corrected -- 253:18-26
abbrev DenominatorOneMissesAnInterval := @p253_l27_counterexample -- 253:27-28
abbrev AllCutoffsHaveUniformUnitBound := @p253_l27_corrected -- 253:27-28
abbrev EndpointFactorOnExactlyTheUnitSubsets := @p264_l56 -- 264:56-59

end Trench.IntroductionToRealAnalysis.Chapter04
