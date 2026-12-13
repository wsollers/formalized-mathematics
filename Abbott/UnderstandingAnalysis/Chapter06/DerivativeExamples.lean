import Abbott.UnderstandingAnalysis.Chapter06.Examples
import Abbott.UnderstandingAnalysis.Chapter05.Grid
import Abbott.UnderstandingAnalysis.Chapter05.Maxima

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Real Chapter05

theorem exercise_6_3_1_a : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x^(n+1)/(n+1:ℝ)) (fun _ => 0)
    atTop (Icc 0 1) ∧ ∀ x : ℝ, HasDerivAt (fun _ => (0:ℝ)) 0 x := by
  refine ⟨byMajorant tendsto_one_div_add_atTop_nhds_zero_nat ?_,fun x => hasDerivAt_const x _⟩
  refine Eventually.of_forall fun n y hy => ?_
  rw [sub_zero,abs_div,abs_of_nonneg (pow_nonneg hy.1 _),abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hy.1 hy.2) (by positivity)
abbrev VanishingPowers := @exercise_6_3_1_a

theorem exercise_6_3_1_b : (∀ (n : ℕ) (x : ℝ), HasDerivAt (fun y => y^(n+1)/(n+1:ℝ)) (x^n) x) ∧
    Pointwise (fun n x => x^n) spike (Icc 0 1) ∧
    ¬ TendstoUniformlyOn (fun n x => x^n) spike atTop (Icc 0 1) ∧ spike 1 ≠ 0 := by
  refine ⟨fun n y => ?_,example_6_2_2_ii,exercise_6_2_14_b.2,by simp [spike]⟩
  convert! (hasDerivAt_pow (n+1) y).div_const ((n:ℝ)+1) using 1
  push_cast; field_simp
abbrev EndpointDerivative := @exercise_6_3_1_b

noncomputable def smoothAbs (n : ℕ) (x : ℝ) := √(x^2+1/n)
noncomputable def signLimit (x : ℝ) := x/|x|

theorem exercise_6_3_2_a : TendstoUniformlyOn smoothAbs abs atTop univ := by
  have t := (overNat 1).sqrt
  rw [sqrt_zero] at t
  apply byMajorant t
  refine Eventually.of_forall fun n y _ => ?_
  unfold smoothAbs
  have h : 0 ≤ (1:ℝ)/n := by positivity
  rw [abs_le]
  have l := Real.sqrt_le_sqrt (show y^2 ≤ y^2+1/n by linarith)
  rw [Real.sqrt_sq_eq_abs] at l
  constructor
  · linarith [sqrt_nonneg (1/(n:ℝ))]
  nlinarith [sq_sqrt (show 0 ≤ y^2+1/(n:ℝ) by positivity),sq_sqrt h,sq_abs y,
    mul_nonneg (abs_nonneg y) (sqrt_nonneg (1/(n:ℝ))),abs_nonneg y,sqrt_nonneg (1/(n:ℝ))]
abbrev SmoothAbsoluteLimit := @exercise_6_3_2_a

theorem smoothD (n : ℕ) (h : 0 < n) (y : ℝ) : HasDerivAt (smoothAbs n) (y/smoothAbs n y) y := by
  convert! ((hasDerivAt_pow 2 y).add_const (1/(n:ℝ))).sqrt (by positivity) using 1
  unfold smoothAbs; norm_num; ring

theorem exercise_6_3_2_b : Pointwise (fun n => deriv (smoothAbs n)) signLimit univ ∧
    ∀ A ∈ 𝓝 (0:ℝ), ¬ TendstoUniformlyOn (fun n => deriv (smoothAbs n)) signLimit atTop A := by
  constructor
  · intro y _
    have t : Tendsto (fun n => y/smoothAbs n y) atTop (𝓝 (signLimit y)) := by
      by_cases hy : y = 0
      · simp [hy,signLimit]
      exact tendsto_const_nhds.div (exercise_6_3_2_a.tendsto_at (mem_univ y)) (abs_ne_zero.mpr hy)
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using (smoothD n hn y).deriv.symm
  intro S hs h
  have t := theorem_6_2_6 h (mem_of_mem_nhds hs) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show deriv (smoothAbs n) = fun y => y/smoothAbs n y from funext (fun y => (smoothD n hn y).deriv)]
    exact (continuousAt_id.div (smoothD n hn 0).continuousAt (by unfold smoothAbs; positivity)).continuousWithinAt)
  have e : signLimit 0 = 1 := tendsto_nhds_unique
    ((t.continuousAt hs).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy => by
      simp [signLimit,abs_of_pos (show 0 < y from hy),(show 0 < y from hy).ne']))
  norm_num [signLimit] at e
abbrev SignDerivativeLimit := @exercise_6_3_2_b

theorem exercise_6_3_6_a : ∃ f : ℕ → ℝ → ℝ, (∀ n x, ¬ DifferentiableAt ℝ (f n) x) ∧
    TendstoUniformlyOn f (fun _ => 0) atTop univ := by
  refine ⟨fun n y => takagi y/(n+1:ℝ),fun n y h => exercise_5_4_7_b y ?_,?_⟩
  · have t := h.mul_const ((n:ℝ)+1)
    simpa [div_mul_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)] using t
  have t := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4/3:ℝ)
  rw [mul_zero] at t
  apply byMajorant t
  refine Eventually.of_forall fun n y _ => ?_
  have p : 0 ≤ takagi y := tsum_nonneg fun i => mul_nonneg (by positivity) (tentBounds _).1
  rw [sub_zero,abs_of_nonneg (by positivity),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (peakBound y) (by positivity)
abbrev RoughApproximants := @exercise_6_3_6_a

theorem exercise_6_3_6_b : (∀ (n : ℕ) (x : ℝ), HasDerivAt (fun _ => (n:ℝ)) 0 x) ∧
    TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ) => (0:ℝ)) (fun _ => 0) atTop univ ∧
    ∀ l : ℝ, ¬ Tendsto (fun n : ℕ => (n:ℝ)) atTop (𝓝 l) :=
  ⟨fun _ _ => hasDerivAt_const _ _,fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu,
    not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop⟩
abbrev DriftingConstants := @exercise_6_3_6_b

end Abbott.UnderstandingAnalysis.Chapter06
