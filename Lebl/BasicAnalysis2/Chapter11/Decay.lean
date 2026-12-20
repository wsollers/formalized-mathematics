import Lebl.BasicAnalysis2.Chapter11.Fourier
import Lebl.BasicAnalysis2.Chapter11.UniformExercises

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set Metric
open scoped Real Topology ContDiff

def Decays (c : ℤ → ℂ) (α : ℝ) := ∃ M : ℝ, 0 < M ∧ ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ M/|(n:ℝ)|^α
def synth (c : ℤ → ℂ) (x : ℝ) := ∑' n, FormalFourierTerm c n x
def velocity (c : ℤ → ℂ) (n : ℤ) := Complex.I*n*c n
variable {c : ℤ → ℂ} {α : ℝ}

theorem decaySum (a : 1 < α) (h : Decays c α) : Summable (fun n => ‖c n‖) := by
  obtain ⟨M,_,b⟩ := h
  have t := (Real.summable_abs_int_rpow a).mul_left M
  have k := t.add (hasSum_ite_eq (0:ℤ) ‖c 0‖).summable
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ k
  intro n
  by_cases e : n = 0
  · subst n; simp [Real.zero_rpow (by linarith : -α ≠ 0)]
  simpa [e,Real.rpow_neg (abs_nonneg _),div_eq_mul_inv] using b n e

theorem modeSize (c : ℤ → ℂ) (n : ℤ) (x : ℝ) : ‖FormalFourierTerm c n x‖ = ‖c n‖ := by
  rw [FormalFourierTerm,p193_l77,norm_mul,modeNorm,mul_one]
theorem proposition_11_8_4 (a : 1 < α) (h : Decays c α) :
    TendstoUniformly (SymmetricSum c) (synth c) atTop ∧
    (∀ x, Summable fun n => ‖FormalFourierTerm c n x‖) ∧ Continuous (synth c) := by
  have u := tendstoUniformly_tsum (decaySum a h) (fun n x => (modeSize c n x).le)
  have b : Tendsto frequencies atTop atTop :=
    Finset.tendsto_Icc_neg_atTop_atTop.comp tendsto_natCast_atTop_atTop
  exact ⟨Metric.tendstoUniformly_iff.mpr fun ε e =>
      b.eventually (Metric.tendstoUniformly_iff.mp u ε e),
    fun x => by simpa only [modeSize] using decaySum a h,
    u.continuous (Eventually.of_forall fun S => by
      unfold FormalFourierTerm p193_l77 Mode p192_l17 phase; fun_prop).frequently⟩
abbrev SummableSpectrum := @proposition_11_8_4 -- 196:15-23 Decay faster than reciprocal frequency yields uniform absolute convergence and continuity.

theorem p196_l37 (h : Decays c α) : Decays (velocity c) (α-1) := by
  obtain ⟨M,p,b⟩ := h
  refine ⟨M,p,fun n hn => ?_⟩
  have a : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  rw [velocity,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,
    Real.rpow_sub a,Real.rpow_one,div_div_eq_mul_div]
  convert! mul_le_mul_of_nonneg_left (b n hn) a.le using 1; ring
abbrev DifferentiatedDecay := @p196_l37 -- 196:32-41 One derivative costs one power of frequency.
theorem derivativeSynth (a : 2 < α) (h : Decays c α) (x : ℝ) :
    HasDerivAt (synth c) (synth (velocity c) x) x := by
  refine hasDerivAt_tsum (g := FormalFourierTerm c) (g' := FormalFourierTerm (velocity c))
    (decaySum (by linarith : 1 < α-1) (p196_l37 h)) (fun n y => ?_)
    (fun n y => (modeSize _ _ _).le)
    (Summable.of_norm_bounded (decaySum (by linarith : 1 < α) h)
      fun n => (modeSize c n 0).le) x
  convert! (p192_l36 n y).1.const_mul (c n) using 1
  unfold FormalFourierTerm p193_l77 velocity; ring
theorem proposition_11_8_5 (a : 2 < α) (h : Decays c α) :
    ContDiff ℝ 1 (synth c) ∧ deriv (synth c) = synth (velocity c) := by
  have d := funext fun x => (derivativeSynth a h x).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (derivativeSynth a h x).differentiableAt,?_⟩,d⟩
  rw [d]; exact (proposition_11_8_4 (by linarith : 1 < α-1) (p196_l37 h)).2.2
abbrev ContinuousFourierDerivative := @proposition_11_8_5 -- 196:25-46 The series differentiates to the uniformly convergent velocity series.
theorem p196_l47 (k : ℕ) (a : (k:ℝ)+1 < α) (h : Decays c α) : ContDiff ℝ k (synth c) := by
  induction k generalizing c α with
  | zero => simpa using (proposition_11_8_4 (by simpa using a) h).2.2
  | succ k ih =>
    push_cast at a ⊢
    have d := proposition_11_8_5 (by linarith [Nat.cast_nonneg (α := ℝ) k] : 2 < α) h
    refine contDiff_succ_iff_deriv.mpr ⟨d.1.differentiable one_ne_zero,by simp,?_⟩
    rw [d.2]; exact ih (by linarith : (k:ℝ)+1 < α-1) (p196_l37 h)
abbrev IteratedFourierRegularity := @p196_l47 -- 196:47-53 Decay exponent above k plus one guarantees k continuous derivatives.

theorem exercise_11_8_1 :
    TendstoUniformly (fun N x => ∑ i ∈ Finset.range N, ripple (i+1) x)
      (fun x => ∑' i, ripple (i+1) x) atTop ∧
    (∀ x, Summable fun i => |ripple (i+1) x|) ∧ Continuous (fun x => ∑' i, ripple (i+1) x) := by
  have b (i : ℕ) (x : ℝ) : ‖ripple (i+1) x‖ ≤ (1/2:ℝ)^(i+1) := by
    simp only [ripple,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < (2:ℝ)^(i+1) by positivity),
      div_pow,one_pow]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have s := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have u := tendstoUniformly_tsum_nat s b
  exact ⟨u,fun x => (Summable.of_norm_bounded s (fun i => b i x)).abs,
    u.continuous (Eventually.of_forall fun _ => by unfold ripple; fun_prop).frequently⟩
abbrev LacunarySine := exercise_11_8_1 -- 205:90-112 The dyadic-frequency sine sum starts at k=1 and has a geometric majorant.

def forcing (a : ℕ → ℝ) (x : ℝ) := ∑' n, a n*Real.sin ((n+1:ℝ)*x)
def response (a : ℕ → ℝ) (n : ℕ) := a n/(2-(n+1:ℝ)^2)
variable {a : ℕ → ℝ} {M : ℝ}
private theorem forcingSum (p : 1 < α) (h : ∀ n, |a n| ≤ M/(n+1:ℝ)^α) : Summable a := by
  have s := ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr p)).mul_left M
  exact Summable.of_norm_bounded s fun n => by simpa [div_eq_mul_inv] using h n
private theorem waveBound (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ‖a n*Real.sin ((n+1:ℝ)*x)‖ ≤ ‖a n‖ := by
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
theorem exercise_11_8_7_a (p : 1 < α) (h : ∀ n, |a n| ≤ M/(n+1:ℝ)^α) :
    Continuous (forcing a) :=
  (tendstoUniformly_tsum_nat (forcingSum p h).norm (waveBound a)).continuous
    (Eventually.of_forall fun _ => by fun_prop).frequently
abbrev ContinuousForcing := @exercise_11_8_7_a -- 206:44-53 The forcing series has a summable power majorant.
theorem exercise_11_8_7_b (a : ℕ → ℝ) (n : ℕ) : (2-(n+1:ℝ)^2)*response a n = a n := by
  have k : 2-(n+1:ℝ)^2 ≠ 0 := by
    rcases n with _|n
    · norm_num
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_div_cancel₀ _ k
abbrev NonresonantResponse := exercise_11_8_7_b -- 206:54-62 Inverting the multiplier of the second derivative plus twice the identity gives the formal solution.
theorem exercise_11_8_7_c (p : 1 < α) (h : ∀ n, |a n| ≤ M/(n+1:ℝ)^α) :
    ContDiff ℝ 2 (forcing (response a)) ∧
    ∀ x, deriv (deriv (forcing (response a))) x + 2*forcing (response a) x = forcing a x := by
  let b := response a
  let w (n : ℕ) := (n+1:ℝ)
  let u (n : ℕ) (x : ℝ) := b n*Real.sin (w n*x)
  let v (n : ℕ) (x : ℝ) := b n*w n*Real.cos (w n*x)
  let r (n : ℕ) (x : ℝ) := -(b n*w n^2)*Real.sin (w n*x)
  have t := forcingSum p h
  have k (n) : |b n| * w n^2 ≤ 2*|a n| := by
    rw [← exercise_11_8_7_b a n,abs_mul]
    change |b n| * w n^2 ≤ 2*(|2-w n^2| * |b n|)
    have e : w n^2 ≤ 2*|2-w n^2| := by
      rcases n with _|n
      · norm_num [w]
      have q : 2 ≤ w (n+1) := by unfold w; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [neg_le_abs (2-w (n+1)^2)]
    nlinarith [mul_le_mul_of_nonneg_left e (abs_nonneg (b n))]
  have sm := t.abs.mul_left 2
  have wp (n) : 1 ≤ w n := by simp [w]
  have bm (n) : |b n| ≤ 2*|a n| :=
    (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [wp n] : 1 ≤ w n^2)).trans (k n)
  have vm (n x) : ‖v n x‖ ≤ 2*|a n| := by
    simp only [v,Real.norm_eq_abs,abs_mul,abs_of_nonneg (zero_le_one.trans (wp n))]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      ((mul_le_mul_of_nonneg_left (by nlinarith [wp n] : w n ≤ w n^2) (abs_nonneg _)).trans (k n))
  have rm (n x) : ‖r n x‖ ≤ 2*|a n| := by
    simp only [r,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (w n))]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (k n)
  have us (x) : Summable (fun n => u n x) :=
    Summable.of_norm_bounded sm fun n => (waveBound b n x).trans (bm n)
  have d (x) : HasDerivAt (forcing b) (∑' n, v n x) x := by
    refine hasDerivAt_tsum (g := u) sm (fun n y => ?_) vm (us 0) x
    convert! (((hasDerivAt_id' y).const_mul (w n)).sin.const_mul (b n)) using 1
    unfold v; ring
  have j (x) : HasDerivAt (fun y => ∑' n, v n y) (∑' n, r n x) x := by
    refine hasDerivAt_tsum (g := v) sm (fun n y => ?_) rm
      (Summable.of_norm_bounded sm (fun n => vm n 0)) x
    convert! (((hasDerivAt_id' y).const_mul (w n)).cos.const_mul (b n*w n)) using 1
    unfold r; ring
  have e := funext fun x => (d x).deriv
  constructor
  · refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun x => (d x).differentiableAt,by simp,?_⟩
    rw [e,contDiff_one_iff_deriv]
    refine ⟨fun x => (j x).differentiableAt,?_⟩
    rw [funext fun x => (j x).deriv]
    exact (tendstoUniformly_tsum_nat sm rm).continuous (Eventually.of_forall fun _ => by unfold r; fun_prop).frequently
  intro x
  rw [e,(j x).deriv]
  change _ + 2*(∑' n, u n x) = _
  rw [← tsum_mul_left,← (Summable.of_norm_bounded sm (fun n => rm n x)).tsum_add ((us x).mul_left 2)]
  apply tsum_congr
  intro n
  unfold u r b w
  linear_combination Real.sin ((n+1:ℝ)*x)*exercise_11_8_7_b a n
abbrev ClassicalSineResponse := @exercise_11_8_7_c -- 206:63-63 Both differentiated series have the same summable bound, justifying the equation.

theorem exercise_11_8_9 (b : ℕ → ℂ) (h : Summable (fun n => ‖b n‖)) :
    ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ AnalyticOnNhd ℂ f (ball 0 1) ∧
      ∀ x, HasSum (fun n : ℕ => b n * phase (n*x)) (f (phase x)) := by
  let F (n : ℕ) (z : ℂ) := b n*z^n
  have k (n z) (hz : z ∈ closedBall (0:ℂ) 1) : ‖F n z‖ ≤ ‖b n‖ := by
    unfold F
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (by simpa [mem_closedBall] using hz))
  have s (z) (hz : z ∈ closedBall (0:ℂ) 1) := (Summable.of_norm_bounded h (fun n => k n z hz)).hasSum
  refine ⟨fun z => ∑' n, F n z,(tendstoUniformlyOn_tsum_nat h k).continuousOn
    (Eventually.of_forall fun _ => by unfold F; fun_prop).frequently,?_,fun x => ?_⟩
  · exact (proposition_11_3_4 (c := b) zero_lt_one (fun z hz => by
      simpa [F,OrderedSum,p141_l47] using! (s z (ball_subset_closedBall hz)).tendsto_sum_nat)).1
  convert! s (phase x) (by simp [mem_closedBall,phaseNorm]) using 1
  funext n; simp [F,phase,← Complex.exp_nat_mul,mul_assoc]
abbrev NonnegativeSpectrumDisk := exercise_11_8_9 -- 206:72-77 A summable one-sided spectrum extends continuously over the closed disk and analytically inside.
abbrev p206_l77 := p167_l50
abbrev RadialPowerHint := p206_l77 -- 206:77-77 Raising a polar input to the nth power scales its angle by n and its radius by the corresponding power.

end Lebl.BasicAnalysis2.Chapter11
