import Lebl.BasicAnalysis2.Chapter11.Decay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set AddCircle MeasureTheory
open scoped Topology Real
local instance : Fact (0 < Turn) := ⟨by unfold Turn; positivity⟩

def dyadicWave (x : ℝ) := ∑' k, ripple (k+1) x

private theorem waveSum (x : ℝ) : HasSum (fun k => ripple (k+1) x) (dyadicWave x) :=
  (exercise_11_8_1.2.1 x).of_abs.hasSum

/- A centered second difference at the half-period kills every higher frequency.
   Iteration reduces the lower frequencies to a geometric error. -/
private def probe : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, t => f t
  | n+1, f, t => (2*probe n f t-probe n f (t+π)-probe n f (t-π))/4

private def zoom (n : ℕ) (x t : ℝ) :=
  2^(n+1)*(dyadicWave (x+t/2^(n+1))-dyadicWave x)

private theorem probeLimit {x : ℝ} (h : DifferentiableAt ℝ dyadicWave x) (j : ℕ) (t : ℝ) :
    Tendsto (fun n => probe (j+1) (zoom n x) t) atTop (𝓝 0) := by
  have s (y : ℝ) : Tendsto (fun n => zoom n x y) atTop (𝓝 (y*deriv dyadicWave x)) := by
    by_cases e : y = 0
    · simp [e,zoom]
    have k : Tendsto (fun n : ℕ => y/2^(n+1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
          (tendsto_add_atTop_nat 1)),Eventually.of_forall fun _ => div_ne_zero e (by positivity)⟩
    refine ((h.hasDerivAt.tendsto_slope_zero.comp k).const_mul y).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,smul_eq_mul,zoom]; field_simp
  induction j generalizing t with
  | zero =>
    simpa only [probe,show (2*(t*deriv dyadicWave x)-(t+π)*deriv dyadicWave x-
      (t-π)*deriv dyadicWave x)/4 = 0 by ring] using
      ((((s t).const_mul 2).sub (s (t+π))).sub (s (t-π))).div_const 4
  | succ j ih =>
    rw [show (fun n => probe (j+1+1) (zoom n x) t) =
      (fun n => (2*probe (j+1) (zoom n x) t-probe (j+1) (zoom n x) (t+π)-
        probe (j+1) (zoom n x) (t-π))/4) by rfl]
    simpa using ((((ih t).const_mul 2).sub (ih (t+π))).sub (ih (t-π))).div_const 4

private def scale (i : ℕ) : ℝ := 2^(i+1)
private def attenuation (n i : ℕ) := (1-Real.cos (scale i/scale n*π))/2
private def probeResponse (n j i : ℕ) (x t : ℝ) :=
  attenuation n i ^ j * (scale n/scale i) * Real.sin (scale i*x+scale i/scale n*t)

private theorem probeSeries (n j : ℕ) (x t : ℝ) :
    HasSum (fun i => probeResponse n (j+1) i x t) (probe (j+1) (zoom n x) t) := by
  have step (b w t : ℝ) :
      (2*Real.sin (b+w*t)-Real.sin (b+w*(t+π))-Real.sin (b+w*(t-π)))/4 =
      (1-Real.cos (w*π))/2*Real.sin (b+w*t) := by
    rw [mul_add w t,mul_sub w t,← add_assoc,← add_sub_assoc,Real.sin_add (b+w*t),
      Real.sin_sub (b+w*t)]; ring
  induction j generalizing t with
  | zero =>
    have q (y : ℝ) : HasSum (fun i => scale n/scale i *
        (Real.sin (scale i*x+scale i/scale n*y)-Real.sin (scale i*x))) (zoom n x y) := by
      refine (((waveSum (x+y/scale n)).sub (waveSum x)).mul_left (scale n)).congr_fun ?_
      intro i
      simp only [ripple,scale,mul_add,div_mul_eq_mul_div,← mul_div_assoc]
      ring
    refine (((((q t).mul_left 2).sub (q (t+π))).sub (q (t-π))).div_const 4).congr_fun ?_
    intro i
    unfold probeResponse attenuation
    linear_combination -(scale n/scale i) * step (scale i*x) (scale i/scale n) t
  | succ j ih =>
    refine (((((ih t).mul_left 2).sub (ih (t+π))).sub (ih (t-π))).div_const 4).congr_fun ?_
    intro i
    unfold probeResponse
    rw [pow_succ (attenuation n i) (j+1)]
    unfold attenuation
    linear_combination -(((1-Real.cos (scale i/scale n*π))/2)^(j+1)) *
      (scale n/scale i) * step (scale i*x) (scale i/scale n) t

private theorem lowBand {n i : ℕ} (h : i < n) (x t : ℝ) :
    |probeResponse n 4 i x t| ≤ (1/8:ℝ)^(n-i) := by
  let r := (2:ℝ)^(n-i)
  have e : scale n = scale i*r := by
    unfold scale r; rw [← pow_add,show i+1+(n-i) = n+1 by omega]
  have p : 0 < scale i := by unfold scale; positivity
  have q : 2 ≤ r := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n-i by omega))
  have w : 0 < r := by linarith
  have b : 0 ≤ attenuation n i := by unfold attenuation; linarith [Real.cos_le_one (scale i/scale n*π)]
  have a : attenuation n i ≤ 1/r := by
    rw [attenuation,e,show scale i/(scale i*r)*π = π/r by field_simp]
    have z := Real.one_sub_mul_le_cos (x := π/r) (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) q)
    rw [show 2/π*(π/r) = 2/r by field_simp [Real.pi_ne_zero]] at z
    linarith [show 2/r = 2*(1/r) by ring]
  rw [probeResponse,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg b _),e,
    show scale i*r/scale i = r by field_simp,abs_of_pos w]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b a 4) w.le).trans ?_)
  rw [show (1/8:ℝ)^(n-i) = 1/r^3 by
    unfold r; rw [div_pow,one_pow,← pow_mul,mul_comm, pow_mul]; norm_num]
  exact le_of_eq (by field_simp)

private theorem isolate (n : ℕ) (x t : ℝ) :
    |probe 4 (zoom n x) t-Real.sin (scale n*x+t)| ≤ 1/7 := by
  have a : 0 < scale n := by unfold scale; positivity
  have z (i : ℕ) (h : i ∉ Finset.range (n+1)) : probeResponse n 4 i x t = 0 := by
    rw [Finset.mem_range,not_lt] at h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : scale (n+1+k)/scale n*π = ((2^k:ℕ):ℝ)*(2*π) := by
      unfold scale; push_cast; rw [pow_succ _ (n+1+k),pow_add]; field_simp
    unfold probeResponse attenuation
    rw [e,Real.cos_nat_mul_two_pi]; norm_num
  have b : ∑ i ∈ Finset.range n, (1/8:ℝ)^(n-i) ≤ 1/7 := by
    clear z a
    induction n with
    | zero => norm_num
    | succ n ih =>
      have e : ∑ i ∈ Finset.range n, (1/8:ℝ)^(n+1-i) =
          ∑ i ∈ Finset.range n, (1/8:ℝ)^(n-i)*(1/8) :=
        Finset.sum_congr rfl (fun i hi => by
          rw [Finset.mem_range] at hi; rw [show n+1-i = n-i+1 by omega,pow_succ])
      rw [Finset.sum_range_succ,e,← Finset.sum_mul,show n+1-n = 1 by omega,pow_one]
      linarith
  have e : probe 4 (zoom n x) t = ∑ i ∈ Finset.range (n+1), probeResponse n 4 i x t :=
    (probeSeries n 3 x t).unique (hasSum_sum_of_ne_finset_zero z)
  rw [e,Finset.sum_range_succ,show probeResponse n 4 n x t = Real.sin (scale n*x+t) by
    norm_num [probeResponse,attenuation,div_self a.ne',Real.cos_pi],add_sub_cancel_right]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun i hi => lowBand (Finset.mem_range.mp hi) x t).trans b)

theorem p205_l97 (x : ℝ) : ¬ DifferentiableAt ℝ dyadicWave x := by
  intro h
  have small (t : ℝ) : ∀ᶠ n in atTop, |Real.sin (scale n*x+t)| < 1/2 := by
    filter_upwards [(probeLimit h 3 t).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4))]
      with n hn
    have e := abs_sub_le 0 (probe 4 (zoom n x) t) (Real.sin (scale n*x+t))
    simp only [zero_sub,abs_neg] at e
    linarith [isolate n x t]
  obtain ⟨n,u,v⟩ := ((small 0).and (small (π/2))).exists
  rw [add_zero,abs_lt] at u
  rw [Real.sin_add_pi_div_two,abs_lt] at v
  nlinarith [Real.sin_sq_add_cos_sq (scale n*x)]
abbrev LacunaryNowhereDifferentiable := p205_l97 -- 205:96-115 Two translated fourth probes would force both the sine and cosine of one phase below one half.

private def tone (k : ℕ) : ℤ := 2^(k+1)
private def weight (k : ℕ) : ℂ := (2*Complex.I*(2:ℂ)^(k+1))⁻¹
private def side (s : ℤ → ℤ) (k : ℕ) : C(Torus,ℂ) := weight k • fourier (s (tone k))

private theorem sideSum (s : ℤ → ℤ) : Summable (side s) := by
  apply Summable.of_norm
  have a := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  simpa [side,weight,norm_smul,fourier_norm,norm_mul,norm_pow,div_pow,
    mul_inv_rev,mul_comm,one_div] using a.mul_left (1/2:ℝ)

private theorem project (s : ℤ → ℤ) (m : ℤ) :
    fourierCoeff (⇑(∑' k, side s k)) m =
      ∑' k, if m = s (tone k) then weight k else 0 := by
  let L := ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle Turn _) ℂ
  let P := (innerSL ℂ (fourierLp (T := Turn) 2 m)).comp L
  have a (g : C(Torus,ℂ)) : P g = fourierCoeff g m := by
    rw [← fourierCoeff_toLp,← fourierBasis_repr,fourierBasis.repr_apply_apply,coe_fourierBasis]
    rfl
  rw [← a,← (P.hasSum (sideSum s).hasSum).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [a]
  change fourierCoeff (weight k • (⇑(fourier (s (tone k)) : C(Torus,ℂ)))) _ = _
  rw [fourierCoeff.const_smul,fourierCoeff_fourier]
  by_cases e : m = s (tone k) <;> simp [Pi.single_apply,e]

theorem p205_l117_corrected (m : ℤ) :
    Spectrum (fun x => (dyadicWave x : ℂ)) m =
      (∑' k, if m = (2:ℤ)^(k+1) then (2*Complex.I*(2:ℂ)^(k+1))⁻¹ else 0) -
      (∑' k, if m = -(2:ℤ)^(k+1) then (2*Complex.I*(2:ℂ)^(k+1))⁻¹ else 0) := by
  let F := ∑' k, side id k
  let G := ∑' k, side Neg.neg k
  have eq (x : ℝ) : (dyadicWave x : ℂ) = F (x : Torus) - G (x : Torus) := by
    have a := (ContinuousMap.evalCLM ℂ (x : Torus)).hasSum
      ((sideSum id).hasSum.sub (sideSum Neg.neg).hasSum)
    refine (Complex.ofRealCLM.hasSum (waveSum x)).unique (a.congr_fun ?_)
    intro i
    change (ripple (i+1) x : ℂ) =
      weight i*fourier (tone i) (x : Torus)-weight i*fourier (-tone i) (x : Torus)
    rw [(p192_l23 _ _).2,(p192_l23 _ _).2]
    simp only [ripple,weight,Mode,p192_l17,phase,tone,Complex.ofReal_div,Complex.ofReal_sin]
    push_cast
    rw [(p164_l28 _).2]
    simp only [neg_mul,mul_comm Complex.I]
    field_simp [Complex.I_ne_zero]
  have e (U : C(Torus,ℂ)) : Integrable U haarAddCircle :=
    U.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a : Spectrum (fun x => (dyadicWave x : ℂ)) m = fourierCoeff (⇑F + (-1:ℂ) • ⇑G) m := by
    rw [p194_l25,p200_l05]
    simp only [eq,Pi.add_apply,Pi.smul_apply,neg_one_smul,Pi.neg_apply,sub_eq_add_neg]
  rw [a,fourierCoeff.add (e F) ((e G).smul (-1:ℂ)),Pi.add_apply,fourierCoeff.const_smul,
    neg_one_smul,← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (project id m) (project Neg.neg m)
abbrev TwoSidedDyadicCoefficients := p205_l117_corrected -- 205:117-118 Sine amplitudes split into opposite imaginary coefficients supported at the signed powers of two starting with two.

theorem p205_l117_counterexample :
    Spectrum (fun x => (dyadicWave x : ℂ)) 2 ≠ 1/2 := by
  rw [p205_l117_corrected]
  have e (k : ℕ) : (2:ℤ) = 2^(k+1) ↔ k = 0 := by
    constructor
    · intro h
      have w : (1:ℕ) = k+1 := (pow_right_strictMono₀ (by norm_num : (1:ℤ) < 2)).injective
        (by simpa only [pow_one] using h)
      omega
    rintro rfl; simp
  have u (k : ℕ) : (2:ℤ) ≠ -2^(k+1) := by
    have : (0:ℤ) < 2^(k+1) := by positivity
    omega
  simp_rw [e,if_neg (u _)]
  rw [tsum_zero,sub_zero,tsum_eq_single 0 (fun k hk => if_neg hk),if_pos rfl]
  intro h
  have a : (2*Complex.I*2:ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have v : (1:ℂ) = 2*Complex.I*2*(1/2) := by
    rw [← h]; norm_num only [zero_add,pow_one,mul_inv_cancel₀ a]
  have w := congrArg Complex.re v
  norm_num at w
abbrev FirstDyadicCoefficientMismatch := p205_l117_counterexample -- 205:117-118 The positive second complex Fourier coefficient is not the real sine amplitude one half.

end Lebl.BasicAnalysis2.Chapter11
