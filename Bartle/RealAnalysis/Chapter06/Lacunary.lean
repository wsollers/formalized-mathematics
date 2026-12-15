import Bartle.RealAnalysis.Chapter06.Derivative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Real Filter Topology Set Finset

abbrev rough (x : ℝ) := ∑' j, roughTerm j x
abbrev bend (f : ℝ → ℝ) (c h : ℝ) := 2*f c-f (c+h)-f (c-h)

theorem modeBend (c h : ℝ) (j : ℕ) :
    bend (roughTerm j) c h = (1/2:ℝ)^j * (2*cos (3^j*c)*(1-cos (3^j*h))) := by
  unfold bend roughTerm
  rw [mul_add,mul_sub,cos_add,cos_sub]; ring

theorem lowFrequency (c h : ℝ) (j : ℕ) :
    -((9/2:ℝ)^j*h^2) ≤ bend (roughTerm j) c h := by
  have A : (9/2:ℝ)^j*h^2 = (1/2:ℝ)^j*(3^j*h)^2 := by
    rw [mul_pow,← pow_mul,mul_comm j 2,pow_mul,← mul_assoc,← mul_pow]; norm_num
  rw [A,modeBend,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p := Real.one_sub_sq_div_two_le_cos (x := 3^j*h)
  nlinarith [mul_nonneg (show 0 ≤ 1+cos (3^j*c) by linarith [(abs_le.mp (abs_cos_le_one (3^j*c))).1])
    (sub_nonneg.mpr (cos_le_one (3^j*h)))]

theorem meshBend (k : ℤ) (n : ℕ) :
    (1/2:ℝ)^n ≤ bend rough (k*(2*(π/3^n))) (π/3^n) := by
  let h := π/3^n
  let c := k*(2*h)
  let W := fun j => bend (roughTerm j) c h
  have B (j : ℕ) (l : n ≤ j) : cos (3^j*c) = 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
    have e : (3:ℝ)^(n+m)*c = 0+((3^m*k:ℤ):ℝ)*(2*π) := by
      unfold c h; push_cast; rw [pow_add]; field_simp; ring
    rw [e,cos_add_int_mul_two_pi,cos_zero]
  have H : W n = 4*(1/2:ℝ)^n := by
    unfold W
    rw [modeBend,B n le_rfl,show (3:ℝ)^n*h = π by unfold h; field_simp,cos_pi]; ring
  have L (m : ℕ) : (∑ j ∈ range m, W j) ≥ -((2/7:ℝ)*(9/2)^m*h^2) := by
    induction m with
    | zero => simp; nlinarith [sq_nonneg h]
    | succ m ih =>
      rw [sum_range_succ,pow_succ]
      have A : -((9/2:ℝ)^m*h^2) ≤ W m := lowFrequency c h m
      linarith
  have S := p171_l35.1
  have Z : Summable W := (((S c).mul_left 2).sub (S (c+h))).sub (S (c-h))
  have U : (∑ j ∈ range (n+1), W j) ≤ ∑' j, W j := by
    apply Z.sum_le_tsum
    intro j u
    have z : n ≤ j := by simp at u; omega
    unfold W
    rw [modeBend,B j z]
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _)))
  have V : (∑' j, W j) = bend rough c h := by
    simp only [W,bend,rough]
    rw [(((S c).mul_left 2).sub (S (c+h))).tsum_sub (S (c-h)),
      ((S c).mul_left 2).tsum_sub (S (c+h)),tsum_mul_left]
  rw [sum_range_succ,H,V] at U
  have e : (9/2:ℝ)^n*h^2 = (1/2:ℝ)^n*π^2 := by
    rw [show (9/2:ℝ) = (1/2)*3^2 by norm_num,mul_pow,← pow_mul,mul_comm 2 n,pow_mul]
    unfold h; field_simp
  have R : π^2 ≤ (21:ℝ)/2 := by nlinarith [pi_lt_d2,pi_pos]
  have T := L n
  rw [mul_assoc,e] at T
  change _ ≤ bend rough c h
  linarith [mul_le_mul_of_nonneg_left R (show (0:ℝ) ≤ (1/2:ℝ)^n by positivity)]

theorem pointwiseSlopeBound {f : ℝ → ℝ} {a : ℝ} (H : DifferentiableAt ℝ f a) :
    ∃ M > 0, ∃ δ > 0, ∀ t, |t-a| < δ → |f t-f a| ≤ M*|t-a| := by
  have T := hasDerivAt_iff_tendsto_slope.mp H.hasDerivAt
  obtain ⟨δ,p,q⟩ := Metric.mem_nhdsWithin_iff.mp
    (T.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  refine ⟨|deriv f a|+1,by positivity,δ,p,fun t h => ?_⟩
  by_cases u : t = a
  · simp [u]
  have b : dist (slope f a t) (deriv f a) < 1 := q ⟨by rwa [Metric.mem_ball,Real.dist_eq],u⟩
  rw [Real.dist_eq,slope_def_field] at b
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr u))).mp (by
    rw [← abs_div]; linarith [abs_sub_abs_le_abs_sub ((f t-f a)/(t-a)) (deriv f a)])

theorem p171_l33 (a : ℝ) : ¬ DifferentiableAt ℝ rough a := by
  intro H
  obtain ⟨M,p,δ,q,A⟩ := pointwiseSlopeBound H
  have T := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3/2)
  have V : Tendsto (fun n : ℕ => π/3^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3))
  obtain ⟨n,L,R⟩ := ((T.eventually (eventually_gt_atTop (12*M*π))).and
    (V.eventually (gt_mem_nhds (show 0 < δ/3 by positivity)))).exists
  let h := π/3^n
  let k := ⌊a/(2*h)⌋
  let c := (k:ℝ)*(2*h)
  have z : 0 < h := by unfold h; positivity
  have l : c ≤ a := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
  have u : a < c+2*h := by
    have w := (div_lt_iff₀ (by positivity : 0 < 2*h)).mp (Int.lt_floor_add_one (a/(2*h)))
    unfold c k; linarith
  change h < δ/3 at R
  have P (t : ℝ) (v : |t-a| ≤ 3*h) : |rough t-rough a| ≤ M*(3*h) :=
    (A _ (v.trans_lt (by linarith))).trans (mul_le_mul_of_nonneg_left v p.le)
  have C := (abs_le.mp (P c (abs_le.mpr ⟨by linarith,by linarith⟩))).2
  have D := (abs_le.mp (P (c+h) (abs_le.mpr ⟨by linarith,by linarith⟩))).1
  have E := (abs_le.mp (P (c-h) (abs_le.mpr ⟨by linarith,by linarith⟩))).1
  have J : (1/2:ℝ)^n ≤ bend rough c h := meshBend k n
  have B : (1/2:ℝ)^n ≤ 12*M*h := by unfold bend at J; linarith
  unfold h at B
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),← mul_pow,show (1:ℝ)/2*3 = 3/2 by norm_num] at B
  exact L.not_ge B

abbrev NowhereDifferentiableCosines := @p171_l33

end
end Bartle.RealAnalysis.Chapter06
