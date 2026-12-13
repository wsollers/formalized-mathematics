import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Mathlib.Analysis.Normed.Group.AddCircle

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

def theorem_7_18_wave (x : ℝ) := ‖(x : AddCircle (2:ℝ))‖
noncomputable abbrev TriangleWave := @theorem_7_18_wave

theorem theorem_7_18_period (x : ℝ) (k : ℤ) :
    TriangleWave (x+k*2) = TriangleWave x := by
  unfold TriangleWave theorem_7_18_wave
  rw [AddCircle.coe_add,← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]
noncomputable abbrev WavePeriod := @theorem_7_18_period

theorem theorem_7_18_bounds (x : ℝ) : 0 ≤ TriangleWave x ∧ TriangleWave x ≤ 1 :=
  ⟨norm_nonneg _,(AddCircle.norm_le_half_period 2 (by norm_num : (2:ℝ) ≠ 0)).trans_eq (by norm_num)⟩
noncomputable abbrev TriangleWaveBounds := @theorem_7_18_bounds

theorem theorem_7_18_abs (h : |x| ≤ 1) : TriangleWave x = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 2 (by norm_num : (2:ℝ) ≠ 0)).mpr (by norm_num; exact h)
noncomputable abbrev TriangleWaveOnFundamentalInterval := @theorem_7_18_abs

theorem theorem_7_18_lipschitz (x y : ℝ) :
    |TriangleWave x-TriangleWave y| ≤ |x-y| := by
  apply (abs_norm_sub_norm_le _ _).trans
  change ‖((x-y:ℝ) : AddCircle (2:ℝ))‖ ≤ |x-y|
  rcases le_total |x-y| 1 with h|h
  · exact (theorem_7_18_abs h).le
  exact (theorem_7_18_bounds _).2.trans h
noncomputable abbrev TriangleWaveLipschitz := @theorem_7_18_lipschitz

theorem helper_half_step (z : ℝ) :
    ∃ e : ℝ, |e| = 1/2 ∧ |TriangleWave (z+e)-TriangleWave z| = 1/2 := by
  let k := round ((2:ℝ)⁻¹*z)
  let r := z-k*2
  have E : TriangleWave z = |r| := AddCircle.norm_eq 2
  have B := (theorem_7_18_bounds z).2
  rw [E,abs_le] at B
  have A (e : ℝ) (h : |r+e| ≤ 1) : TriangleWave (z+e) = |r+e| := by
    rw [show z+e = r+e+k*2 by unfold r; ring,theorem_7_18_period,theorem_7_18_abs h]
  rcases le_total r 0 with p|p
  · rcases le_total r (-1/2) with q|q
    · refine ⟨1/2,by norm_num,?_⟩
      rw [A _ (abs_le.mpr (by constructor <;> linarith)),E,abs_of_nonpos (by linarith : r+1/2 ≤ 0),abs_of_nonpos p]
      norm_num [show -(r+1/2)- -r = -1/2 by ring]
    refine ⟨-(1/2),by norm_num,?_⟩
    rw [A _ (abs_le.mpr (by constructor <;> linarith)),E,abs_of_nonpos (by linarith : r+ -(1/2) ≤ 0),abs_of_nonpos p]
    norm_num [show -(r+ -(1/2))- -r = 1/2 by ring]
  rcases le_total r (1/2) with q|q
  · refine ⟨1/2,by norm_num,?_⟩
    rw [A _ (abs_le.mpr (by constructor <;> linarith)),E,abs_of_nonneg (by linarith : 0 ≤ r+1/2),abs_of_nonneg p]
    norm_num
  refine ⟨-(1/2),by norm_num,?_⟩
  rw [A _ (abs_le.mpr (by constructor <;> linarith)),E,abs_of_nonneg (by linarith : 0 ≤ r+ -(1/2)),abs_of_nonneg p]
  norm_num
noncomputable abbrev TriangleWaveHalfStep := @helper_half_step

def helper_wave_term (n : ℕ) (t : ℝ) := (3/4:ℝ)^n*TriangleWave (4^n*t)
noncomputable abbrev WaveTerm := @helper_wave_term

theorem helper_wave_sum (x : ℝ) : Summable (fun n => WaveTerm n x) := by
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
  · intro n; exact mul_nonneg (by positivity) (theorem_7_18_bounds _).1
  intro n; exact mul_le_of_le_one_right (by positivity) (theorem_7_18_bounds _).2
noncomputable abbrev WaveSeriesSummable := @helper_wave_sum

theorem theorem_7_18_continuous : Continuous (fun x => ∑' n, WaveTerm n x) := by
  have C : Continuous TriangleWave := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    exact ⟨ε,he,fun y hy => by simpa only [Real.dist_eq] using
      (theorem_7_18_lipschitz y x).trans_lt (show |y-x| < ε by simpa [Real.dist_eq] using hy)⟩
  apply continuous_tsum (u := fun n => (3/4:ℝ)^n)
  · intro n; unfold WaveTerm helper_wave_term; fun_prop
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  intro n x
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ WaveTerm n x from
    mul_nonneg (by positivity) (theorem_7_18_bounds _).1)]
  exact mul_le_of_le_one_right (by positivity) (theorem_7_18_bounds _).2
noncomputable abbrev ContinuousTriangleWaveSeries := @theorem_7_18_continuous

theorem helper_wave_increment (x h : ℝ) (n : ℕ) :
    |WaveTerm n (x+h)-WaveTerm n x| ≤ 3^n*|h| := by
  unfold WaveTerm helper_wave_term
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (3/4:ℝ)^n)]
  apply (mul_le_mul_of_nonneg_left (theorem_7_18_lipschitz _ _) (by positivity)).trans
  rw [mul_add,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^n),
    ← mul_assoc,← mul_pow]
  norm_num
noncomputable abbrev WaveTermIncrementBound := @helper_wave_increment

theorem helper_wave_step (x : ℝ) (m : ℕ) :
    ∃ h : ℝ, |h| = (1/2)*(1/4:ℝ)^m ∧
      (3^m+1)/2*|h| ≤ |(∑' n, WaveTerm n (x+h)) - ∑' n, WaveTerm n x| := by
  obtain ⟨e,E,T⟩ := helper_half_step (4^m*x)
  let h := e/(4:ℝ)^m
  have A : |h| = (1/2)*(1/4:ℝ)^m := by
    unfold h; rw [abs_div,E,abs_of_pos (by positivity : 0 < (4:ℝ)^m),div_pow,one_pow]; ring
  let u := fun n => WaveTerm n (x+h)-WaveTerm n x
  have Z (n : ℕ) (l : m < n) : u n = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have Q : ∃ k : ℤ, (4:ℝ)^(m+1+j)*h = k*2 := by
      rw [pow_add,pow_succ]
      unfold h
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp E with rfl|rfl
      · refine ⟨4^j,?_⟩; push_cast; field_simp; ring
      refine ⟨-(4^j),?_⟩; push_cast; field_simp; ring
    obtain ⟨k,K⟩ := Q
    unfold u WaveTerm helper_wave_term
    rw [mul_add,K,theorem_7_18_period,sub_self]
  have B : |u m| = 3^m*|h| := by
    unfold u WaveTerm helper_wave_term
    rw [← mul_sub,abs_mul,mul_add,show (4:ℝ)^m*h = e by unfold h; field_simp,T,
      abs_of_pos (by positivity : 0 < (3/4:ℝ)^m),A,div_pow,div_pow,one_pow]
    ring
  have R (k : ℕ) : |∑ i ∈ Finset.range k, u i| ≤ (3^k-1)/2*|h| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,pow_succ]
      exact (abs_add_le _ _).trans ((add_le_add ih (helper_wave_increment x h k)).trans_eq (by ring))
  refine ⟨h,A,?_⟩
  rw [← (helper_wave_sum (x+h)).tsum_sub (helper_wave_sum x)]
  change _ ≤ |∑' n, u n|
  rw [tsum_eq_sum (s := Finset.range (m+1)) (fun n hn => Z n (by simp at hn; omega)),Finset.sum_range_succ]
  have L := abs_sub (∑ i ∈ Finset.range m, u i + u m) (∑ i ∈ Finset.range m, u i)
  rw [add_sub_cancel_left] at L
  linarith [R m]
noncomputable abbrev WaveSeriesLargeDifferenceQuotients := @helper_wave_step

theorem theorem_7_18 :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, ¬DifferentiableAt ℝ f x := by
  refine ⟨_,theorem_7_18_continuous,fun x D => ?_⟩
  obtain ⟨C,H⟩ := D.hasDerivAt.isBigO_sub.bound
  obtain ⟨δ,p,R⟩ := Metric.eventually_nhds_iff.mp H
  have T := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).const_mul (1/2)
  rw [mul_zero] at T
  obtain ⟨m,U,V⟩ := ((T.eventually (gt_mem_nhds p)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).eventually
      (eventually_gt_atTop (2*C)))).exists
  obtain ⟨h,A,B⟩ := helper_wave_step x m
  have Q := R (y := x+h) (by rw [Real.dist_eq,add_sub_cancel_left,A]; exact U)
  simp only [Real.norm_eq_abs,add_sub_cancel_left] at Q
  exact (not_lt_of_ge (B.trans Q)) (mul_lt_mul_of_pos_right (by linarith) (by rw [A]; positivity))
noncomputable abbrev NowhereDifferentiable := @theorem_7_18

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
