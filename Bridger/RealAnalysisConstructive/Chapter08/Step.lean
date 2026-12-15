import Bridger.RealAnalysisConstructive.Chapter08.Recovery
import Bridger.RealAnalysisConstructive.Chapter07.Fourier

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Set Real Filter Topology MeasureTheory intervalIntegral Chapter03 Chapter04 Chapter05 Chapter07
variable {a b x : ℝ}

def example_8_3_13 (t : ℝ) := (t ∈ Ioo (-π) 0) ⊕' (t ∈ Ioo 0 π)
def side {t : ℝ} : example_8_3_13 t → ℝ
  | .inl _ => -1
  | .inr _ => 1

-- The zero fill below is for integration and limits only.
def stair (t : ℝ) : ℝ := if sin t < 0 then -1 else if 0 < sin t then 1 else 0
lemma stairRight (i : x ∈ Ioo 0 π) : stair x = 1 := by
  have p := sin_pos_of_pos_of_lt_pi i.1 i.2
  simp [stair,p,p.not_gt]
lemma stairOdd : Function.Odd stair := by
  intro t; unfold stair; rw [sin_neg]
  split_ifs <;> norm_num <;> linarith
lemma stairLeft (i : x ∈ Ioo (-π) 0) : stair x = -1 := by
  have e := stairRight (x := -x) ⟨by linarith [i.2],by linarith [i.1]⟩
  rw [stairOdd x] at e; linarith
theorem p308_l15 : (∀ t (d : example_8_3_13 t), stair t = side d) ∧
    UC stair (Ioo (-π) 0) ∧ UC stair (Ioo 0 π) := by
  refine ⟨fun t d => ?_,fun _ p => ⟨1,one_pos,fun _ i _ j _ => ?_⟩,
    fun _ p => ⟨1,one_pos,fun _ i _ j _ => ?_⟩⟩
  · cases d with
    | inl i => exact stairLeft i
    | inr i => exact stairRight i
  · simpa [stairLeft i,stairLeft j] using p.le
  simpa [stairRight i,stairRight j] using p.le

lemma stairReg : Regular stair := by
  apply IntervalIntegrable.trans (b := 0)
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [pi_pos])]
    exact (integrableOn_const (C := (-1:ℝ)) measure_Ioo_lt_top.ne).congr_fun
      (fun _ i => (stairLeft i).symm) measurableSet_Ioo
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
  exact (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne).congr_fun
    (fun _ i => (stairRight i).symm) measurableSet_Ioo
theorem p308_l22 (n : ℕ) :
    IntervalIntegrable (fun t => stair t*C n t) volume (-π) π ∧
    IntervalIntegrable (fun t => stair t*S n t) volume (-π) π :=
  ⟨stairReg.mul_continuousOn (by unfold C; fun_prop),stairReg.mul_continuousOn (by unfold S; fun_prop)⟩
theorem p308_l31 (n : ℕ) : A stair n = 0 ∧ B stair n = 2*(1-(-1:ℝ)^n)/(π*n) := by
  obtain ⟨r,s⟩ := lemma_8_3_11_2 stairReg stairOdd n
  refine ⟨r,?_⟩
  by_cases e : n = 0
  · subst n; rw [s]; simp [S]
  rw [s,integral_congr_Ioo_of_le pi_pos.le (g := fun t => (0*t+1)*S n t)
    (fun _ i => by simp [stairRight i]),linearSin 0 π 0 1 e]
  simp [C,cos_nat_mul_pi]; field_simp; ring

def pulse (N : ℕ) (x : ℝ) := 4/π * ∑ k ∈ Finset.range N, sin ((2*k+1:ℝ)*x)/(2*k+1:ℝ)
theorem p308_l52 (N : ℕ) (x : ℝ) : definition_8_0_2 stair (2*N) x = pulse N x := by
  unfold definition_8_0_2 pulse
  induction N with
  | zero => simp [(p308_l31 _).1]
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ← add_assoc,← add_assoc,ih,Finset.sum_range_succ]
    rw [mul_add,add_assoc]; congr 1
    simp [term,S,(p308_l31 _).1,(p308_l31 _).2,pow_add,pow_mul,mul_inv_rev] <;> field_simp <;> ring

lemma pulseSaw (N : ℕ) (x : ℝ) :
    pulse N x = 4/π*(sums saw (2*N) x-1/2*sums saw N (2*x)) := by
  unfold pulse sums
  congr 1
  induction N with
  | zero => simp [pref]
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by omega,Chapter03.step,Chapter03.step,Chapter03.step,Finset.sum_range_succ,ih]
    generalize pref (fun i => saw i x) (2*N) = U
    generalize pref (fun i => saw i (2*x)) N = V
    simp only [saw,Chapter03.fourier,harm,Chapter03.wave,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    rw [show (2*(N:ℝ)+1+1)*x = (N+1:ℝ)*(2*x) by ring,
      show 2*(N:ℝ)+1+1 = 2*(N+1:ℝ) by ring]
    field_simp; ring

theorem p308_l61 (i : x ∈ Ioo 0 π) : Tendsto (fun n => pulse n x) atTop (𝓝 1) := by
  have u := exercise_7_1_10_b (x := x) ⟨i.1,by linarith [i.2,pi_pos]⟩
  have v := exercise_7_1_10_b (x := 2*x) ⟨by linarith [i.1],by linarith [i.2]⟩
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  simp_rw [pulseSaw]
  have E : 4/π*((π-x)/2-(1/2)*((π-2*x)/2)) = 1 := by field_simp; ring
  conv_rhs => rw [← E]
  exact ((u.comp t).sub (v.const_mul (1/2))).const_mul (4/π)

theorem p308_l62 (o : a ≤ b) (h : ∀ k : ℤ, k*π ∉ Icc a b) :
    ∃ f, U pulse f (Icc a b) := by
  obtain ⟨f,u⟩ := exercise_7_1_10_a_corrected o (fun k i =>
    h (2*k) (by push_cast; constructor <;> linarith [i.1,i.2]))
  obtain ⟨g,v⟩ := exercise_7_1_10_a_corrected (show 2*a ≤ 2*b by linarith)
    (fun k i => h k ⟨by linarith [i.1],by linarith [i.2]⟩)
  refine ⟨fun t => 4/π*(f t-1/2*g (2*t)),fun e p => ?_⟩
  obtain ⟨N,r⟩ := u (π*e/8) (by positivity)
  obtain ⟨M,s⟩ := v (π*e/4) (by positivity)
  refine ⟨max N M,fun n w t j => ?_⟩
  have l := abs_le.mp (r (2*n) (by omega) t j)
  have m := abs_le.mp (s n (by omega) (2*t) ⟨by linarith [j.1],by linarith [j.2]⟩)
  rw [pulseSaw,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4/π),div_mul_eq_mul_div,
    div_le_iff₀ pi_pos]
  have w : |sums saw (2*n) t-1/2*sums saw n (2*t)-
      (f t-1/2*g (2*t))| ≤ π*e/4 :=
    abs_le.mpr ⟨by linarith [l.1,m.2],by linarith [l.2,m.1]⟩
  linarith

lemma pulseShift (n : ℕ) (x : ℝ) (k : ℤ) :
    pulse n (x+k*π) = (-1:ℝ)^k*pulse n x := by
  unfold pulse; rw [mul_left_comm]
  congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
  intro j _
  rw [mul_add,show (2*j+1:ℝ)*(k*π) = k*π+(((j:ℤ)*k:ℤ):ℝ)*(2*π) by push_cast; ring,
    ← add_assoc,sin_add_int_mul_two_pi,sin_add_int_mul_pi,mul_div_assoc]
theorem p308_l64 (k : ℤ) (i : x ∈ Ioo 0 π) :
    Function.Periodic stair (2*π) ∧ stair (x+k*π) = (-1:ℝ)^k ∧
      Tendsto (fun n => pulse n (x+k*π)) atTop (𝓝 ((-1:ℝ)^k)) := by
  refine ⟨fun t => by simp [stair],?_,?_⟩
  · have p := sin_pos_of_pos_of_lt_pi i.1 i.2
    rw [stair,sin_add_int_mul_pi]
    have q : ((-1:ℝ)^k)^2 = 1 := by
      rw [← cos_int_mul_pi,← sq_abs,abs_cos_int_mul_pi,one_pow]
    rcases sq_eq_one_iff.mp q with h|h <;> simp [h,p,p.not_gt]
  simp_rw [pulseShift]
  simpa using (p308_l61 i).const_mul ((-1:ℝ)^k)
def p308_l79 := pulse 5
theorem p309_l03 (k : ℤ) (n : ℕ) : pulse n (k*π) = 0 := by
  simpa [pulse] using pulseShift n 0 k
theorem p309_l06 : ¬∃ f, U pulse f univ := by
  rintro ⟨f,h⟩
  have z : f 0 = 0 := tendsto_nhds_unique (point h 0 trivial)
    (by simpa [pulse] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))))
  have u := theorem_7_1_13 (restrictU h (subset_univ (Icc 0 π)))
    (fun _ => contUC (by unfold pulse; fun_prop))
  obtain ⟨d,p,r⟩ := u (1/2) (by norm_num)
  let t := min (d/2) (π/2)
  have j : t ∈ Ioo 0 π := ⟨lt_min (half_pos p) (half_pos pi_pos),
    (min_le_right ..).trans_lt (half_lt_self pi_pos)⟩
  have w := r t ⟨j.1.le,j.2.le⟩ 0 ⟨le_rfl,pi_pos.le⟩
    (by rw [sub_zero,abs_of_pos j.1]; exact (min_le_left ..).trans_lt (half_lt_self p))
  rw [z,tendsto_nhds_unique (point h t trivial) (p308_l61 j)] at w; norm_num at w
def p309_l14 := pulse 15

lemma rampSum (n : ℕ) (x : ℝ) : definition_8_0_2 id n x = -2*sums saw n (x+π) := by
  unfold definition_8_0_2 sums pref
  simp only [(exercise_8_0_3_d _).1,zero_div,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term,(exercise_8_0_3_d _).1,(exercise_8_0_3_d _).2,S,saw,Chapter03.fourier,harm,Chapter03.wave,
    ← Nat.cast_succ,mul_add,sin_add_nat_mul_pi,Nat.add_comm 1 j,pow_succ]; ring
theorem exercise_8_3_5_d_absolute (h : sin x ≠ 0) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, |term (A id) (B id) (j+1) x|) atTop atTop := by
  have e (j : ℕ) : term (A id) (B id) (j+1) x = -2*Chapter03.fourier sin (x+π) j := by
    simp only [term,(exercise_8_0_3_d _).1,(exercise_8_0_3_d _).2,S,
      Chapter03.fourier,harm,Chapter03.wave,← Nat.cast_succ,mul_add,sin_add_nat_mul_pi,Nat.add_comm 1 j,pow_succ]; ring
  apply tendsto_atTop_mono _ (exercise_3_3_16 (x := x+π) (by simpa using h))
  intro n; unfold pref; apply Finset.sum_le_sum
  intro j _; rw [e,abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
theorem exercise_8_3_5_d (i : x ∈ Ioo (-π) π) :
    Tendsto (fun n => definition_8_0_2 id n x) atTop (𝓝 x) := by
  simp_rw [rampSum]
  have E : -2*((π-(x+π))/2) = x := by ring
  conv_rhs => rw [← E]
  exact (exercise_7_1_10_b (x := x+π) ⟨by linarith [i.1],by linarith [i.2]⟩).const_mul (-2)
theorem exercise_8_3_5_d_uniform (l : -π < a) (o : a ≤ b) (r : b < π) :
    U (definition_8_0_2 id) id (Icc a b) := by
  obtain ⟨g,v⟩ := exercise_7_1_10_a_corrected (show a+π ≤ b+π by linarith) (by
    intro k i
    have p := sin_pos_of_pos_of_lt_pi (x := k*π) (by linarith [i.1]) (by linarith [i.2])
    rw [sin_int_mul_pi] at p; exact lt_irrefl _ p)
  intro e p
  obtain ⟨N,w⟩ := v (e/2) (half_pos p)
  refine ⟨N,fun n j t i => ?_⟩
  have s : t+π ∈ Icc (a+π) (b+π) := ⟨by linarith [i.1],by linarith [i.2]⟩
  have h : t = -2*g (t+π) := tendsto_nhds_unique
    (exercise_8_3_5_d ⟨l.trans_le i.1,i.2.trans_lt r⟩)
    (by simp_rw [rampSum]; exact (point v _ s).const_mul _)
  rw [rampSum,show id t = -2*g (t+π) from h,← mul_sub,abs_mul]
  norm_num; linarith [w n j _ s]
theorem exercise_8_3_5_d_ends : (∀ n, definition_8_0_2 id n (-π) = 0 ∧
    definition_8_0_2 id n π = 0) ∧ ¬∃ f, U (definition_8_0_2 id) f D := by
  have e (n : ℕ) : definition_8_0_2 id n (-π) = 0 ∧ definition_8_0_2 id n π = 0 := by
    rw [rampSum,rampSum,neg_add_cancel,show π+π = 0+2*π by ring,exercise_7_1_10]
    simp [sums,pref,saw,Chapter03.fourier,Chapter03.wave]
  refine ⟨e,?_⟩
  rintro ⟨f,h⟩
  have z : f π = 0 := tendsto_nhds_unique (point h π ⟨orderPi,le_rfl⟩)
    (by simp only [(e _).2]; exact tendsto_const_nhds)
  have v := theorem_7_1_13 h (fun _ => contUC (by unfold definition_8_0_2 term S C; fun_prop))
  obtain ⟨d,p,r⟩ := v (π/4) (by positivity)
  let t := π-min (d/2) (π/2)
  have i : t ∈ Ioo (-π) π := by
    unfold t; constructor <;> linarith [min_le_right (d/2) (π/2),lt_min (half_pos p) (half_pos pi_pos),pi_pos]
  have j := Ioo_subset_Icc_self i
  have b := r t j π ⟨orderPi,le_rfl⟩ (by
    rw [abs_of_neg (sub_neg.mpr i.2)]; unfold t; linarith [min_le_left (d/2) (π/2)])
  rw [tendsto_nhds_unique (point h t j) (exercise_8_3_5_d i),z] at b
  unfold t at b; linarith [(abs_le.mp b).2,min_le_right (d/2) (π/2),pi_pos]

abbrev StepInput := @example_8_3_13
abbrev ConstructiveSides := @p308_l15
abbrev StepMoments := @p308_l22
abbrev StepCoefficients := @p308_l31
abbrev StepSeries := @p308_l52
abbrev StepLimit := @p308_l61
abbrev StepAway := @p308_l62
abbrev StepCells := @p308_l64
abbrev StepFiveTrace := @p308_l79
abbrev StepMissingValues := @p309_l03
abbrev StepNotUniform := @p309_l06
abbrev StepFifteenTrace := @p309_l14
abbrev RampInterior := @exercise_8_3_5_d
abbrev RampEndpoints := @exercise_8_3_5_d_ends

abbrev RampUniformInterior := @exercise_8_3_5_d_uniform

abbrev RampAbsoluteDivergence := @exercise_8_3_5_d_absolute

end
end Bridger.RealAnalysisConstructive.Chapter08
