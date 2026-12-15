import Bridger.RealAnalysisConstructive.Chapter08.Coefficients

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set MeasureTheory intervalIntegral

abbrev p300_l43 (f : ℝ → ℝ) := (Function.Even f,Function.Odd f)
theorem exercise_8_2_6_a (f : ℝ → ℝ) :
    (Function.Even f → ∀ n, B f n = 0) ∧ (Function.Odd f → ∀ n, A f n = 0) :=
  ⟨evenB,oddA⟩
def evenPart (f : ℝ → ℝ) (x : ℝ) := (f x+f (-x))/2
def oddPart (f : ℝ → ℝ) (x : ℝ) := (f x-f (-x))/2
theorem exercise_8_2_6_b (f : ℝ → ℝ) : f = evenPart f+oddPart f ∧
    Function.Even (evenPart f) ∧ Function.Odd (oddPart f) := by
  refine ⟨?_,?_,?_⟩
  · funext x; simp [evenPart,oddPart]; ring
  · intro x; simp [evenPart,add_comm]
  intro x; simp [oddPart]; ring
theorem exercise_8_2_6_c {f : ℝ → ℝ} (h : Regular f) (n : ℕ) :
    A f n = A (evenPart f) n ∧ B f n = B (oddPart f) n := by
  have a := integral_comp_neg (a := -π) (b := π) (fun x => f x*C n x)
  have b := integral_comp_neg (a := -π) (b := π) (fun x => f x*S n x)
  simp only [neg_neg,C,S,mul_neg,sin_neg,cos_neg,intervalIntegral.integral_neg] at a b
  have q := ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp h).symm
  simp only [neg_neg] at q
  constructor
  · unfold A moment evenPart
    simp_rw [div_mul_eq_mul_div,add_mul]
    rw [intervalIntegral.integral_div,integral_add (h.mul_continuousOn (by unfold C; fun_prop))
      (q.mul_continuousOn (by unfold C; fun_prop))]
    unfold C; rw [a]; ring
  unfold B moment oddPart
  simp_rw [div_mul_eq_mul_div,sub_mul]
  rw [intervalIntegral.integral_div,integral_sub (h.mul_continuousOn (by unfold S; fun_prop))
    (q.mul_continuousOn (by unfold S; fun_prop))]
  unfold S; rw [show (∫ x in -π..π, f (-x)*sin (n*x)) = -moment f (S n) by
    unfold moment S; linarith]
  unfold moment S; ring

theorem exercise_8_2_7_a (n : ℕ) :
    let d : ℂ := if n = 0 then π/2 else ((-1:ℝ)^n-1)/(π*n^2)
    coeff (liftR abs) n = d ∧ coeff (liftR abs) (-(n:ℤ)) = d := by
  have h := p297_l42 (f := abs) (continuous_abs.intervalIntegrable ..) n
  rw [(exercise_8_0_3_e n).1,(exercise_8_0_3_e n).2] at h
  dsimp only; rw [h.1,h.2]; split_ifs <;> push_cast <;> constructor <;> ring
theorem exercise_8_2_7_b (n : ℕ) :
    let d : ℂ := if n = 0 then π/2 else (1-(-1:ℝ)^n)/(π*n^2)
    coeff (liftR (fun x => π-|x|)) n = d ∧ coeff (liftR (fun x => π-|x|)) (-(n:ℤ)) = d := by
  have h := p297_l42 (f := fun x => π-|x|) (intC (by fun_prop)) n
  rw [(exercise_8_0_3_f n).1,(exercise_8_0_3_f n).2] at h
  dsimp only; rw [h.1,h.2]; split_ifs <;> push_cast <;> constructor <;> ring

def tri (x : ℝ) := max (-π-x) (min x (π-x))
theorem p301_l10 (x : ℝ) : (x ≤ -(π/2) → tri x = -π-x) ∧
    (x ∈ Icc (-(π/2)) (π/2) → tri x = x) ∧ (π/2 ≤ x → tri x = π-x) := by
  unfold tri; constructor
  · intro h; exact max_eq_left ((min_le_left ..).trans (by linarith))
  constructor
  · rintro ⟨l,r⟩; rw [min_eq_left (by linarith),max_eq_right (by linarith)]
  intro h; rw [min_eq_right (by linarith),max_eq_right (by linarith [pi_pos])]
theorem p301_l09 : Function.Odd tri := by
  intro x
  rcases le_or_gt x (-(π/2)) with h|h
  · rw [(p301_l10 _).1 h,(p301_l10 _).2.2 (by linarith)]; ring
  rcases le_or_gt (π/2) x with k|k
  · rw [(p301_l10 _).2.2 k,(p301_l10 _).1 (by linarith)]; ring
  rw [(p301_l10 x).2.1 ⟨h.le,k.le⟩,(p301_l10 _).2.1 ⟨by linarith,by linarith⟩]
theorem exercise_8_2_8 (n : ℕ) : A tri n = 0 ∧ B tri n = 4*sin (n*(π/2))/(π*n^2) := by
  refine ⟨oddA p301_l09 _,?_⟩
  by_cases h : n = 0
  · simp [B,moment,S,h]
  have c : Continuous (fun t => tri t*S n t) := by unfold tri S; fun_prop
  unfold B moment
  rw [twice (by intro x; simp [p301_l09 x,S,mul_neg]) c,
    ← integral_add_adjacent_intervals (c.intervalIntegrable 0 (π/2)) (c.intervalIntegrable _ π),
    integral_congr (a := 0) (g := fun t => (1*t+0)*S n t) (by
      rw [uIcc_of_le (by positivity)]; intro t i; simp [(p301_l10 t).2.1 ⟨by linarith [i.1,pi_pos],i.2⟩]),
    integral_congr (a := π/2) (g := fun t => (-1*t+π)*S n t) (by
      try dsimp only
      rw [uIcc_of_le (by linarith [pi_pos])]; intro t i; dsimp only; rw [(p301_l10 _).2.2 i.1]; ring),
    linearSin _ _ _ _ h,linearSin _ _ _ _ h]
  simp [S,C,sin_nat_mul_pi]; field_simp; ring

theorem exercise_8_2_9_basis {L : ℝ} (p : 0 < L) (k : ℤ) :
    Function.Periodic (fun t => E k (π/L*t)) (2*L) := by
  intro t
  try dsimp only
  rw [show π/L*(t+2*L) = π/L*t+2*π by field_simp <;> ring]
  simp [E,mul_add,corollary_8_2_4,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi]
theorem exercise_8_2_9 {L : ℝ} (p : 0 < L) (f g : ℝ → ℝ) :
    (∫ t in -L..L, f (π/L*t)*g (π/L*t))/L = moment f g/π := by
  rw [integral_comp_mul_left (f := fun t => f t*g t) (div_pos pi_pos p).ne',
    mul_neg,div_mul_cancel₀ _ p.ne',smul_eq_mul]
  unfold moment; field_simp
theorem exercise_8_2_9_complex {L : ℝ} (p : 0 < L) (f : CF) (k : ℤ) :
    (∫ t in -L..L, f (π/L*t)*E (-k) (π/L*t))/(2*L:ℂ) = coeff f k := by
  rw [integral_comp_mul_left (f := fun t => f t*E (-k) t) (div_pos pi_pos p).ne',
    mul_neg,div_mul_cancel₀ _ p.ne',Complex.real_smul]
  unfold coeff; push_cast; field_simp [Complex.ofReal_ne_zero.mpr p.ne']
theorem exercise_8_2_9_examples {L : ℝ} (p : 0 < L) (n : ℕ) :
    (∫ t in -L..L, (π/L*t)*S n (π/L*t))/L = -2*(-1:ℝ)^n/n ∧
    (∫ t in -L..L, |π/L*t| * C n (π/L*t))/L =
      if n = 0 then π else 2*((-1:ℝ)^n-1)/(π*n^2) :=
  ⟨(exercise_8_2_9 p id (S n)).trans (exercise_8_0_3_d n).2,
    (exercise_8_2_9 p abs (C n)).trans (exercise_8_0_3_e n).1⟩

abbrev EvenOddTests := @p300_l43
abbrev ParityKillsModes := @exercise_8_2_6_a
abbrev SplitByReflection := @exercise_8_2_6_b
abbrev FourierSplitting := @exercise_8_2_6_c
abbrev AbsoluteComplexModes := @exercise_8_2_7_a
abbrev TentComplexModes := @exercise_8_2_7_b
abbrev TriangleGraph := @tri
abbrev TrianglePieces := @p301_l10
abbrev TriangleOdd := @p301_l09
abbrev TriangleFourier := @exercise_8_2_8
abbrev RescaledHarmonics := @exercise_8_2_9_basis
abbrev RescaledCoefficients := @exercise_8_2_9
abbrev RescaledComplexCoefficients := @exercise_8_2_9_complex
abbrev RescaledExamples := @exercise_8_2_9_examples

end
end Bridger.RealAnalysisConstructive.Chapter08
