import Zorich.MathematicalAnalysis1.Chapter06.CalculusProblems

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Real MeasureTheory intervalIntegral
variable {a b : ℝ}

-- 393:15-23 counterexample FirstLegendreMoment | At x=5/3 the two means for exponent one are 5/3 and 1. The angle correction vanishes at both endpoints.
theorem exercise_6_3_8_b_obstruction :
    ∃ x : ℝ, 1 < x ∧
      (1/π)*(∫ t in (0:ℝ)..π, x+√(x^2-1)*cos t) ≠
      (1/π)*(∫ t in (0:ℝ)..π, 1/(x-√(x^2-1)*cos t)) := by
  have sq : √((5/3:ℝ)^2-1) = 4/3 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  let F (t : ℝ) := t+2*arctan (sin t/(2-cos t))
  have nz (t : ℝ) : 0 < 2-cos t := by linarith [cos_le_one t]
  have p (t : ℝ) : 0 < 5/3-4/3*cos t := by linarith [cos_le_one t]
  have D (t) : HasDerivAt F (1/(5/3-4/3*cos t)) t := by
    have L := (hasDerivAt_sin t).div ((hasDerivAt_cos t).const_sub 2) (nz t).ne'
    convert (hasDerivAt_id' t).add ((L.arctan).const_mul 2) using 1 <;> try rfl
    have H : 1+(sin t/(2-cos t))^2 = (5-4*cos t)/(2-cos t)^2 := by
      field_simp [(nz t).ne']; nlinarith [sin_sq_add_cos_sq t]
    have K : 0 < 5-4*cos t := by linarith [cos_le_one t]
    simp only [Pi.div_apply] ; rw [H]; field_simp [(nz t).ne',(p t).ne']
    ring_nf; nlinarith [sin_sq_add_cos_sq t]
  refine ⟨5/3,by norm_num,?_⟩
  rw [sq,integral_add intervalIntegrable_const (show IntervalIntegrable (fun t : ℝ => 4/3*cos t) volume 0 π from Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    integral_cos,integral_eq_sub_of_hasDerivAt (fun t _ => D t)
      ((continuous_const.div (by fun_prop) (fun t => (p t).ne')).intervalIntegrable _ _)]
  simp [F,smul_eq_mul]
  field_simp [pi_pos.ne']; norm_num

def basis {m : ℕ} (θ : Fin m → ℝ) (j : Fin m) (t : ℝ) :=
  ∏ i ∈ Finset.univ.erase j, (t-θ i)/(θ j-θ i)
def interpolant {m : ℕ} (x : Fin m → ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ j, f (x j)*basis x j t

-- 393:24-37 claim CardinalNodes | m distinct nodes; degree at most m−1 as in Chapter 5.
theorem p393_l24 {m : ℕ} {x : Fin m → ℝ} (e : Function.Injective x) (f : ℝ → ℝ) (i : Fin m) :
    interpolant x f (x i) = f (x i) := by
  classical
  rw [interpolant,Finset.sum_eq_single i]
  · have H : basis x i (x i) = 1 := Finset.prod_eq_one (fun j hj =>
      div_self (sub_ne_zero.mpr (e.ne (Finset.mem_erase.mp hj).1.symm)))
    rw [H,mul_one]
  · intro j _ ne
    have H : basis x j (x i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ i⟩) (by simp)
    rw [H,mul_zero]
  · simp

-- 393:24-26 open p393_l26 | Literal degree m−1 fails for lower-degree data, even nonzero constants. The interpolation polynomial has degree at most m−1.
-- 393:24-26 counterexample ConstantInterpolant | Two equal samples at distinct nodes 0 and 1 give a constant.
theorem p393_l26_obstruction (x : ℝ) : interpolant ![0,1] (fun _ => 1) x = 1 := by
  have e : (Finset.univ.erase (1:Fin 2)) = {0} := by decide
  have z : (Finset.univ.erase (0:Fin 2)) = {1} := by decide
  simp [interpolant,Fin.sum_univ_two,basis,e,z] <;> ring

-- 393:45-69 exercise NormalizedWeights | The free index on c is j, not the dummy product index i. Each ratio is invariant under the affine chart.
theorem exercise_6_3_9_a {m : ℕ} (θ : Fin m → ℝ) (e : Function.Injective θ)
    (h : a < b) (f : ℝ → ℝ) :
    let x := fun i => (a+b)/2+(b-a)/2*θ i
    (∫ t in a..b, interpolant x f t) =
      (b-a)/2 * ∑ j, (∫ t in (-1:ℝ)..1, basis θ j t)*f (x j) := by
  intro x
  let d := (b-a)/2
  let c := (a+b)/2
  have D : d ≠ 0 := (half_pos (sub_pos.mpr h)).ne'
  have E (j : Fin m) (t : ℝ) : basis x j (c+d*t) = basis θ j t := by
    apply Finset.prod_congr rfl
    intro i hi
    change (c+d*t-(c+d*θ i))/(c+d*θ j-(c+d*θ i)) = _
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,mul_div_mul_left _ _ D]
  have L := smul_integral_comp_add_mul (a := -1) (b := 1) (interpolant x f) d c
  rw [show c+d*(-1) = a by unfold c d; ring,show c+d*1 = b by unfold c d; ring,smul_eq_mul] at L
  rw [← L]
  simp only [interpolant,E]
  rw [intervalIntegral.integral_finsetSum (by intro i _; apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _; rw [intervalIntegral.integral_const_mul,mul_comm]

-- 393:71-74 exercise MidpointPanel | Constant interpolant on a single panel.
theorem exercise_6_3_9_a_1 (f : ℝ → ℝ) :
    (∫ _ in a..b, f ((a+b)/2)) = (b-a)*f ((a+b)/2) := by simp

-- 393:75-78 exercise TrapezoidPanel | Endpoint interpolant on the standard segment, multiplied by the affine scale.
theorem exercise_6_3_9_a_2 (A B : ℝ) :
    (b-a)/2 * (∫ t in (-1:ℝ)..1, A*(1-t)/2+B*(1+t)/2) = (b-a)/2*(A+B) := by
  have D (t : ℝ) : HasDerivAt (fun x => (A+B)*x/2+(B-A)*x^2/4)
      (A*(1-t)/2+B*(1+t)/2) t := by
    have h := hasDerivAt_id' t
    convert ((h.const_mul (A+B)).div_const 2).add (((h.pow 2).const_mul (B-A)).div_const 4)
      using 1 <;> first | rfl | ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => D t) (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring

-- 393:79-84 exercise SimpsonPanel | The three basis polynomials are t(t−1)/2, 1−t² and t(t+1)/2.
theorem exercise_6_3_9_a_3 (A B C : ℝ) :
    (b-a)/2 * (∫ t in (-1:ℝ)..1, A*t*(t-1)/2+B*(1-t^2)+C*t*(t+1)/2) =
      (b-a)/6*(A+4*B+C) := by
  have D (t : ℝ) : HasDerivAt (fun x => B*x+(C-A)*x^2/4+(A+C-2*B)*x^3/6)
      (A*t*(t-1)/2+B*(1-t^2)+C*t*(t+1)/2) t := by
    have h := hasDerivAt_id' t
    convert ((h.const_mul B).add (((h.pow 2).const_mul (C-A)).div_const 4)).add
      (((h.pow 3).const_mul (A+C-2*B)).div_const 6) using 1 <;> first | rfl | ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => D t) (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring

-- 394:8-19 open exercise_6_3_9_c_1 | No point realizes the proposed first-derivative midpoint error for f(t)=t. A valid second-order kernel uses coefficient 1/24.
-- 394:8-19 counterexample LinearMidpoint | On [0,1] the identity has zero error and derivative one throughout.
theorem exercise_6_3_9_c_1_obstruction :
    ContDiff ℝ 1 (fun t : ℝ => t) ∧
    ¬ ∃ ξ ∈ Icc (0:ℝ) 1, (∫ t in (0:ℝ)..1, t)-1/2 = deriv (fun t : ℝ => t) ξ/4 := by
  refine ⟨contDiff_id,?_⟩
  norm_num [integral_id]

-- 394:20-21 exercise PanelDegrees | Normalized moments: degree one for midpoint and trapezoid, degree three for Simpson. The first failed monomial is included.
theorem exercise_6_3_9_d :
    let I := fun n : ℕ => (∫ t in (-1:ℝ)..1, t^n)
    (∀ n ≤ 1, I n = 2*0^n ∧ I n = (-1)^n+1) ∧
    I 2 ≠ 0 ∧ I 2 ≠ 2 ∧
    (∀ n ≤ 3, I n = ((-1)^n+4*0^n+1)/3) ∧ I 4 ≠ 2/3 := by
  dsimp
  refine ⟨fun n hn => ?_,?_,?_,fun n hn => ?_,?_⟩ <;>
    first | (interval_cases n <;> norm_num [integral_pow]) | norm_num [integral_pow]

-- 394:56-61 claim PiIntegral | The data for all three numerical rules.
theorem p394_l56 : π = 4*∫ x in (0:ℝ)..1, 1/(1+x^2) := by
  simp only [one_div,integral_inv_one_add_sq,arctan_one,arctan_zero]; ring

def ordinate (n i : ℕ) : ℝ := 4/(1+((i:ℝ)/n)^2)

lemma leftPiBound {n : ℕ} (N : 0 < n) :
    |(∑ i ∈ Finset.range n, ordinate n i)/n-π| ≤ 2/n := by
  let x := fun i : ℕ => (i:ℝ)/n
  let f := fun t : ℝ => 4/(1+t^2)
  have k : 0 < (n:ℝ) := by exact_mod_cast N
  have C : Continuous f := continuous_const.div (by fun_prop) (fun _ => by positivity)
  have M : AntitoneOn f (Ici 0) := by
    intro s hs t ht h
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hs h 2) _)
  let J := fun i => ∫ t in x i..x (i+1), f t
  have S : (∑ i ∈ Finset.range n, J i) = π := by
    unfold J
    rw [sum_integral_adjacent_intervals (fun i _ => C.intervalIntegrable _ _)]
    simp only [x,Nat.cast_zero,zero_div,div_self k.ne']
    rw [p394_l56,← intervalIntegral.integral_const_mul]
    apply integral_congr; intro t _; unfold f; ring
  have P (i : ℕ) : 0 ≤ ordinate n i/n-J i ∧
      ordinate n i/n-J i ≤ (ordinate n i-ordinate n (i+1))/n := by
    have D : x (i+1)-x i = 1/n := by unfold x; push_cast; ring
    have q : x i ≤ x (i+1) := sub_nonneg.mp (by rw [D]; positivity)
    have m : x i ∈ Ici (0:ℝ) := by change 0 ≤ (i:ℝ)/n; positivity
    have L := intervalIntegral.integral_mono_on (μ := volume) q (C.intervalIntegrable _ _)
      (intervalIntegrable_const (c := f (x i))) fun t ht =>
        M m (le_trans m ht.1) ht.1
    have U := intervalIntegral.integral_mono_on (μ := volume) q (intervalIntegrable_const (c := f (x (i+1))))
      (C.intervalIntegrable _ _) fun t ht => M (le_trans m ht.1) (le_trans m q) ht.2
    rw [intervalIntegral.integral_const,smul_eq_mul,D] at L U
    change 0 ≤ f (x i)/n-J i ∧ f (x i)/n-J i ≤ (f (x i)-f (x (i+1)))/n
    unfold J; rw [sub_div]
    simp only [one_div_mul_eq_div] at L U
    constructor <;> linarith
  rw [← S,Finset.sum_div,← Finset.sum_sub_distrib,abs_of_nonneg
    (Finset.sum_nonneg (fun i _ => (P i).1))]
  apply (Finset.sum_le_sum (fun i _ => (P i).2)).trans
  rw [← Finset.sum_div,Finset.sum_range_sub']
  norm_num [ordinate,k.ne']

-- 394:56-395:8 exercise PiRectangles | With 2048 panels the left and right sums differ by exactly 2/2048, by telescoping.
theorem exercise_6_3_9_h_1 :
    |(∑ i ∈ Finset.range 2048, ordinate 2048 i)/2048-π| < 1/1000 := by
  have Q := leftPiBound (by decide : 0 < 2048)
  push_cast at Q
  exact Q.trans_lt (by norm_num)

-- 394:56-395:8 exercise PiTrapezoids | Sixteen panels and two half-weights.
theorem exercise_6_3_9_h_2 :
    |((ordinate 16 0+ordinate 16 16)/2+(∑ i ∈ Finset.range 15, ordinate 16 (i+1)))/16-π| <
      1/1000 := by
  rw [abs_lt]
  norm_num [ordinate,Finset.sum_range_succ]
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]

-- 394:56-395:8 exercise PiSimpson | Four subintervals already suffice.
theorem exercise_6_3_9_h_3 :
    |(ordinate 4 0+4*ordinate 4 1+2*ordinate 4 2+4*ordinate 4 3+ordinate 4 4)/12-π| <
      1/1000 := by
  rw [abs_lt]
  norm_num [ordinate]
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]
abbrev FirstLegendreMoment := @exercise_6_3_8_b_obstruction
abbrev CardinalNodes := @p393_l24
abbrev ConstantInterpolant := @p393_l26_obstruction
abbrev NormalizedWeights := @exercise_6_3_9_a
abbrev MidpointPanel := @exercise_6_3_9_a_1
abbrev TrapezoidPanel := @exercise_6_3_9_a_2
abbrev SimpsonPanel := @exercise_6_3_9_a_3
abbrev LinearMidpoint := @exercise_6_3_9_c_1_obstruction
abbrev PanelDegrees := @exercise_6_3_9_d
abbrev PiIntegral := @p394_l56
abbrev PiRectangles := @exercise_6_3_9_h_1
abbrev PiTrapezoids := @exercise_6_3_9_h_2
abbrev PiSimpson := @exercise_6_3_9_h_3
end
end Zorich.MathematicalAnalysis1.Chapter06
