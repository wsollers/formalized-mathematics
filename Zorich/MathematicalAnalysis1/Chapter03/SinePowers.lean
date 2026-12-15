import Zorich.MathematicalAnalysis1.Chapter03.LimitProblems
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real

def powerDiff (r : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => x^r
  | k+1 => fun x => powerDiff r k (x+1)-powerDiff r k x

def derivativeFactor (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => r * derivativeFactor (r-1) k

lemma diffDeriv (r : ℝ) (k : ℕ) (x : ℝ) (h : 0 < x) :
    HasDerivAt (powerDiff r k) (r * powerDiff (r-1) k x) x := by
  induction k generalizing x with
  | zero => exact Real.hasDerivAt_rpow_const (.inl h.ne')
  | succ k ih =>
    simp only [powerDiff, mul_sub]
    exact (HasDerivAt.comp_add_const x 1 (ih (x+1) (by linarith))).sub (ih x h)

lemma diffValue (r : ℝ) (k : ℕ) (x : ℝ) (h : 0 < x) :
    ∃ z ≥ x, powerDiff r k x = derivativeFactor r k*z^(r-k) := by
  induction k generalizing x r with
  | zero => exact ⟨x,le_rfl,by simp [powerDiff,derivativeFactor]⟩
  | succ k ih =>
    obtain ⟨y,p,e⟩ := exists_hasDerivAt_eq_slope (powerDiff r k)
      (fun y => r * powerDiff (r-1) k y) (show x < x+1 by linarith)
      (fun y hy => (diffDeriv r k y (h.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => diffDeriv r k y (h.trans hy.1))
    obtain ⟨z,u,v⟩ := ih (r-1) y (h.trans p.1)
    refine ⟨z,p.1.le.trans u,?_⟩
    rw [show x+1-x=1 by ring,div_one,v] at e
    simp only [powerDiff]
    rw [← e,derivativeFactor,Nat.cast_succ,
      show r-((k:ℝ)+1) = r-1-k by ring,mul_assoc]

lemma diffPos (r : ℝ) (k : ℕ) (h : (k:ℝ) < r) : 0 < derivativeFactor r k := by
  induction k generalizing r with
  | zero => simp [derivativeFactor]
  | succ k ih =>
    rw [Nat.cast_succ] at h
    exact mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < r) (ih _ (by linarith))

lemma diffInteger (k : ℕ) : derivativeFactor k k = (k.factorial : ℝ) := by
  induction k with
  | zero => simp [derivativeFactor]
  | succ k ih => simp [derivativeFactor,ih,Nat.factorial_succ]

lemma sineDifference {u : ℕ → ℝ} (h : Tendsto (fun n => sin (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => sin (u (n+1)-u n)) atTop (𝓝 0) := by
  have t := ((h.comp (tendsto_add_atTop_nat 1)).abs.add h.abs)
  simp only [abs_zero,zero_add,Function.comp_def] at t
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => dist_nonneg) (fun i => ?_)
  rw [Real.dist_eq,sub_zero,sin_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

lemma sineDiffZero (r : ℝ) (h : Tendsto (fun n => sin ((rank n)^r)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => sin (powerDiff r k (rank n))) atTop (𝓝 0) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact (sineDifference ih).congr fun n => by simp [powerDiff,rank,add_assoc]

lemma slowCrossing {u : ℕ → ℝ} (t : Tendsto u atTop atTop)
    (d : Tendsto (fun i => u (i+1)-u i) atTop (𝓝 0)) :
    ¬Tendsto (fun i => sin (u i)) atTop (𝓝 0) := by
  intro s
  obtain ⟨N,k⟩ := eventually_atTop.mp ((d.eventually (eventually_lt_nhds
    (by norm_num : (0:ℝ) < 1/3))).and (s.eventually (eventually_lt_nhds
      (by norm_num : (0:ℝ) < 1/3))))
  obtain ⟨m,q⟩ := exists_nat_gt ((u N-π/2)/(2*π))
  let y := π/2+m*(2*π)
  have b : u N < y := by
    unfold y
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*π)).mp q]
  have j : ∃ n, N ≤ n ∧ y ≤ u n :=
    ((eventually_ge_atTop N).and (t.eventually (eventually_ge_atTop y))).exists
  obtain ⟨l,w⟩ := Nat.find_spec j
  have z : N < Nat.find j := l.lt_of_ne (fun e => b.not_ge (e.symm ▸ w))
  let i := Nat.find j - 1
  have r : i+1 = Nat.find j := by unfold i; omega
  have v : N ≤ i := by omega
  have a : u i < y := lt_of_not_ge (fun e =>
    Nat.find_min j (show i < Nat.find j by omega) ⟨v,e⟩)
  rw [← r] at w
  have f := abs_sin_sub_sin_le (u (i+1)) y
  rw [abs_of_nonneg (sub_nonneg.mpr w),show sin y = 1 by
    rw [show y = π/2+m*(2*π) from rfl,sin_add_nat_mul_two_pi,sin_pi_div_two]] at f
  linarith [(abs_le.mp f).1,(k i v).1,(k (i+1) (by omega)).2]

-- 167:67-70 claim GrowingSinePowers | Take floor r forward differences; an integer power gives a factorial, otherwise the phase crosses peaks with vanishing steps.
theorem exercise_3_2_5_b_negative {p : ℝ} (h : p < 0) :
    ¬conv (fun n => sin (1/(rank n)^p)) := by
  intro c
  let r := -p
  let k := ⌊r⌋₊
  have j : (k:ℝ) ≤ r := Nat.floor_le (neg_pos.mpr h).le
  have w : r < (k:ℝ)+1 := Nat.lt_floor_add_one r
  have t : Tendsto (fun n => sin ((rank n)^r)) atTop (𝓝 0) :=
    (corollary_3_1_7 c).congr fun n => by rw [show r = -p from rfl,Real.rpow_neg (rank_pos n).le,one_div]
  have s := sineDiffZero r t k
  obtain l|l := j.eq_or_lt
  · have e (n) : powerDiff r k (rank n) = (k.factorial : ℝ) := by
      obtain ⟨z,_,u⟩ := diffValue r k (rank n) (rank_pos n)
      rw [u,← l,sub_self,rpow_zero,mul_one,diffInteger]
    have q : sin (k.factorial : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (show Tendsto (fun _ : ℕ => sin (k.factorial:ℝ)) atTop
        (𝓝 0) by simpa only [e] using s)
    obtain ⟨m,a⟩ := Real.sin_eq_zero_iff.mp q
    have m0 : m ≠ 0 := by
      intro b; rw [b,Int.cast_zero,zero_mul] at a
      exact (show 0 < (k.factorial:ℝ) by positivity).ne a
    exact (irrational_pi.intCast_mul m0).ne_nat _ a
  have step (i : ℕ) : ∃ z : ℕ → ℝ, Tendsto z atTop atTop ∧
      ∀ n, powerDiff r i (rank n) = derivativeFactor r i*(z n)^(r-i) := by
    choose z a b using fun n => diffValue r i (rank n) (rank_pos n)
    exact ⟨z,tendsto_atTop_mono a rankTop,b⟩
  obtain ⟨z,g,e⟩ := step k
  obtain ⟨y,b,f⟩ := step (k+1)
  refine slowCrossing ?_ ?_ s
  · exact (((tendsto_rpow_atTop (sub_pos.mpr l)).comp g).const_mul_atTop (diffPos r k l)).congr
      fun n => (e n).symm
  have u := ((tendsto_rpow_neg_atTop (sub_pos.mpr w)).comp b).const_mul (derivativeFactor r (k+1))
  rw [mul_zero] at u
  apply u.congr
  intro n
  have v := f n
  simp only [powerDiff,Nat.cast_succ] at v
  rw [show rank (n+1) = rank n+1 by simp [rank,add_assoc],v,neg_sub]
  rfl

-- 167:67-70 exercise SinePowerClassification | The stated threshold holds for every real exponent, not only positive exponents.
theorem exercise_3_2_5_b (p : ℝ) : conv (fun n => sin (1/(rank n)^p)) ↔ 1 < p := by
  rcases lt_trichotomy p 0 with h|h|h
  · exact iff_of_false (exercise_3_2_5_b_negative h) (by linarith)
  · subst p; exact iff_of_false (by simpa only [rpow_zero, div_one] using exercise_3_2_5_b_zero) (by norm_num)
  exact exercise_3_2_5_b_positive h

abbrev GrowingSinePowers := @exercise_3_2_5_b_negative
abbrev SinePowerClassification := @exercise_3_2_5_b

end
end Zorich.MathematicalAnalysis1.Chapter03
