import Trench.IntroductionToRealAnalysis.Chapter02.FourthOrder
import Trench.IntroductionToRealAnalysis.Chapter02.Differences
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! §2.5. Error bounds and the role of endpoint values in a stencil. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Real Filter Topology
variable {x h M : ℝ} {f : ℝ → ℝ}

-- @120:22-34 BoundForLiteralReciprocalApproximation
theorem exercise_2_5_16_c (p : π/4 < x) (q : x < 5*π/16) :
    |cos x-1/(√2*(1-(x-π/4)))| ≤ 2*(x-π/4) ∧ 2*(x-π/4) < π/8 := by
  let d := x-π/4
  have u : 0 < d := sub_pos.mpr p
  have v : 3/4 < 1-d := by unfold d; linarith [pi_lt_four]
  have z : 4/3 ≤ √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have r : 1 ≤ √2*(1-d) := by
    calc
      (1:ℝ) = 4/3*(3/4) := by norm_num
      _ ≤ √2*(1-d) := mul_le_mul z v.le (by norm_num) (sqrt_nonneg _)
  have t : 0 < 1-d := by linarith
  have e : 1/(√2*(1-d))-cos (π/4) = d/(√2*(1-d)) := by
    have coef : √2/2 = 1/√2 := by field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [cos_pi_div_four,coef]
    field_simp; ring
  refine ⟨?_,by linarith⟩
  change |cos x-1/(√2*(1-d))| ≤ 2*d
  calc
    _ ≤ |cos x-cos (π/4)| + |cos (π/4)-1/(√2*(1-d))| := abs_sub_le ..
    _ ≤ d+d := by
      apply add_le_add
      · exact (abs_cos_sub_cos_le ..).trans_eq (abs_of_pos u)
      · rw [abs_sub_comm,e,abs_of_pos (by positivity : 0 < d/(√2*(1-d)))]
        exact div_le_self u.le r
    _ = _ := by ring

-- @563:49-53 ReciprocalIsNotTheCosineTangent
theorem answer_2_5_16_c_counterexample :
    ∃ x : ℝ, π/4 < x ∧ x < 5*π/16 ∧ π^2/(512*√2) < |cos x-1/(√2*(1-(x-π/4)))| := by
  let x := π/4+1/8
  have p : π/4 < x := by unfold x; linarith
  have q : x < 5*π/16 := by unfold x; linarith [pi_gt_three]
  have c := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/4)
    (show x ≤ π by linarith [pi_pos]) p.le
  rw [cos_pi_div_four] at c
  refine ⟨x,p,q,lt_of_lt_of_le ?_ (neg_le_abs _)⟩
  rw [show 1-(x-π/4) = 7/8 by unfold x; ring]
  have u := mul_le_mul_of_nonneg_right c (sqrt_nonneg 2)
  have v := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have z : 0 < √2 := by positivity
  field_simp
  nlinarith [pi_lt_four,pi_gt_three]

-- @120:22-34 BoundForCosineTangent
theorem exercise_2_5_16_c_linear (p : π/4 < x) (q : x < 5*π/16) :
    |cos x-1/√2*(1-(x-π/4))| ≤ π^2/(512*√2) := by
  obtain ⟨y,m,e⟩ := theorem_2_5_4 (n := 1) (f := cos) p.ne
    (fun y _ => orderDown (cosFour y).1 (by decide))
  rw [uIoo_of_lt p] at m
  have yπ : y ≤ π/2 := by linarith [m.2,pi_pos]
  have c := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/4)
    (show y ≤ π by linarith [pi_pos]) m.1.le
  have l := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [m.1,pi_pos]) yπ
  have r : √2/2 = 1/√2 := by field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [cos_pi_div_four,r] at c
  rw [expansionStep,(cosFour y).2.2.2.1] at e
  norm_num [p108_l19,jet,Real.deriv_cos,cos_pi_div_four,sin_pi_div_four,r,Nat.factorial] at e
  have t : cos x-1/√2*(1-(x-π/4)) = -(cos y*(x-π/4)^2/2) := by rw [one_div]; linarith
  rw [t,abs_neg,abs_of_nonneg (by positivity : 0 ≤ cos y*(x-π/4)^2/2)]
  calc
    _ ≤ (1/√2)*(π/16)^2/2 := by
      have : 0 ≤ x-π/4 := by linarith
      gcongr <;> linarith
    _ = _ := by ring

-- @120:35-42 LogarithmCubicError
theorem exercise_2_5_16_d (p : |x-1| < 1/64) :
    |log x-((x-1)-(x-1)^2/2+(x-1)^3/3)| ≤ 1/(4*63^4) := by
  obtain ⟨l,r⟩ := abs_lt.mp p
  by_cases w : 1 = x
  · subst x; norm_num
  have s (y : ℝ) (m : y ∈ uIcc 1 x) : 63/64 < y := by
    have := (lt_min (by norm_num : (63:ℝ)/64 < 1) (by linarith : 63/64 < x))
    exact this.trans_le m.1
  obtain ⟨y,m,e⟩ := theorem_2_5_4 (n := 3) (f := log) w
    (fun y h => logPoint _ (by linarith [s y h]))
  have hy := s y (uIoo_subset_uIcc_self m)
  have z : 0 < y := by linarith
  rw [(example_2_5_2 _).2,(logTower 3 z).1] at e
  norm_num [logPrefix,Finset.sum_range_succ,Nat.factorial] at e
  have t : log x-((x-1)-(x-1)^2/2+(x-1)^3/3) = -((x-1)^4/(4*y^4)) := by
    field_simp at e ⊢; linarith
  rw [t,abs_neg,abs_div,abs_pow,abs_of_pos (by positivity : 0 < 4*y^4)]
  calc
    _ ≤ (1/64:ℝ)^4/(4*(63/64)^4) := by gcongr
    _ = _ := by norm_num

-- @121:14-22 FreeEndpointInvalidatesBothCentralEstimates
theorem exercise_2_5_20_counterexample (A : ℝ) :
    ∃ f : ℝ → ℝ, (∀ y ∈ Ioo (-1:ℝ) 1, p082_l40 4 f y ∧
      iteratedDeriv 3 f y = 0 ∧ iteratedDeriv 4 f y = 0) ∧
      f 1 - 2*f 0 + f (-1) - iteratedDeriv 2 f 0 = A := by
  let g := fun y : ℝ => if y = 1 then A else 0
  have q (y : ℝ) (h : y < 1) : g =ᶠ[𝓝 y] (fun _ => (0:ℝ)) :=
    eventuallyEq_of_mem (Iio_mem_nhds h) fun _ hy => if_neg (ne_of_lt hy)
  have v (y : ℝ) (h : y < 1) : Four g y 0 0 0 0 0 := by
    apply Four.transport _ (q y h)
    exact Four.ofTower (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (Eventually.of_forall fun _ => ⟨hasDerivAt_const ..,hasDerivAt_const ..,
        hasDerivAt_const ..,hasDerivAt_const ..⟩)
  refine ⟨g,fun y hy => ⟨(v y hy.2).1,(v y hy.2).2.2.2.2⟩,?_⟩
  rw [(v 0 zero_lt_one).2.2.2.1]; norm_num [g]

-- @121:21-22 CentralDifferenceQuarticBound
theorem exercise_2_5_20_b_corrected (p : 0 < h) (d : ∀ y ∈ Ioo (x-h) (x+h), p082_l40 4 f y)
    (u : ContinuousOn f (Icc (x-h) (x+h)))
    (m : ∀ y ∈ Ioo (x-h) (x+h), |iteratedDeriv 4 f y| ≤ M) :
    |(f (x+h)-2*f x+f (x-h))/h^2-iteratedDeriv 2 f x| ≤ M*h^2/12 := by
  have step (b : ℝ) (ne : x ≠ b) (hb : b ∈ Icc (x-h) (x+h)) :
      ∃ v : ℝ, |v| ≤ M ∧ f b = f x+deriv f x*(b-x)+
        iteratedDeriv 2 f x*(b-x)^2/2 + iteratedDeriv 3 f x*(b-x)^3/6 + v*(b-x)^4/24 := by
    have hx : x ∈ Ioo (x-h) (x+h) := by constructor <;> linarith
    have t (y) (hy : y ∈ Ioo (x-h) (x+h)) (k : ℕ) (hk : k ≤ 3) :
        DifferentiableAt ℝ (iteratedDeriv k f) y :=
      (orderDown (d y hy) (Nat.succ_le_succ hk)).2
    have sub := uIoo_subset_Ioo (Ioo_subset_Icc_self hx) hb
    obtain ⟨z,hz,e⟩ := theorem_2_5_5 (n := 3) (F := fun k => iteratedDeriv k f) ne
      (by rw [iteratedDeriv_zero]; exact u.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hx) hb))
      (fun k hk => (t x hx k hk).continuousAt.continuousWithinAt)
      (fun k hk y hy => by rw [iteratedDeriv_succ]; exact (t y (sub hy) k hk).hasDerivAt)
    refine ⟨_,m z (sub hz),?_⟩
    norm_num [partialJet,p107_l35,Finset.sum_range_succ,Nat.factorial] at e
    linarith
  obtain ⟨v,hv,e⟩ := step (x+h) (by linarith) (right_mem_Icc.mpr (by linarith))
  obtain ⟨w,hw,t⟩ := step (x-h) (by linarith) (left_mem_Icc.mpr (by linarith))
  have eq : (f (x+h)-2*f x+f (x-h))/h^2-iteratedDeriv 2 f x = (v+w)/24*h^2 := by
    rw [e,t]; field_simp; ring
  rw [eq,abs_mul,abs_of_nonneg (sq_nonneg h)]
  rw [abs_le] at hv hw
  exact (mul_le_mul_of_nonneg_right (show |(v+w)/24| ≤ M/12 by
    rw [abs_le]; constructor <;> linarith) (sq_nonneg h)).trans_eq (by ring)

theorem stencilDeriv (n : ℕ) (p : 0 < h)
    (d : ∀ y ∈ Icc x (x+n*h), DifferentiableAt ℝ f y) :
    HasDerivAt (p120_l59 h n f) (p120_l59 h n (deriv f) x) x := by
  induction n generalizing x with
  | zero => exact (d x (by simp)).hasDerivAt
  | succ n ih =>
    push_cast at d
    have l := ih (x := x) (fun y hy => d y ⟨hy.1,by linarith [hy.2]⟩)
    have r := ih (x := x+h) (fun y hy => d y ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    unfold p120_l59 at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simpa only [mul_one,Function.comp_def,fwdDiff] using!
      (r.comp x ((hasDerivAt_id' x).add_const h)).fun_sub l

theorem stencilMean (n : ℕ) (p : 0 < h)
    (d : ∀ y ∈ Icc x (x+n*h), p082_l40 n f y) :
    ∃ y ∈ Icc x (x+n*h), p120_l59 h n f x/h^n = iteratedDeriv n f y := by
  induction n generalizing x f with
  | zero => exact ⟨x,by simp,by simp [p120_l59]⟩
  | succ n ih =>
    push_cast at d ⊢
    have u (y : ℝ) (hy : y ∈ Icc x (x+h)) :=
      stencilDeriv (f := f) (x := y) n p (fun t ht =>
        pointFirst (d t ⟨hy.1.trans ht.1,by linarith [hy.2,ht.2]⟩))
    obtain ⟨y,hy,w⟩ := theorem_2_3_11 (F := p120_l59 h n (deriv f))
      (show x < x+h by linarith) (fun _ h => (u _ h).continuousAt.continuousWithinAt)
      (fun _ h => u _ (Ioo_subset_Icc_self h))
    rw [add_sub_cancel_left] at w
    have s : Icc y (y+n*h) ⊆ Icc x (x+((n:ℝ)+1)*h) := fun t ht =>
      ⟨hy.1.le.trans ht.1,by linarith [ht.2,hy.2]⟩
    obtain ⟨z,hz,v⟩ := ih (x := y) (f := deriv f) (fun t ht => pointShift (d t (s ht)))
    refine ⟨z,s hz,?_⟩
    rw [iteratedDeriv_succ',← v,w,pow_succ]
    unfold p120_l59; rw [Function.iterate_succ_apply',fwdDiff]; field_simp

-- @121:36-48 ArbitraryOrderForwardError
theorem exercise_2_5_22 (n : ℕ) (p : 0 < h)
    (d : ∀ y ∈ Icc x (x+n*h), p082_l40 (n+1) f y)
    (m : ∀ y ∈ Ioo x (x+n*h), |iteratedDeriv (n+1) f y| ≤ M) :
    |p120_l59 h n f x/h^n-iteratedDeriv n f x| ≤ n*M*h := by
  obtain ⟨y,t,w⟩ := stencilMean n p (f := f) (x := x) (fun z hz => (d z hz).1.self_of_nhds)
  rw [w]
  rcases t.1.eq_or_lt with e|e
  · subst y
    rw [sub_self,abs_zero]
    by_cases q : n = 0
    · simp [q]
    have v : x < x+n*h := lt_add_of_pos_right x (by positivity)
    obtain ⟨z,hz⟩ := exists_between v
    have := (abs_nonneg _).trans (m z hz)
    positivity
  have u (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt (iteratedDeriv n f)
      (iteratedDeriv (n+1) f z) z := by
    rw [iteratedDeriv_succ]; exact (d z ⟨hz.1,hz.2.trans t.2⟩).2.hasDerivAt
  obtain ⟨z,hz,r⟩ := theorem_2_3_11 (F := iteratedDeriv (n+1) f) e
    (fun _ h => (u _ h).continuousAt.continuousWithinAt) (fun _ h => u _ (Ioo_subset_Icc_self h))
  have l := m z ⟨hz.1,hz.2.trans_le t.2⟩
  rw [← (eq_div_iff (sub_ne_zero.mpr e.ne')).mp r,abs_mul,abs_of_pos (sub_pos.mpr e)]
  exact (mul_le_mul l (show y-x ≤ n*h by linarith [t.2]) (sub_nonneg.mpr e.le)
    ((abs_nonneg _).trans l)).trans_eq (by ring)

abbrev BoundForLiteralReciprocalApproximation := @exercise_2_5_16_c
abbrev ReciprocalIsNotTheCosineTangent := @answer_2_5_16_c_counterexample
abbrev BoundForCosineTangent := @exercise_2_5_16_c_linear
abbrev LogarithmCubicError := @exercise_2_5_16_d
abbrev FreeEndpointInvalidatesBothCentralEstimates := @exercise_2_5_20_counterexample
abbrev CentralDifferenceQuarticBound := @exercise_2_5_20_b_corrected
abbrev ArbitraryOrderForwardError := @exercise_2_5_22

end
end Trench.IntroductionToRealAnalysis.Chapter02
