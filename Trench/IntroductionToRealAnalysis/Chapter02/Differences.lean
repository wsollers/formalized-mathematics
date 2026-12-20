import Trench.IntroductionToRealAnalysis.Chapter02.EndpointTaylor
import Mathlib.Algebra.Group.ForwardDiff

/-! §2.5. Difference stencils and quantitative error estimates. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology
variable {f : ℝ → ℝ} {x h M : ℝ}

-- @120:59-64 FiniteDifferenceOperator
abbrev p120_l59 (h : ℝ) (n : ℕ) (f : ℝ → ℝ) := (fwdDiff h)^[n] f

-- @113:37-45 TwoForwardStencils
theorem p113_l37 (h x : ℝ) (f : ℝ → ℝ) :
    p120_l59 h 1 f x = f (x+h)-f x ∧
    p120_l59 h 2 f x = f (x+2*h)-2*f (x+h)+f x := by
  refine ⟨rfl,?_⟩
  change f (x+h+h)-f (x+h)-(f (x+h)-f x) = _
  rw [show x+h+h = x+2*h by ring]; ring

-- @120:65-67 FiniteDifferencesAreLinear
theorem exercise_2_5_18_a {ι : Type*} (s : Finset ι) (a : ι → ℝ) (F : ι → ℝ → ℝ)
    (n : ℕ) (h : ℝ) :
    p120_l59 h n (∑ i ∈ s, a i • F i) = ∑ i ∈ s, a i • p120_l59 h n (F i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold p120_l59 at *
    simp only [Function.iterate_succ_apply',ih,fwdDiff_finsetSum,fwdDiff_const_smul]

-- @120:68-80 SignedBinomialStencil
theorem exercise_2_5_18_b (h x : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    p120_l59 h n f x =
      ∑ k ∈ Finset.range (n+1), (-1:ℝ)^(n-k)*(n.choose k:ℝ)*f (x+k*h) := by
  induction n generalizing x with
  | zero => simp [p120_l59]
  | succ n ih =>
    let row := fun (m : ℕ) (y : ℝ) (k : ℕ) => (-1:ℝ)^(m-k)*(m.choose k:ℝ)*f (y+k*h)
    have mid : (∑ k ∈ Finset.range n, row n (x+h) k) -
        (∑ k ∈ Finset.range n, row n x (k+1)) =
        ∑ k ∈ Finset.range n, row (n+1) x (k+1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have u := Finset.mem_range.mp hk
      unfold row
      rw [Nat.choose_succ_succ,Nat.add_sub_add_right,show n-k = n-(k+1)+1 by omega,
        pow_succ,show x+h+k*h = x+((↑(k+1:ℕ):ℝ))*h by push_cast; ring]
      push_cast; ring
    rw [show p120_l59 h (n+1) f x = p120_l59 h n f (x+h)-p120_l59 h n f x by
      simp only [p120_l59,Function.iterate_succ_apply',fwdDiff],ih,ih]
    change (∑ k ∈ Finset.range (n+1), row n (x+h) k) -
      (∑ k ∈ Finset.range (n+1), row n x k) = ∑ k ∈ Finset.range (n+2), row (n+1) x k
    rw [Finset.sum_range_succ (row n (x+h)),Finset.sum_range_succ' (row n x),
      Finset.sum_range_succ' (row (n+1) x),Finset.sum_range_succ (fun k => row (n+1) x (k+1))]
    have lo : row (n+1) x 0 = -row n x 0 := by simp [row,pow_succ]
    have hi : row (n+1) x (n+1) = row n (x+h) n := by
      simp [row,add_mul,add_assoc,add_comm,add_left_comm]
    rw [lo,hi]; linarith

-- @121:3-13 DifferenceOfShiftedMonomial
theorem exercise_2_5_19_corrected (x a : ℝ) (p : 0 < h) (m n : ℕ) (u : m ≤ n) :
    p120_l59 h n (fun t => (t-a)^m) x = if m = n then (n.factorial:ℝ)*h^n else 0 := by
  have scale (n : ℕ) (x : ℝ) :
      p120_l59 h n (fun t => (t-a)^m) x =
      p120_l59 1 n (fun t => t^m) ((x-a)/h)*h^m := by
    induction n generalizing x with
    | zero =>
      change (x-a)^m = ((x-a)/h)^m*h^m
      rw [← mul_pow,div_mul_cancel₀ _ p.ne']
    | succ n ih =>
      unfold p120_l59 at *
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',fwdDiff,fwdDiff,
        ih,ih,show (x+h-a)/h = (x-a)/h+1 by field_simp; ring]
      ring
  rw [scale]
  unfold p120_l59
  rcases u.eq_or_lt with e|e
  · subst m; rw [if_pos rfl,fwdDiff_iter_eq_factorial]; simp
  · rw [if_neg e.ne,fwdDiff_iter_pow_eq_zero_of_lt e]; simp

-- @121:3-13 CollisionAtEqualDegrees
theorem exercise_2_5_19_counterexample :
    p120_l59 1 1 (fun t => (t-0)^1) 0 ≠ 0 := by
  rw [exercise_2_5_19_corrected _ _ zero_lt_one _ _ le_rfl]; norm_num

def OnStep (n : ℕ) (f : ℝ → ℝ) (x h : ℝ) :=
  ∀ y ∈ uIcc x (x+h), p082_l40 n f y

theorem secondOrder (p : h ≠ 0) (d : OnStep 2 f x h) :
    ∃ z ∈ uIoo x (x+h),
      f (x+h) = f x+deriv f x*h+iteratedDeriv 2 f z*h^2/2 := by
  obtain ⟨z,m,e⟩ := theorem_2_5_4 (n := 1) (a := x) (b := x+h) (by intro e; apply p; linarith) d
  refine ⟨z,m,?_⟩
  rw [expansionStep] at e
  norm_num [p108_l19,jet,Nat.factorial] at e
  linarith

theorem thirdOrder (p : h ≠ 0) (d : OnStep 3 f x h) :
    ∃ z ∈ uIoo x (x+h), f (x+h) = f x+deriv f x*h+
      iteratedDeriv 2 f x*h^2/2 + iteratedDeriv 3 f z*h^3/6 := by
  obtain ⟨z,m,e⟩ := theorem_2_5_4 (n := 2) (a := x) (b := x+h) (by intro e; apply p; linarith) d
  refine ⟨z,m,?_⟩
  rw [expansionStep,expansionStep] at e
  norm_num [p108_l19,jet,Nat.factorial] at e
  linarith

-- @114:3-35 FirstForwardError
theorem example_2_5_7_first (p : 0 < h) (d : OnStep 2 f x h)
    (m : ∀ y ∈ Ioo x (x+h), |iteratedDeriv 2 f y| ≤ M) :
    |p120_l59 h 1 f x/h - deriv f x| ≤ M*h/2 := by
  obtain ⟨z,hz,v⟩ := secondOrder p.ne' d
  rw [uIoo_of_lt (by linarith)] at hz
  rw [(p113_l37 ..).1,v,show (f x+deriv f x*h+iteratedDeriv 2 f z*h^2/2-f x)/h-
    deriv f x = iteratedDeriv 2 f z*h/2 by field_simp; ring,
    abs_div,abs_mul,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (m z hz) p.le) (by norm_num)

theorem pairForward (p : 0 < h) (d : OnStep 3 f x (2*h))
    (m : ∀ y ∈ Ioo x (x+2*h), |iteratedDeriv 3 f y| ≤ M) :
    ∃ u v : ℝ, |u| ≤ M ∧ |v| ≤ M ∧
      f (x+h) = f x+deriv f x*h+iteratedDeriv 2 f x*h^2/2+u*h^3/6 ∧
      f (x+2*h) = f x+deriv f x*(2*h)+iteratedDeriv 2 f x*(2*h)^2/2+v*(2*h)^3/6 := by
  have l : x < x+h := by linarith
  have r : x+h < x+2*h := by linarith
  have s := l.trans r
  have t : OnStep 3 f x h := fun y hy =>
    d y (uIcc_subset_uIcc_left (mem_uIcc_of_le l.le r.le) hy)
  obtain ⟨y,hy,w⟩ := thirdOrder p.ne' t
  obtain ⟨z,hz,e⟩ := thirdOrder (by positivity : 2*h ≠ 0) d
  rw [uIoo_of_lt l] at hy
  rw [uIoo_of_lt s] at hz
  exact ⟨_,_,m y ⟨hy.1,hy.2.trans r⟩,m z hz,w,e⟩

-- @114:36-71 SecondForwardError
theorem example_2_5_7_second (p : 0 < h) (d : OnStep 3 f x (2*h))
    (m : ∀ y ∈ Ioo x (x+2*h), |iteratedDeriv 3 f y| ≤ M) :
    |p120_l59 h 2 f x/h^2-iteratedDeriv 2 f x| ≤ 5*M*h/3 := by
  obtain ⟨u,v,a,b,w,e⟩ := pairForward p d m
  have eq : p120_l59 h 2 f x/h^2-iteratedDeriv 2 f x = ((4*v-u)/3)*h := by
    rw [(p113_l37 ..).2,w,e]; field_simp; ring
  rw [eq,abs_mul,abs_of_pos p]
  rw [abs_le] at a b
  exact (mul_le_mul_of_nonneg_right (show |(4*v-u)/3| ≤ 5*M/3 by
    rw [abs_le]; constructor <;> linarith) p.le).trans_eq (by ring)

-- @121:23-35 CorrectedForwardSlope
theorem exercise_2_5_21_corrected (p : 0 < h) (d : OnStep 3 f x (2*h))
    (m : ∀ y ∈ Ioo x (x+2*h), |iteratedDeriv 3 f y| ≤ M) :
    |p120_l59 h 1 f x/h + (-h/2)*p120_l59 h 2 f x/h^2-deriv f x| ≤ M*h^2 := by
  obtain ⟨u,v,a,b,w,e⟩ := pairForward p d m
  have eq : p120_l59 h 1 f x/h + (-h/2)*p120_l59 h 2 f x/h^2-deriv f x =
      ((u-2*v)/3)*h^2 := by
    rw [(p113_l37 ..).1,(p113_l37 ..).2,w,e]; field_simp; ring
  rw [eq,abs_mul,abs_of_nonneg (sq_nonneg h)]
  rw [abs_le] at a b
  exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) (sq_nonneg h)

-- @121:19-20 CentralDifferenceCubicBound
theorem exercise_2_5_20_a_corrected (p : 0 < h) (d : ∀ y ∈ Ioo (x-h) (x+h), p082_l40 3 f y)
    (u : ContinuousOn f (Icc (x-h) (x+h)))
    (m : ∀ y ∈ Ioo (x-h) (x+h), |iteratedDeriv 3 f y| ≤ M) :
    |(f (x+h)-2*f x+f (x-h))/h^2-iteratedDeriv 2 f x| ≤ M*h/3 := by
  have step (b : ℝ) (ne : x ≠ b) (hb : b ∈ Icc (x-h) (x+h)) :
      ∃ v : ℝ, |v| ≤ M ∧ f b = f x+deriv f x*(b-x)+
        iteratedDeriv 2 f x*(b-x)^2/2 + v*(b-x)^3/6 := by
    have hx : x ∈ Ioo (x-h) (x+h) := by constructor <;> linarith
    have t (y) (hy : y ∈ Ioo (x-h) (x+h)) (k : ℕ) (hk : k ≤ 2) :
        DifferentiableAt ℝ (iteratedDeriv k f) y := by
      have z := d y hy
      interval_cases k
      · simpa using pointFirst z
      · exact z.1.self_of_nhds.2
      · exact z.2
    have sub := uIoo_subset_Ioo (Ioo_subset_Icc_self hx) hb
    obtain ⟨z,hz,e⟩ := theorem_2_5_5 (n := 2) (F := fun k => iteratedDeriv k f) ne
      (by rw [iteratedDeriv_zero]; exact u.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hx) hb))
      (fun k hk => (t x hx k hk).continuousAt.continuousWithinAt)
      (fun k hk y hy => by rw [iteratedDeriv_succ]; exact (t y (sub hy) k hk).hasDerivAt)
    refine ⟨_,m z (sub hz),?_⟩
    norm_num [partialJet,p107_l35,Finset.sum_range_succ,Nat.factorial] at e
    linarith
  obtain ⟨v,hv,e⟩ := step (x+h) (by linarith) (right_mem_Icc.mpr (by linarith))
  obtain ⟨w,hw,t⟩ := step (x-h) (by linarith) (left_mem_Icc.mpr (by linarith))
  have eq : (f (x+h)-2*f x+f (x-h))/h^2-iteratedDeriv 2 f x = (v-w)/6*h := by
    rw [e,t]; field_simp; ring
  rw [eq,abs_mul,abs_of_pos p]
  rw [abs_le] at hv hw
  exact (mul_le_mul_of_nonneg_right (show |(v-w)/6| ≤ M/3 by
    rw [abs_le]; constructor <;> linarith) p.le).trans_eq (by ring)

abbrev FiniteDifferenceOperator := @p120_l59
abbrev TwoForwardStencils := @p113_l37
abbrev FiniteDifferencesAreLinear := @exercise_2_5_18_a
abbrev SignedBinomialStencil := @exercise_2_5_18_b
abbrev DifferenceOfShiftedMonomial := @exercise_2_5_19_corrected
abbrev CollisionAtEqualDegrees := @exercise_2_5_19_counterexample
abbrev FirstForwardError := @example_2_5_7_first
abbrev SecondForwardError := @example_2_5_7_second
abbrev CorrectedForwardSlope := @exercise_2_5_21_corrected
abbrev CentralDifferenceCubicBound := @exercise_2_5_20_a_corrected

end
end Trench.IntroductionToRealAnalysis.Chapter02
