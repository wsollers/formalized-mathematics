import Bridger.RealAnalysisConstructive.Chapter08.Recovery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Set Filter Real Topology Finset Chapter05

def Full (f : ℝ → ℝ) :=
  (∀ x, Summable (fun n => |realMode f x n|)) ∧
  TendstoUniformlyOn (fun N x => ∑ n ∈ range N, realMode f x n)
    (fun x => ∑' n, realMode f x n) atTop univ ∧
  (∀ x ∈ D, HasSum (realMode f x) (f x))

set_option maxHeartbeats 1000000 in
lemma decayFull {f : ℝ → ℝ} (c : Continuous f) (e : f (-π) = f π) {K : ℝ}
    (h : ∀ n : ℕ, 0 < n → (|A f n|+|B f n|)*(n:ℝ)^2 ≤ K) : Full f := by
  let u (n : ℕ) := if n = 0 then |A f 0/2| else K*(1/(n:ℝ)^2)
  have s : Summable u := by
    apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left K).congr_atTop
    filter_upwards [eventually_gt_atTop 0] with n i
    simp [u,i.ne']
  have b (n : ℕ) (x : ℝ) : ‖realMode f x n‖ ≤ u n := by
    rw [Real.norm_eq_abs]
    cases n with
    | zero => simp [realMode,u]
    | succ k =>
      unfold u
      rw [realMode,term,if_neg (Nat.succ_ne_zero _),← mul_div_assoc,mul_one]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))).trans
          ((le_div_iff₀ (by positivity)).mpr (h _ (Nat.succ_pos k)))
  have w (x : ℝ) : Summable fun n => |realMode f x n| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => b n x) s
  exact ⟨w,tendstoUniformlyOn_tsum_nat s (fun n x _ => b n x),
    fun x i => realRecovery c.continuousOn e i (w x).of_norm⟩

theorem exercise_8_3_5_a : Full (fun x => 3+2*sin (5*x)-5*cos x) := by
  apply decayFull (by fun_prop) (by simp [mul_neg,show 5*π = (5:ℕ)*π by norm_num,sin_nat_mul_pi])
    (K := 50)
  intro n p
  rw [(exercise_8_0_3_a n).1,(exercise_8_0_3_a n).2]
  split_ifs <;> first | omega | subst_vars; norm_num
theorem exercise_8_3_5_b : Full (fun x => cos (x/2)) := by
  apply decayFull (by fun_prop) (by simp [neg_div]) (K := 4)
  intro n p
  have q : (1:ℝ) ≤ n := by exact_mod_cast p
  have r : 0 < 4*(n:ℝ)^2-1 := by nlinarith
  rw [(exercise_8_0_3_b n).1,(exercise_8_0_3_b n).2,abs_div,abs_mul,abs_pow,abs_neg,abs_one,
    abs_mul,abs_of_pos pi_pos,abs_of_neg (by linarith : 1-4*(n:ℝ)^2 < 0)]
  norm_num
  rw [div_mul_eq_mul_div,div_le_iff₀ (by nlinarith [pi_pos,mul_pos pi_pos r])]
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le r.le]
theorem exercise_8_3_5_c : Full (fun x => sin x^2) := by
  apply decayFull (by fun_prop) (by simp) (K := 2)
  intro n p; rw [(exercise_8_0_3_c n).1,(exercise_8_0_3_c n).2]
  split_ifs <;> first | omega | subst_vars; norm_num

lemma alternationBound (n : ℕ) : |(-1:ℝ)^n-1| ≤ 2 := by
  simpa [← two_mul (1:ℝ)] using (abs_sub _ _ : |(-1:ℝ)^n-1| ≤ |(-1:ℝ)^n|+|1|)
theorem exercise_8_3_5_e : Full abs := by
  apply decayFull continuous_abs (abs_neg _) (K := 4/π)
  intro n p
  rw [(exercise_8_0_3_e n).1,(exercise_8_0_3_e n).2,if_neg p.ne',abs_div,abs_mul,
    abs_of_pos (by positivity : 0 < π*(n:ℝ)^2)]
  norm_num
  field_simp; linarith [alternationBound n]
theorem exercise_8_3_5_f : Full (fun x => π-|x|) := by
  apply decayFull (by fun_prop) (by simp) (K := 4/π)
  intro n p
  rw [(exercise_8_0_3_f n).1,(exercise_8_0_3_f n).2,if_neg p.ne',abs_div,abs_mul,abs_sub_comm,
    abs_of_pos (by positivity : 0 < π*(n:ℝ)^2)]
  norm_num
  field_simp; linarith [alternationBound n]

def example_8_3_12 (x : ℝ) := π-arccos (cos x)
theorem p307_l03 : Continuous example_8_3_12 ∧ Function.Even example_8_3_12 ∧
    Function.Periodic example_8_3_12 (2*π) ∧ EqOn example_8_3_12 (fun x => π-|x|) D := by
  refine ⟨by unfold example_8_3_12; fun_prop,fun x => by simp [example_8_3_12],
    fun x => by simp [example_8_3_12],fun x i => ?_⟩
  unfold example_8_3_12
  rw [← cos_abs,arccos_cos (abs_nonneg _) (abs_le.mpr i)]
theorem p307_l11_counterexample : A (fun x => π-|x|) 1 ≠ 2/π*((-1:ℝ)^1-1)/1^2 := by
  rw [(exercise_8_0_3_f 1).1]; norm_num; field_simp; norm_num
abbrev p307_l11_corrected := exercise_8_0_3_f

def oddCos (x : ℝ) (k : ℕ) := cos ((2*k+1:ℝ)*x)/(2*k+1:ℝ)^2
def oddTri (x : ℝ) (k : ℕ) := (-1:ℝ)^k*sin ((2*k+1:ℝ)*x)/(2*k+1:ℝ)^2

theorem exercise_8_0_4_global (x : ℝ) :
    HasSum (fun n : ℕ => 4*(-1:ℝ)^n/n^2*cos (n*x)) (arccos (cos x)^2-π^2/3) := by
  let y := arccos (cos x)
  have e (n : ℕ) : cos (n*x) = cos (n*y) := by
    have t : cos x = cos y := (cos_arccos (neg_one_le_cos x) (cos_le_one x)).symm
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using t
    | more n ih j =>
      have a (z : ℝ) : cos (((n+2:ℕ):ℝ)*z) = 2*cos z*cos (((n+1:ℕ):ℝ)*z)-cos (n*z) := by
        rw [show ((n+2:ℕ):ℝ)*z = ((n+1:ℕ):ℝ)*z+z by push_cast; ring,
          show n*z = ((n+1:ℕ):ℝ)*z-z by push_cast; ring,cos_add,cos_sub]; ring
      rw [a,a,t,ih,j]
  simp_rw [e]
  exact exercise_8_0_4 ⟨(neg_nonpos.mpr pi_pos.le).trans (arccos_nonneg _),arccos_le_pi _⟩
lemma oddReduction {f : ℝ → ℝ} {u : ℝ → ℕ → ℝ} {x : ℝ} (h : Full f)
    (i : x ∈ D) (z : ∀ k, realMode f x (2*k+2) = 0)
    (o : ∀ k, realMode f x (2*k+1) = 4/π*u x k) :
    HasSum (fun k => 4/π*u x k) (f x-realMode f x 0) := by
  have a : Summable (fun k => 4/π*u x k) := by
    simp_rw [← o]; exact (h.2.2 x i).summable.comp_injective (by intro j k e; dsimp only at e; omega)
  have t (n : ℕ) : (∑ k ∈ range (2*n+1), realMode f x k) =
      realMode f x 0+∑ k ∈ range n, 4/π*u x k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        sum_range_succ,z,o]; ring
  have b := (h.2.2 x i).tendsto_sum_nat.comp (show Tendsto (fun n : ℕ => 2*n+1) atTop atTop
    from tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  have e := tendsto_nhds_unique (show Tendsto (fun n => realMode f x 0+
    ∑ k ∈ range n, 4/π*u x k) atTop (𝓝 (f x)) by simpa [Function.comp_def,t] using b)
    (a.hasSum.tendsto_sum_nat.const_add (realMode f x 0))
  rw [e,add_sub_cancel_left]; exact a.hasSum

theorem p307_l29 {x : ℝ} (i : x ∈ D) :
    HasSum (fun k => 4/π*oddCos x k) (example_8_3_12 x-π/2) := by
  rw [p307_l03.2.2.2 i,← show realMode (fun y => π-|y|) x 0 = π/2 by
    rw [realMode,(exercise_8_0_3_f 0).1]; simp]
  apply oddReduction exercise_8_3_5_f i
  · intro k; simp [realMode,term,(exercise_8_0_3_f _).1,(exercise_8_0_3_f _).2,pow_add,pow_mul]
  intro k; simp [realMode,term,(exercise_8_0_3_f _).1,(exercise_8_0_3_f _).2,pow_add,pow_mul,C,oddCos]
  simp only [mul_inv_rev,div_eq_mul_inv]; ring
theorem p307_l41 : Summable (fun k : ℕ => 1/(2*k+1:ℝ)^2) ∧
    ∀ x k, |oddCos x k| ≤ 1/(2*k+1:ℝ)^2 := by
  constructor
  · simpa [Function.comp_def] using (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (show Function.Injective (fun k : ℕ => 2*k+1) by intro a b e; dsimp only at e; omega)
  intro x k
  rw [oddCos,abs_div,abs_of_pos (by positivity : 0 < (2*k+1:ℝ)^2)]
  gcongr; exact abs_cos_le_one _
def p307_l47 (x : ℝ) := π/2+4/π*∑ k ∈ range 5, oddCos x k
theorem p308_l03 : StrictMono (fun n => π/2+4/π*∑ k ∈ range n, oddCos 0 k) := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [sum_range_succ]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (lt_add_of_pos_right _
    (by simp [oddCos]; positivity)) (by positivity)) _

theorem p288_l33 : (∀ x ∈ D, HasSum (fun k => 4/π*oddCos x k) (example_8_3_12 x-π/2)) ∧
    ¬ DifferentiableAt ℝ example_8_3_12 0 := by
  refine ⟨fun _ i => p307_l29 i,fun h => p288_l20 ?_⟩
  apply (h.const_sub π).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos pi_pos) pi_pos] with x i
  rw [p307_l03.2.2.2 i]; ring

theorem exercise_8_3_6 {x : ℝ} (i : x ∈ D) :
    HasSum (fun k => 4/π*oddTri x k) (tri x) ∧ Full tri := by
  have t : Full tri := by
    apply decayFull (by unfold tri; fun_prop) (by
      rw [(p301_l10 _).1 (by linarith [pi_pos]),(p301_l10 _).2.2 (by linarith [pi_pos])]; ring)
      (K := 4/π)
    intro n p; rw [(exercise_8_2_8 n).1,(exercise_8_2_8 n).2,abs_div,abs_mul,
      abs_of_pos (by positivity : 0 < π*(n:ℝ)^2)]
    norm_num; field_simp; linarith [abs_sin_le_one ((n:ℝ)*π/2)]
  refine ⟨?_,t⟩
  have z : realMode tri x 0 = 0 := by simp [realMode,(exercise_8_2_8 0).1]
  convert oddReduction (u := oddTri) t i ?_ ?_ using 1
  · simp [z]
  · intro k
    have Z : sin (((k:ℝ)+1)*π) = 0 := by simpa only [Nat.cast_succ] using sin_nat_mul_pi (k+1)
    simp [realMode,term,(exercise_8_2_8 _).1,(exercise_8_2_8 _).2,Z,
      show ∀ k : ℕ, (2*(k:ℝ)+1+1)*(π/2) = (k+1:ℕ)*π by intro; push_cast; ring,sin_nat_mul_pi]
  intro k
  simp [realMode,term,(exercise_8_2_8 _).1,(exercise_8_2_8 _).2,S,oddTri,
    show (2*(k:ℝ)+1)*(π/2) = k*π+π/2 by ring,sin_add_pi_div_two,cos_nat_mul_pi]
  simp only [mul_inv_rev,div_eq_mul_inv]; ring
def exercise_8_3_6_plots (x : D) :=
  (x.val,tri x.val,[1,5,15].map fun N => 4/π*∑ k ∈ range N, oddTri x.val k)

local instance oddPeriod : Fact (0 < 2*π) := ⟨by positivity⟩
lemma globalOddRows {u : ℝ → ℕ → ℝ} {g : ℝ → ℝ}
    (h : ∀ x ∈ D, HasSum (fun n => 4/π*u x n) (g x))
    (p : ∀ n, Function.Periodic (fun x => u x n) (2*π))
    (b : ∀ x n, |u x n| ≤ 1/(2*n+1:ℝ)^2) :
    (∀ x, HasSum (fun n => 4/π*u x n) (wrap g x)) ∧
    TendstoUniformly (fun N x => ∑ n ∈ range N, 4/π*u x n) (wrap g) atTop := by
  have t (x : ℝ) : HasSum (fun n => 4/π*u x n) (wrap g x) := by
    let y := AddCircle.equivIco (2*π) (-π) (x : AddCircle (2*π))
    have r : (y:ℝ) ∈ D := ⟨y.property.1,by linarith [y.property.2]⟩
    have e (n : ℕ) : u x n = u y n := (congrFun (wrapEq (p n)) x).symm
    simp_rw [e]; exact h _ r
  refine ⟨t,?_⟩
  have v : wrap g = fun x => ∑' n, 4/π*u x n := funext fun x => (t x).tsum_eq.symm
  rw [v]
  apply tendstoUniformly_tsum_nat (p307_l41.1.mul_left (4/π))
  intro n x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 4/π)]
  exact mul_le_mul_of_nonneg_left (b _ _) (by positivity)

theorem p307_l29_global :
    TendstoUniformly (fun N x => ∑ n ∈ range N, 4/π*oddCos x n)
      (fun x => example_8_3_12 x-π/2) atTop := by
  have h (n : ℕ) : Function.Periodic (fun x => oddCos x n) (2*π) := by
    intro t
    unfold oddCos
    try dsimp only
    rw [mul_add,show (2*n+1:ℝ)*(2*π) = ((2*n+1:ℕ):ℝ)*(2*π) by simp,
      cos_add_nat_mul_two_pi]
  have v := (globalOddRows (g := fun x => example_8_3_12 x-π/2)
    (fun _ i => p307_l29 i) h p307_l41.2).2
  rwa [wrapEq (show Function.Periodic (fun x => example_8_3_12 x-π/2) (2*π)
    from fun x => by dsimp only; rw [p307_l03.2.2.1 x])] at v

theorem exercise_8_3_6_global :
    (∀ x, HasSum (fun n => 4/π*oddTri x n) (wrap tri x)) ∧
    TendstoUniformly (fun N x => ∑ n ∈ range N, 4/π*oddTri x n) (wrap tri) atTop := by
  refine globalOddRows (fun _ i => (exercise_8_3_6 i).1) ?_ ?_
  · intro n t
    unfold oddTri
    try dsimp only
    rw [mul_add,show (2*n+1:ℝ)*(2*π) = ((2*n+1:ℕ):ℝ)*(2*π) by simp,
      sin_add_nat_mul_two_pi]
  intro x n
  simp only [oddTri,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)+1)]
  gcongr; exact abs_sin_le_one _

abbrev FiniteThreeModeConvergence := @exercise_8_3_5_a
abbrev HalfAngleConvergence := @exercise_8_3_5_b
abbrev SineSquareConvergence := @exercise_8_3_5_c
abbrev CornerConvergence := @exercise_8_3_5_e
abbrev TentConvergence := @exercise_8_3_5_f
abbrev TentExtension := @example_8_3_12
abbrev PeriodicTent := @p307_l03
abbrev TentSignError := @p307_l11_counterexample
abbrev TentSignCorrection := @p307_l11_corrected
abbrev OddCosineTent := @p307_l29
abbrev OddSquareEnvelope := @p307_l41
abbrev TentFiveGraph := @p307_l47
abbrev SharpeningTent := @p308_l03
abbrev NonsmoothFourier := @p288_l33
abbrev TriangleWaveSeries := @exercise_8_3_6
abbrev TriangleGraphComparisons := @exercise_8_3_6_plots

abbrev SquareGlobal := @exercise_8_0_4_global

abbrev TentAllAngles := @p307_l29_global
abbrev TriangleAllAngles := @exercise_8_3_6_global

end
end Bridger.RealAnalysisConstructive.Chapter08
