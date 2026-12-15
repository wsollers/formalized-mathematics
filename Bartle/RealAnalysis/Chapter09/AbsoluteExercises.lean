import Bartle.RealAnalysis.Chapter09.Rearrangements

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real
variable {x y : SeqR} {a : ℝ}

def logGap : SeqR := fun n => if n < 2 then 0 else log (1-1/(n:ℝ)^2)
-- 385:46-46 LogGapPartialSum
theorem hint_9_1_6 (n : ℕ) (h : 1 ≤ n) :
    ps logGap n = -log 2 - log n + log (n+1) := by
  induction n,h using Nat.le_induction with
  | base => norm_num [(p101_l26 _).1,logGap]
  | succ n hn ih =>
    rw [(p101_l26 _).2,ih]
    rw [logGap,if_neg (by omega)]; push_cast
    rw [show 1-1/((n:ℝ)+1)^2 = n*(n+1+1)/((n+1)*(n+1)) by field_simp; ring,
      log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring

-- 268:28-31 LogGapSum
theorem exercise_9_1_6 : sumsTo logGap (-log 2) ∧ Absolute logGap := by
  have t := ((tendsto_const_nhds (x := (1:ℝ))).add example_3_1_6_a).log (by norm_num)
  simp only [add_zero,log_one] at t
  have s : sumsTo logGap (-log 2) := by
    have u := t.const_add (-log 2)
    rw [add_zero] at u
    apply u.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hint_9_1_6 _ hn,show (1:ℝ)+1/n = (n+1)/n by field_simp,
      log_div (by positivity) (by positivity)]
    ring
  refine ⟨s,(exercise_3_7_2 ?_).mpr (scaleSeries (-1) ⟨_,s⟩)⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
  have q : logGap n ≤ 0 := by
    rw [logGap,if_neg (by omega)]
    exact log_nonpos (sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le one_pos p))
      (sub_le_self _ (by positivity))
  rw [neg_one_mul,abs_of_nonpos q]

-- 268:32-33 BoundedMultiplier
theorem exercise_9_1_7_a (h : Absolute x) (g : definition_3_2_1 y) :
    Absolute (fun n => x n*y n) := by
  obtain ⟨M,_,b⟩ := g
  apply theorem_3_7_7_a _ (scaleSeries M h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_mul,mul_comm M]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (b n hn) (abs_nonneg _)⟩

-- 268:35-36 BoundedSignsDestroyConvergence
theorem exercise_9_1_7_b : ∃ x y : SeqR, Conditional x ∧ definition_3_2_1 y ∧
    divergent (fun n => x n*y n) := by
  refine ⟨_,fun n => (-1:ℝ)^(n+1),p265_l29,⟨1,one_pos,fun n _ => by simp [abs_pow]⟩,?_⟩
  convert example_3_7_6_b.2 using 1
  ext n
  rw [div_mul_eq_mul_div,← sq,← pow_mul,mul_comm (n+1),pow_mul]; norm_num

-- 268:40-41 DivergentSquares
theorem exercise_9_1_8 : ordered signedRoots ∧ divergent (fun n => signedRoots n ^ 2) := by
  refine ⟨exercise_3_7_7,?_⟩
  convert example_3_7_6_b.2 using 1
  ext n; rw [signedRoots,div_pow,sq_sqrt (by positivity),← pow_mul,mul_comm n,pow_mul]; norm_num

-- 385:47-48 HalfBlockEstimate
theorem hint_9_1_9 (p : ∀ i ≥ 1, 0 < x i) (m : definition_3_3_1_b x)
    (n : ℕ) (hn : 1 ≤ n) : (n:ℝ)*x n/2 ≤ ps x n-ps x (n/2) := by
  let k := n-n/2
  have e : n/2+k = n := by unfold k; omega
  have g : (k:ℝ)*x n ≤ ∑ i ∈ range k, x (n/2+i+1) := by
    simpa using sum_le_sum (s := range k) (fun i hi =>
      m (show n/2+i+1 ∈ Set.Ici 1 from by change 1 ≤ _; omega) hn
        (by have := mem_range.mp hi; omega))
  rw [← p103_l11,e] at g
  have t : (n:ℝ) ≤ 2*k := by exact_mod_cast (show n ≤ 2*k by omega)
  nlinarith [p n hn]

-- 268:43-44 IndexTimesTerm
theorem exercise_9_1_9 (p : ∀ i ≥ 1, 0 < x i) (m : definition_3_3_1_b x) (h : ordered x) :
    Lim (fun n => (n:ℝ)*x n) 0 := by
  obtain ⟨s,t⟩ := h
  have u : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun _ l => by omega
  have g := (t.sub (t.comp u)).const_mul 2
  rw [sub_self,mul_zero] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
  · filter_upwards [eventually_ge_atTop 1] with n e using mul_nonneg (by positivity) (p n e).le
  · filter_upwards [eventually_ge_atTop 1] with n e
    simp only [Function.comp_apply]; linarith [hint_9_1_9 p m n e]

-- 268:46-46 LogarithmicConverseFails
theorem exercise_9_1_10 : ∃ x, definition_3_3_1_b x ∧ divergent x ∧ Lim (fun n => (n:ℝ)*x n) 0 := by
  let f : SeqR := fun n => 1/((n:ℝ)*log (max n 2 : ℕ))
  refine ⟨f,?_,?_,?_⟩
  · intro i hi j hj l
    have p : 1 < ((max i 2 : ℕ):ℝ) := by exact_mod_cast (show 1 < max i 2 by omega)
    have q := log_pos p
    unfold f; apply one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hi : 0 < (i:ℝ)) q)
    gcongr
  · exact mt (exercise_3_7_2 ((eventually_ge_atTop 2).mono fun n e =>
      show f n = 1/((n:ℝ)*log n) by simp [f,max_eq_left e,max_eq_left (show (2:ℝ) ≤ n by exact_mod_cast e)])).mp exercise_3_7_14_a
  · apply (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr'
    filter_upwards [eventually_ge_atTop 2] with n e
    simp [f,max_eq_left e,max_eq_left (show (2:ℝ) ≤ n by exact_mod_cast e),one_div,mul_inv_rev,show (n:ℝ) ≠ 0 by positivity,mul_comm,mul_left_comm]

-- 385:49-49 SquareWeightBound
theorem hint_9_1_11 {n : ℕ} (hn : 1 ≤ n) (e : |(n:ℝ)^2*x n| ≤ a) :
    |x n| ≤ a * (1/(n:ℝ)^2) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  simpa [abs_mul,abs_pow] using e
-- 268:47-47 SquareWeightLimit
theorem exercise_9_1_11 (h : Lim (fun n => (n:ℝ)^2*x n) a) : Absolute x := by
  obtain ⟨M,_,g⟩ := theorem_3_2_2 h
  exact theorem_3_7_7_a ((eventually_ge_atTop 1).mono fun n e =>
    ⟨abs_nonneg _,hint_9_1_11 e (g _ e)⟩) (scaleSeries M example_3_7_6_c)

-- 268:49-51 LogisticSeries
theorem exercise_9_1_12 (p : 0 < a) : ordered (fun n => (1+a^n)⁻¹) ↔ 1 < a := by
  constructor
  · intro h; by_contra! g
    obtain ⟨n,e⟩ := ((theorem_3_7_3 h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
    rw [← one_div,div_lt_div_iff₀ (by positivity) (by norm_num)] at e
    linarith [pow_le_one₀ p.le g (n := n)]
  · intro g
    apply theorem_3_7_7_a _ (orderedOfSummable
      (summable_geometric_of_lt_one (inv_nonneg.mpr p.le) (inv_lt_one_of_one_lt₀ g)))
    filter_upwards with n
    change 0 ≤ (1+a^n)⁻¹ ∧ (1+a^n)⁻¹ ≤ (a⁻¹)^n
    rw [inv_pow]
    exact ⟨by positivity,inv_anti₀ (pow_pos p n) (by linarith)⟩

def gap (n : ℕ) := √((n:ℝ)+1)-√(n:ℝ)
-- 385:50-51 RootGapRationalization
theorem hint_9_1_13_a : (∀ n, gap n = 1/(√((n:ℝ)+1)+√(n:ℝ))) ∧
    Lim (fun n => (gap n / √(n:ℝ))/(1/(2*n))) 1 := by
  have e (n) : gap n = 1/(√((n:ℝ)+1)+√(n:ℝ)) := by
    rw [eq_div_iff (by positivity)]; unfold gap
    nlinarith [sq_sqrt (show (0:ℝ) ≤ n+1 by positivity),sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨e,?_⟩
  have t := example_3_7_9_c.1.inv₀ one_ne_zero
  have u := (tendsto_const_nhds (x := (2:ℝ))).div (t.add_const 1) (by norm_num)
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply]
  rw [e]; field_simp; nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
-- 268:52-54 RootGapOverRoot
theorem exercise_9_1_13_a : divergent (fun n => gap n/√(n:ℝ)) := by
  intro h
  have u := (theorem_3_7_8_a (fun n hn => by rw [hint_9_1_13_a.1]; positivity)
    (fun n hn => by positivity) hint_9_1_13_a.2 one_ne_zero).mp h
  apply example_3_7_6_b.2
  convert scaleSeries 2 u using 1; ext n; ring_nf

-- 385:52-52 RootGapMajorant
theorem hint_9_1_13_b (n : ℕ) (hn : 1 ≤ n) : 0 ≤ gap n/n ∧ gap n/n ≤ pTerm (3/2) n := by
  rw [hint_9_1_13_a.1,pTerm,show (3:ℝ)/2=1/2+1 by norm_num,rpow_add (by positivity),
    rpow_one,← sqrt_eq_rpow,div_div]
  constructor <;> first | positivity | gcongr <;> linarith [sqrt_nonneg ((n:ℝ)+1)]
-- 268:55-57 RootGapOverIndex
theorem exercise_9_1_13_b : ordered (fun n => gap n/n) :=
  theorem_3_7_7_a ((eventually_ge_atTop 1).mono hint_9_1_13_b) (example_3_7_6_d (by norm_num))

abbrev LogGapPartialSum := @hint_9_1_6
abbrev LogGapSum := @exercise_9_1_6
abbrev BoundedMultiplier := @exercise_9_1_7_a
abbrev BoundedSignsDestroyConvergence := @exercise_9_1_7_b
abbrev DivergentSquares := @exercise_9_1_8
abbrev HalfBlockEstimate := @hint_9_1_9
abbrev IndexTimesTerm := @exercise_9_1_9
abbrev LogarithmicConverseFails := @exercise_9_1_10
abbrev SquareWeightBound := @hint_9_1_11
abbrev SquareWeightLimit := @exercise_9_1_11
abbrev LogisticSeries := @exercise_9_1_12
abbrev RootGapRationalization := @hint_9_1_13_a
abbrev RootGapOverRoot := @exercise_9_1_13_a
abbrev RootGapMajorant := @hint_9_1_13_b
abbrev RootGapOverIndex := @exercise_9_1_13_b

end
end Bartle.RealAnalysis.Chapter09
