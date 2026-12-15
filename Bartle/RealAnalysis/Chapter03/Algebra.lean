import Bartle.RealAnalysis.Chapter03.Decay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.Polynomial

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set
variable {u v w : SeqR} {a b c : ℝ}

-- 72:95-96 Bounded
def definition_3_2_1 (u : SeqR) := ∃ M : ℝ, 0 < M ∧ ∀ n ≥ 1, |u n| ≤ M

-- 72:98-100 BoundedImage
theorem p072_l98 : definition_3_2_1 u ↔ Bornology.IsBounded (u '' Ici 1) := by
  rw [isBounded_iff_forall_norm_le]
  simp only [Real.norm_eq_abs,forall_mem_image,mem_Ici]
  constructor
  · rintro ⟨m,_,h⟩; exact ⟨m,h⟩
  · rintro ⟨m,h⟩; exact ⟨max 1 m,lt_max_of_lt_left one_pos,fun n hn => (h hn).trans (le_max_right _ _)⟩

-- 72:102-73:10 ConvergentBounded
theorem theorem_3_2_2 (h : Lim u a) : definition_3_2_1 u :=
  p072_l98.mpr ((Metric.isBounded_range_of_tendsto u h).subset (image_subset_range _ _))

theorem escapes (h : Tendsto u atTop atTop) : p066_l32 u := by
  rintro ⟨a,g⟩
  obtain ⟨n,p,q⟩ := ((h.eventually (eventually_gt_atTop (a+1))).and
    (g.eventually (gt_mem_nhds (by linarith : a < a+1)))).exists
  exact p.not_ge q.le

-- 73:12-18 PointwiseOperations
theorem p073_l12 (u v : SeqR) (c : ℝ) (n : ℕ) (h : v n ≠ 0) :
    (u+v) n = u n+v n ∧ (u-v) n = u n-v n ∧ (u*v) n = u n*v n ∧
    (c • u) n = c*u n ∧ (u/v) n * v n = u n := ⟨rfl,rfl,rfl,rfl,div_mul_cancel₀ _ h⟩

-- 73:20-29 EvenTermsWithReciprocals
theorem p073_l20 (x : ℝ) (h : 0 < x) :
    2*x+1/x = (2*x^2+1)/x ∧ 2*x-1/x = (2*x^2-1)/x ∧
    2*x*(1/x) = 2 ∧ 3*(2*x) = 6*x ∧ 2*x/(1/x) = 2*x^2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

-- 73:31-35 UndefinedOddQuotients
theorem p073_l31 (k : ℕ) : 1+(-1:ℝ)^(2*k+1) = 0 := by norm_num [pow_succ,pow_mul]

-- 73:40-74:37 LimitArithmetic
theorem theorem_3_2_3_a (h : Lim u a) (g : Lim v b) (c : ℝ) :
    Lim (u+v) (a+b) ∧ Lim (u-v) (a-b) ∧ Lim (u*v) (a*b) ∧ Lim (c • u) (c*a) :=
  ⟨h.add g,h.sub g,h.mul g,h.const_mul _⟩

-- 73:44-75:4 LimitQuotient
theorem theorem_3_2_3_b (h : Lim u a) (g : Lim v b) (_ : ∀ n ≥ 1, v n ≠ 0) (p : b ≠ 0) :
    Lim (u/v) (a/b) := h.div g p

-- 74:39-68 ReciprocalLimitAwayFromZero
theorem p074_l39 (g : Lim v b) (p : b ≠ 0) :
    (∀ᶠ n in atTop, |b|/2 ≤ |v n|) ∧ Lim (fun n => 1/v n) (1/b) :=
  ⟨g.abs.eventually (le_mem_nhds (by linarith [abs_pos.mpr p])),tendsto_const_nhds.div g p⟩

-- 75:6-13 FiniteLimitOperations
theorem p075_l06 {ι : Type*} (s : Finset ι) (f : ι → SeqR) (x : ι → ℝ)
    (h : ∀ i ∈ s, Lim (f i) (x i)) :
    Lim (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, x i) ∧
    Lim (fun n => ∏ i ∈ s, f i n) (∏ i ∈ s, x i) :=
  ⟨tendsto_finsetSum _ h,tendsto_finsetProd _ h⟩

-- 75:14-18 FixedPowerLimit
theorem p075_l14 (k : ℕ) (h : Lim u a) : Lim (fun n => u n^k) (a^k) := h.pow k

-- 75:20-28 NonnegativeLimit
theorem theorem_3_2_4 (h : Lim u a) (p : ∀ n ≥ 1, 0 ≤ u n) : 0 ≤ a :=
  ge_of_tendsto h (eventually_atTop.mpr ⟨1,p⟩)
-- 75:32-39 LimitOrder
theorem theorem_3_2_5 (h : Lim u a) (g : Lim v b) (p : ∀ n ≥ 1, u n ≤ v n) : a ≤ b :=
  le_of_tendsto_of_tendsto h g (eventually_atTop.mpr ⟨1,p⟩)
-- 75:45-49 ClosedLimitBounds
theorem theorem_3_2_6 (h : Lim u a) (p : ∀ n ≥ 1, u n ∈ Icc b c) : a ∈ Icc b c :=
  isClosed_Icc.mem_of_tendsto h (eventually_atTop.mpr ⟨1,p⟩)
-- 76:3-20 Squeeze
theorem theorem_3_2_7 (h : Lim u a) (g : Lim w a) (p : ∀ n ≥ 1, u n ≤ v n ∧ v n ≤ w n) :
    Lim v a := tendsto_of_tendsto_of_tendsto_of_le_of_le' h g
  (eventually_atTop.mpr ⟨1,fun n hn => (p n hn).1⟩) (eventually_atTop.mpr ⟨1,fun n hn => (p n hn).2⟩)
-- 76:22-26 EventualOrderTests
theorem p076_l22 (h : Lim u a) :
    ((∀ᶠ n in atTop, 0 ≤ u n) → 0 ≤ a) ∧
    (Lim v b → (∀ᶠ n in atTop, u n ≤ v n) → a ≤ b) ∧
    ((∀ᶠ n in atTop, u n ∈ Icc b c) → a ∈ Icc b c) ∧
    (Lim w a → (∀ᶠ n in atTop, u n ≤ v n ∧ v n ≤ w n) → Lim v a) :=
  ⟨ge_of_tendsto h, fun g => le_of_tendsto_of_tendsto h g,isClosed_Icc.mem_of_tendsto h,
    fun g e => tendsto_of_tendsto_of_tendsto_of_le_of_le' h g (e.mono fun _ t => t.1)
      (e.mono fun _ t => t.2)⟩

-- 76:28-32 IndexDiverges
theorem example_3_2_8_a : p066_l32 (fun n => n) := escapes tendsto_natCast_atTop_atTop
-- 76:34-46 BoundedOscillation
theorem example_3_2_8_b : definition_3_2_1 (fun n => (-1)^n) ∧ p066_l32 (fun n => (-1)^n) :=
  ⟨⟨1,one_pos,fun _ _ => by simp [abs_pow]⟩,alternating⟩

theorem linearRatio (a b c : ℝ) : Lim (fun n => (a*n+b)/((n:ℝ)+c)) a := by
  have h := ((exercise_3_1_4 b).const_add a).div ((exercise_3_1_4 c).const_add 1)
    (by norm_num : (1:ℝ)+0 ≠ 0)
  simp only [add_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (a+b/n)/(1+c/n) = _
  rw [show a+b/(n:ℝ) = (a*n+b)/n by field_simp,
    show 1+c/(n:ℝ) = (n+c)/n by field_simp,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]

-- 76:48-55 OddOverIndex
theorem example_3_2_8_c : Lim (fun n => (2*(n:ℝ)+1)/n) 2 := by simpa using linearRatio 2 1 0
-- 76:57-77:10 OddOverShift
theorem example_3_2_8_d : Lim (fun n => (2*(n:ℝ)+1)/(n+5)) 2 := linearRatio 2 1 5
-- 77:12-36 DoubleOverQuadratic
theorem example_3_2_8_e : Lim (fun n => 2*(n:ℝ)/(n^2+1)) 0 := by
  simpa [mul_div_assoc] using exercise_3_1_5_a.const_mul 2
-- 77:37-53 SineOverIndex
theorem example_3_2_8_f : Lim (fun n => Real.sin n/n) 0 := by
  apply smallError example_3_1_6_a
  filter_upwards with n
  simp only [sub_zero,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

-- 77:40-42 SineOfIntegersDiverges
theorem p077_l40 : p066_l32 (fun n => Real.sin n) := by
  rintro ⟨a,h⟩
  have hs : Real.sin 1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
  have g : p066_l31 (fun n => Real.cos n) := by
    refine ⟨_,(((theorem_3_1_9 1).mpr h).sub (h.mul_const (Real.cos 1)) |>.div_const
      (Real.sin 1)).congr' ?_⟩
    filter_upwards with n
    simp [definition_3_1_8,Real.sin_add,mul_div_cancel_right₀ _ hs]
  obtain ⟨b,hb⟩ := g
  have t : Lim (fun n => Real.sin (2*(n:ℝ))) a :=
    h.comp (show StrictMono (fun n : ℕ => 2*n) from fun i j e => Nat.mul_lt_mul_of_pos_left e (by decide)).tendsto_atTop
      |>.congr' (by filter_upwards with n; simp)
  have s : Lim (fun n => Real.cos (2*(n:ℝ))) b :=
    hb.comp (show StrictMono (fun n : ℕ => 2*n) from fun i j e => Nat.mul_lt_mul_of_pos_left e (by decide)).tendsto_atTop
      |>.congr' (by filter_upwards with n; simp)
  have unit : a^2+b^2 = 1 := tendsto_nhds_unique ((h.pow 2).add (hb.pow 2))
    (by simp only [Real.sin_sq_add_cos_sq]; exact tendsto_const_nhds)
  have e : b = 2*b^2-1 := tendsto_nhds_unique s (by
    simp only [Real.cos_two_mul]; exact ((hb.pow 2).const_mul 2).sub_const 1)
  have d : a = 2*a*b := tendsto_nhds_unique t (by
    simp only [Real.sin_two_mul]; exact (h.const_mul 2).mul hb)
  have : a = 0 := by
    by_contra ha
    have eq : 1 = 2*b := mul_left_cancel₀ ha (by linarith : a*1 = a*(2*b))
    nlinarith
  have eq : a = a*Real.cos 1 + b*Real.sin 1 := tendsto_nhds_unique ((theorem_3_1_9 1).mpr h)
    (by change Tendsto (fun n : ℕ => Real.sin ((n+1:ℕ):ℝ)) atTop _
        simp only [Nat.cast_add,Nat.cast_one,Real.sin_add]
        exact (h.mul_const _).add (hb.mul_const _))
  exact hs (by simpa [this,show b ≠ 0 by intro h'; simp [this,h'] at unit] using eq.symm)

-- 77:55-61 PolynomialLimit
theorem example_3_2_8_g (p : Polynomial ℝ) (h : Lim u a) :
    Lim (fun n => p.eval (u n)) (p.eval a) := (p.continuous.tendsto a).comp h
-- 77:63-66 RationalLimit
theorem example_3_2_8_h (p q : Polynomial ℝ) (h : Lim u a)
    (_ : ∀ n ≥ 1, q.eval (u n) ≠ 0) (e : q.eval a ≠ 0) :
    Lim (fun n => p.eval (u n)/q.eval (u n)) (p.eval a/q.eval a) :=
  (example_3_2_8_g p h).div (example_3_2_8_g q h) e
-- 77:70-78:7 AbsoluteLimit
theorem theorem_3_2_9 (h : Lim u a) : Lim (fun n => |u n|) |a| := h.abs
-- 78:9-34 SquareRootLimit
theorem theorem_3_2_10 (h : Lim u a) (p : ∀ n ≥ 1, 0 ≤ u n) :
    0 ≤ a ∧ Lim (fun n => Real.sqrt (u n)) (Real.sqrt a) := ⟨theorem_3_2_4 h p,h.sqrt⟩

abbrev ratio (u : SeqR) : SeqR := fun n => u (n+1)/u n
-- 78:39-74 RatioTest
theorem theorem_3_2_11 (p : ∀ n ≥ 1, 0 < u n) (h : Lim (ratio u) a) (e : a < 1) : Lim u 0 := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_test_tendsto_lt_one e (eventually_atTop.mpr ⟨1,fun n hn => (p n hn).ne'⟩)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [ratio,Real.norm_eq_abs,abs_of_pos (p n hn),abs_of_pos (p (n+1) (by omega))]

theorem indexRatio {b : ℝ} (hb : 0 < b) :
    Lim (ratio (fun n => (n:ℝ)/b^n)) (1/b) := by
  have h : Lim (fun n => (1+1/(n:ℝ))/b) (1/b) := by simpa using (example_3_1_6_a.const_add 1).div_const b
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [ratio,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
-- 79:3-15 IndexOverTwos
theorem p079_l03 : Lim (ratio (fun n => (n:ℝ)/2^n)) (1/2) ∧ Lim (fun n => (n:ℝ)/2^n) 0 :=
  ⟨indexRatio (by norm_num),theorem_3_2_11 (fun n hn => by positivity)
    (indexRatio (by norm_num)) (by norm_num)⟩

abbrev Bounded := @definition_3_2_1
abbrev BoundedImage := @p072_l98
abbrev ConvergentBounded := @theorem_3_2_2
abbrev PointwiseOperations := @p073_l12
abbrev EvenTermsWithReciprocals := @p073_l20
abbrev UndefinedOddQuotients := @p073_l31
abbrev LimitArithmetic := @theorem_3_2_3_a
abbrev LimitQuotient := @theorem_3_2_3_b
abbrev ReciprocalLimitAwayFromZero := @p074_l39
abbrev FiniteLimitOperations := @p075_l06
abbrev FixedPowerLimit := @p075_l14
abbrev NonnegativeLimit := @theorem_3_2_4
abbrev LimitOrder := @theorem_3_2_5
abbrev ClosedLimitBounds := @theorem_3_2_6
abbrev Squeeze := @theorem_3_2_7
abbrev EventualOrderTests := @p076_l22
abbrev IndexDiverges := @example_3_2_8_a
abbrev BoundedOscillation := @example_3_2_8_b
abbrev OddOverIndex := @example_3_2_8_c
abbrev OddOverShift := @example_3_2_8_d
abbrev DoubleOverQuadratic := @example_3_2_8_e
abbrev SineOverIndex := @example_3_2_8_f
abbrev SineOfIntegersDiverges := @p077_l40
abbrev PolynomialLimit := @example_3_2_8_g
abbrev RationalLimit := @example_3_2_8_h
abbrev AbsoluteLimit := @theorem_3_2_9
abbrev SquareRootLimit := @theorem_3_2_10
abbrev RatioTest := @theorem_3_2_11
abbrev IndexOverTwos := @p079_l03

end
end Bartle.RealAnalysis.Chapter03
