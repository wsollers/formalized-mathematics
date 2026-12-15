import Bridger.RealAnalysisConstructive.Chapter08.String
import Bridger.RealAnalysisConstructive.Chapter07.Interchange
import Bridger.RealAnalysisConstructive.Chapter05.Pieces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral Chapter04 Chapter05 Chapter07

abbrev D := Icc (-π) π
lemma orderPi : -π ≤ π := by linarith [pi_pos]
abbrev moment (f g : ℝ → ℝ) := ∫ x in -π..π, f x*g x
lemma intC {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume (-π) π :=
  h.intervalIntegrable _ _

theorem p291_l05 (x y : ℝ) : sin x*sin y = -(1/2)*(cos (x+y)-cos (x-y)) := by
  rw [cos_add,cos_sub]; ring
theorem p291_l09 (x y : ℝ) : cos x*cos y = (1/2)*(cos (x+y)+cos (x-y)) := by
  rw [cos_add,cos_sub]; ring
theorem p291_l13 (x y : ℝ) : sin x*cos y = (1/2)*(sin (x+y)+sin (x-y)) := by
  rw [sin_add,sin_sub]; ring

lemma cosMoment {w : ℝ} (h : w ≠ 0) :
    (∫ x in -π..π, cos (w*x)) = 2*sin (w*π)/w := by
  rw [integral_comp_mul_left cos h,integral_cos,mul_neg,sin_neg,smul_eq_mul]; ring

lemma cosInt (k : ℤ) : (∫ x in -π..π, cos (k*x)) = if k = 0 then 2*π else 0 := by
  by_cases h : k = 0
  · simp [h]; ring
  rw [cosMoment (by exact_mod_cast h),sin_int_mul_pi,if_neg h]; ring

lemma oddZero (f : ℝ → ℝ) (h : ∀ x, f (-x) = -f x) : (∫ x in -π..π, f x) = 0 := by
  have e := integral_comp_neg (a := -π) (b := π) f
  simp only [neg_neg,h,intervalIntegral.integral_neg] at e; linarith

theorem lemma_8_0_1_cos_counterexample : moment (C 0) (C 0) ≠ π := by
  simp [moment,C] <;> linarith [pi_pos]
theorem lemma_8_0_1_cos_corrected (k n : ℕ) :
    moment (C k) (C n) = if k = n then (if n = 0 then 2*π else π) else 0 := by
  unfold moment C
  simp_rw [p291_l09,← add_mul,← sub_mul]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (intC (by fun_prop)) (intC (by fun_prop)),
    ← Int.cast_natCast (R := ℝ) k,← Int.cast_natCast (R := ℝ) n,← Int.cast_add,← Int.cast_sub,
    cosInt,cosInt]
  split_ifs <;> first | omega | ring
theorem lemma_8_0_1_sin_counterexample : moment (S 0) (S 0) ≠ π := by
  simp [S,moment,pi_ne_zero.symm]
theorem lemma_8_0_1_sin_corrected (k n : ℕ) :
    moment (S k) (S n) = if k = n then (if n = 0 then 0 else π) else 0 := by
  unfold moment S
  simp_rw [p291_l05,← add_mul,← sub_mul]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (intC (by fun_prop)) (intC (by fun_prop)),
    ← Int.cast_natCast (R := ℝ) k,← Int.cast_natCast (R := ℝ) n,← Int.cast_add,← Int.cast_sub,
    cosInt,cosInt]
  split_ifs <;> first | omega | ring
theorem lemma_8_0_1_mixed (k n : ℕ) : moment (S k) (C n) = 0 :=
  oddZero _ fun x => by simp [C,S,mul_neg]
lemma mixed (k n : ℕ) : moment (C k) (S n) = 0 := by
  simpa only [moment,mul_comm] using lemma_8_0_1_mixed n k

abbrev A (f : ℝ → ℝ) (n : ℕ) := moment f (C n)/π
abbrev B (f : ℝ → ℝ) (n : ℕ) := moment f (S n)/π
abbrev p291_l32 (f : ℝ → ℝ) (I : Set ℝ) := PeriodOn f I (2*π)
def definition_8_0_2_cos (f : ℝ → ℝ) (k : ℕ) (x : ℝ) := A f k*C k x
def definition_8_0_2_sin (f : ℝ → ℝ) (k : ℕ) (x : ℝ) := B f (k+1)*S (k+1) x
def definition_8_0_2 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :=
  A f 0/2 + ∑ j ∈ Finset.range N, term (A f) (B f) (j+1) x

variable {f : ℝ → ℝ} {a b : ℕ → ℝ}
def exchange (f : ℝ → ℝ) (a b : ℕ → ℝ) (g : ℝ → ℝ) :=
  Tendsto (fun N => moment (trigPrefix a b N) g) atTop (𝓝 (moment f g))

theorem p290_l44 {g : ℝ → ℝ} (c : Continuous g) (h : exchange f a b g) :
    Tendsto (fun N => (∑ k ∈ Finset.range (N+1), a k*moment (C k) g) +
      ∑ k ∈ Finset.range (N+1), b k*moment (S k) g) atTop (𝓝 (moment f g)) := by
  apply h.congr'
  filter_upwards with N
  unfold moment trigPrefix term
  simp_rw [Finset.sum_mul,add_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun k _ => intC (by unfold C S; fun_prop)),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [intervalIntegral.integral_add (intC (by unfold C; fun_prop)) (intC (by unfold S; fun_prop)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem p292_l07 (h : U (trigPrefix a b) f D) {g : ℝ → ℝ} (c : Continuous g)
    (w : ∀ x, |g x| ≤ 1) : exchange f a b g := by
  have u : U (fun n x => trigPrefix a b n x*g x) (fun x => f x*g x) D := by
    intro e p
    obtain ⟨N,m⟩ := h e p
    refine ⟨N,fun n i x j => ?_⟩
    rw [← sub_mul,abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (w x)).trans (m n i x j)
  have v (n : ℕ) : UC (fun x => trigPrefix a b n x*g x) D :=
    p156_l04.mpr (isCompact_Icc.uniformContinuousOn_of_continuous
      (by unfold trigPrefix term C S; fun_prop))
  have t := proposition_7_2_1_1 v u (left_mem_Icc.mpr orderPi) (right_mem_Icc.mpr orderPi)
  simp_rw [areaEq orderPi (ucCont (theorem_7_1_13 u v)),areaEq orderPi (ucCont (v _))] at t
  exact t

theorem p291_l67 (h : exchange f a b (C 0)) : a 0 = A f 0/2 := by
  have t := p290_l44 (by unfold C; fun_prop) h
  have e : moment f (C 0) = a 0*(2*π) := by
    apply tendsto_nhds_unique t
    apply tendsto_const_nhds.congr'
    filter_upwards with N
    simp [lemma_8_0_1_cos_corrected,lemma_8_0_1_mixed,mul_ite]
  unfold A; rw [e]; field_simp <;> ring

theorem exercise_8_0_2_counterexample :
    let a := fun k : ℕ => if k = 0 then (1:ℝ) else 0
    p288_l21 (fun _ => 1) a a ∧ (∀ g, exchange (fun _ => 1) a a g) ∧
    a 0 ≠ A (fun _ => 1) 0 ∧ a 0 ≠ B (fun _ => 1) 0 := by
  dsimp
  have e (N : ℕ) : trigPrefix (fun k => if k = 0 then 1 else 0)
      (fun k => if k = 0 then 1 else 0) N = fun _ => 1 := by
    funext x; unfold trigPrefix
    rw [Finset.sum_eq_single_of_mem 0 (by simp) (by intro k _ h; simp [term,h])]
    simp [term,C,S]
  refine ⟨fun x => by simp [e],fun g => by simp [exchange,e],?_,by simp [B,S,moment]⟩
  simp [A,C,moment]; field_simp; linarith [pi_pos]

theorem exercise_8_0_2_corrected (hc : ∀ n, exchange f a b (C n)) (hs : ∀ n, exchange f a b (S n)) :
    a 0 = A f 0/2 ∧ ∀ n, 0 < n → a n = A f n ∧ b n = B f n := by
  refine ⟨p291_l67 (hc 0),fun n p => ?_⟩
  have t : moment f (C n) = a n*π := by
    apply tendsto_nhds_unique (p290_l44 (by unfold C; fun_prop) (hc n))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with N i
    simp [lemma_8_0_1_cos_corrected,lemma_8_0_1_mixed,p.ne',mul_ite,Nat.lt_succ_of_le i]
  have u : moment f (S n) = b n*π := by
    apply tendsto_nhds_unique (p290_l44 (by unfold S; fun_prop) (hs n))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with N i
    simp [lemma_8_0_1_sin_corrected,mixed,p.ne',mul_ite,Nat.lt_succ_of_le i]
  simp [A,B,t,u,pi_ne_zero]

abbrev SineProductToCosines := @p291_l05
abbrev CosineProductToCosines := @p291_l09
abbrev MixedProduct := @p291_l13
abbrev DoubleCosineZero := @lemma_8_0_1_cos_counterexample
abbrev CosineOrthogonality := @lemma_8_0_1_cos_corrected
abbrev ZeroSineDiagonal := @lemma_8_0_1_sin_counterexample
abbrev SineOrthogonality := @lemma_8_0_1_sin_corrected
abbrev MixedOrthogonality := @lemma_8_0_1_mixed
abbrev FullPeriod := @p291_l32
abbrev FourierCosineRow := @definition_8_0_2_cos
abbrev FourierSineRow := @definition_8_0_2_sin
abbrev CompleteFourierPolynomial := @definition_8_0_2
abbrev IntegrateHarmonics := @p290_l44
abbrev UniformTesting := @p292_l07
abbrev FourierMean := @p291_l67
abbrev ConstantAndSilentSine := @exercise_8_0_2_counterexample
abbrev RecoverPositiveCoefficients := @exercise_8_0_2_corrected

end
end Bridger.RealAnalysisConstructive.Chapter08
