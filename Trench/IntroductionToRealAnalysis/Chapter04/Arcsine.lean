import Trench.IntroductionToRealAnalysis.Chapter04.Sparse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology

def wallisCoeff (n : ℕ) := (Nat.centralBinom n:ℝ)/2^(2*n)
def arcsineCoeff := ic (padded 2 wallisCoeff)

lemma halfChoose (n : ℕ) : Ring.choose (-(1/2:ℝ)) n * (-1)^n = wallisCoeff n := by
  induction n with
  | zero => simp [wallisCoeff]
  | succ n ih =>
    have k : Ring.choose (-(1/2:ℝ)) (n+1) =
        Ring.choose (-(1/2:ℝ)) n * (-(1/2:ℝ)-n)/idx n :=
      Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.choose_step _ _
    have h := congrArg (fun r : ℕ => (r:ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at h
    rw [k,pow_succ,show ∀ a b c d : ℝ, a*b/c*(d*(-1)) = a*d*(-b)/c by
      intros; ring,ih,wallisCoeff,wallisCoeff,idx,show 2*(n+1) = 2*n+2 by omega,pow_add]
    field_simp
    nlinarith

lemma wallisInside : inside (padded 2 wallisCoeff) 1 := by
  apply paddedInside (R := 1) (by decide) _ (by norm_num)
  intro x hx
  convert binInside (-(1/2:ℝ)) (-x) (by rwa [abs_neg]) using 1
  ext n
  unfold Power p106_l65; rw [neg_pow,← halfChoose,mul_assoc]

lemma wallisDerivative {x : ℝ} (h : |x| < 1) :
    HasDerivAt arcsin (value (padded 2 wallisCoeff) 0 x) x := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have d := (p240_l142 wallisInside (show |x-0| < 1 by simpa using h)).2
  rw [sub_zero,← paddedIdentity (by decide : 0 < 2)] at d
  have e : |-(x^2)| < 1 := by rw [abs_neg,abs_of_nonneg (sq_nonneg _)]; nlinarith
  have t := example_4_5_10 (-(1/2:ℝ)) e
  rw [show Power (Ring.choose (-(1/2:ℝ))) (-(x^2)) = Power wallisCoeff (x^2) by
    ext n; unfold Power p106_l65; rw [neg_pow,← halfChoose,mul_assoc]] at t
  rw [theorem_4_3_2 d t,← sub_eq_add_neg,rpow_neg (by nlinarith : 0 ≤ 1-x^2),← sqrt_eq_rpow,← one_div]
  exact hasDerivAt_arcsin a.ne' b.ne

lemma arcsineSeries {x : ℝ} (h : |x| < 1) : OrderedSum (Power arcsineCoeff x) (arcsin x) := by
  have v := exercise_4_5_18 (f := arcsin) wallisInside (show |x-0| < 1 by simpa using h)
    (fun y hy => wallisDerivative (by simpa [abs_lt] using hy))
  have t : OrderedSum (Tail (Power arcsineCoeff x) 1) (arcsin x) := by
    simpa [Tail,definition_2_1_14,Power,p106_l65,arcsineCoeff,ic] using! v
  simpa [prefixSum,Power,p106_l65,arcsineCoeff,ic] using (p089_l24 1).mp t

lemma arcsinePositive (i) : 0 ≤ arcsineCoeff i := by
  cases i with
  | zero => simp [arcsineCoeff,ic]
  | succ i =>
    have d : Function.Injective (fun n : ℕ => 2*n) := mul_right_injective₀ (by decide)
    rw [arcsineCoeff,ic,padded]
    by_cases z : ∃ n : ℕ, 2*n = i
    · obtain ⟨n,rfl⟩ := z
      rw [d.extend_apply,wallisCoeff,idx]; positivity
    rw [Function.extend_apply' _ _ _ z]; simp

lemma endpointArcsine : OrderedSum arcsineCoeff (π/2) := by
  have r := icInside wallisInside
  obtain ⟨s,t,u⟩ := exercise_4_5_33 r arcsinePositive
  have v : Tendsto (value arcsineCoeff 0) (𝓝[<] 1) (𝓝 (π/2)) := by
    rw [← arcsin_one]
    apply (continuous_arcsin.continuousWithinAt (x := 1) (s := Iio 1)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    have k : |y| < 1 := by rw [abs_of_pos hy.1]; exact hy.2
    have j := (p240_l142 r (show |y-0| < 1 by simpa using k)).2
    rw [sub_zero] at j
    exact theorem_4_3_2 (arcsineSeries k) j
  have j := tendsto_nhds_unique u (EReal.tendsto_coe.mpr v)
  rw [j] at t
  exact EReal.tendsto_coe.mp t

def arcsineTerm (x : ℝ) (n : ℕ) := wallisCoeff n*x^(2*n+1)/idx (2*n)

lemma removeEvenSlots (x y : ℝ) (t : OrderedSum (Power arcsineCoeff x) y) :
    OrderedSum (arcsineTerm x) y := by
  have h : OrderedSum (Tail (Power arcsineCoeff x) 1) y :=
    (p089_l24 1).mpr (by simpa [prefixSum,Power,p106_l65,arcsineCoeff,ic] using t)
  have m : StrictMono (fun n : ℕ => 2*n) := by intro i j e; dsimp; omega
  refine (exercise_4_3_3_b m ?_ ?_ _).mpr h
  · intro n
    simp only [Tail,definition_2_1_14,Power,p106_l65,arcsineCoeff,ic,padded,
      m.injective.extend_apply,arcsineTerm]; ring
  intro i hi
  simp only [Tail,definition_2_1_14,Power,p106_l65,arcsineCoeff,ic,padded,
    Function.extend_apply' _ _ i hi]
  simp

-- @290:41-56 IntegratedHalfBinomialWithAbelEndpoint
theorem exercise_4_5_34 :
    (∀ x, |x| < 1 → OrderedSum (arcsineTerm x) (arcsin x)) ∧
    OrderedSum (fun n => (Nat.centralBinom n:ℝ)/(2^(2*n)*idx (2*n))) (π/2) := by
  refine ⟨fun x h => removeEvenSlots _ _ (arcsineSeries h),?_⟩
  have e := removeEvenSlots 1 (π/2) (by convert! endpointArcsine using 1; funext i; simp [Power,p106_l65])
  convert! e using 1; funext n; simp [arcsineTerm,wallisCoeff,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

abbrev IntegratedHalfBinomialWithAbelEndpoint := @exercise_4_5_34 -- 290:41-56

end Trench.IntroductionToRealAnalysis.Chapter04
