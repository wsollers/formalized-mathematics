import Trench.IntroductionToRealAnalysis.Chapter04.Integrals
import Trench.IntroductionToRealAnalysis.Chapter04.Averages

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open Bruckner.ElementaryRealAnalysis.Chapter09
open scoped Topology Interval
variable {a x R : ℝ} {u : ℕ → ℝ}

-- @266:53-60 IntegratedSincExpansion
theorem exercise_4_4_27_b (x : ℝ) :
    OrderedSum (fun n => (-1:ℝ)^n*x^(2*n+1)/((2*n+1).factorial*idx (2*n)))
      (∫ t in (0:ℝ)..x, sinc t) := by
  let F := fun (n : ℕ) (t : ℝ) => (-1:ℝ)^n*t^(2*n)/(2*n+1).factorial
  have k : Summable (fun n => |x|^(2*n)/↑(2*n).factorial) :=
    (summable_pow_div_factorial |x|).comp_injective
      (show Function.Injective (fun n : ℕ => 2*n) by intro m n h; dsimp at h; omega)
  have b (n) (t) (h : t ∈ uIcc 0 x) : |F n t| ≤ |x|^(2*n)/↑(2*n).factorial := by
    have e : |t| ≤ |x| := by
      apply abs_le.mpr
      rcases mem_uIcc.mp h with s|s <;> constructor <;>
        linarith [s.1,s.2,le_abs_self x,neg_le_abs x,abs_nonneg x]
    simp only [F,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*n+1).factorial)]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) e _) (by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (2*n))))
  have s (t : ℝ) : HasSum (fun n => F n t) (sinc t) := by
    by_cases e : t = 0
    · subst t
      simpa [F] using hasSum_single 0 (f := fun n => F n 0)
        (by intro i hi; simp [F,hi])
    rw [sinc_of_ne_zero e]
    convert! (hasSum_sin t).div_const t using 1
    funext n; unfold F; rw [pow_succ]; field_simp
  have h : UniformSeriesOn F sinc (uIcc 0 x) :=
    (p577_l36 b k).1.congr_right fun t _ => (s t).tsum_eq
  convert orientedIntegral h (fun n => by unfold F; fun_prop) using 1
  ext n
  simp [F,idx,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]
  rw [div_mul_eq_div_div]; ring

def sixthCoeff (n : ℕ) := sin (n*π/6)/2^n

lemma sixthDiverges (e : |x| = 2) : ¬seriesConv (Power sixthCoeff x) := by
  intro h
  have m : StrictMono (fun n : ℕ => 12*n+3) := by intro i j k; dsimp; omega
  have t := (proposition_2_5_9 h).abs.comp m.tendsto_atTop
  have k : Lim (fun _ => (1:ℝ)) 0 := by
    refine (show Lim _ 0 by simpa only [abs_zero] using t).congr' (Eventually.of_forall fun n => ?_)
    have v := angle 6 (by decide) 3 n
    change (↑(12*n+3:ℕ):ℝ)*π/6 = _ at v
    norm_num only [Nat.cast_ofNat] at v
    simp only [Function.comp_apply,Power,p106_l65,sixthCoeff,v,sin_add_nat_mul_two_pi,
      show 3*π/6 = π/2 by ring,sin_pi_div_two,abs_mul,abs_div,abs_pow,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_one,e]
    field_simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds k)

-- @268:24-45 SineCoefficientsDivergeAtBothEnds
theorem example_4_5_1 :
    Radius (Power sixthCoeff) 2 ∧
    (∀ r : ℝ, 0 ≤ r → r < 2 → strongAbs (definition_4_5_1 sixthCoeff 1) (Icc (1-r) (1+r))) ∧
    ¬seriesConv (Power sixthCoeff (-2)) ∧ ¬seriesConv (Power sixthCoeff 2) := by
  have h : inside sixthCoeff 2 := by
    intro z hz
    apply majorize (summable_geometric_of_lt_one (by positivity : 0 ≤ |z|/2) (by linarith))
    filter_upwards with n
    simp only [Power,p106_l65,sixthCoeff,abs_mul,abs_div,abs_pow,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_pow]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
      (abs_sin_le_one _)) (by positivity)
  refine ⟨⟨by norm_num,h,fun z hz t => ?_⟩,fun r hr e => uniformPowers h hr e _,
    sixthDiverges (by norm_num),sixthDiverges (by norm_num)⟩
  exact sixthDiverges (x := 2) (by norm_num)
    (proposition_2_5_15 (innerOfConv t 2 (by simpa using hz)))

def evenWeighted (p x : ℝ) (n : ℕ) := (-1:ℝ)^n/(4^n*(n:ℝ)^p)*x^(2*n)

-- @270:35-66 EvenPowersWithAlternatingEndpoints
theorem example_4_5_5 (p : ℝ) :
    Radius (evenWeighted p) 2 ∧
    ∀ x, |x| = 2 → (seriesConv (evenWeighted p x) ↔ 0 < p) ∧
      (absolute (evenWeighted p x) ↔ 1 < p) ∧
      (Conditional (evenWeighted p x) ↔ 0 < p ∧ p ≤ 1) := by
  have m (x : ℝ) : evenWeighted p x = Power (fun n => (n:ℝ)^(-p)) (-x^2/4) := by
    ext n
    rw [evenWeighted,Power,p106_l65,div_pow,neg_pow,pow_mul,rpow_neg (Nat.cast_nonneg _)]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have k := weightedRadius (-p)
  refine ⟨⟨by norm_num,fun x h => ?_,fun x h => ?_⟩,fun x hx => ?_⟩
  · rw [m]; apply k.2.1; rw [abs_div,abs_neg,abs_pow]; norm_num; nlinarith [sq_abs x,abs_nonneg x]
  · rw [m]; apply k.2.2; rw [abs_div,abs_neg,abs_pow]; norm_num; nlinarith [sq_abs x]
  let f := Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.alternating
    (fun n => 1/idx n^p)
  have e : Tail (evenWeighted p x) 1 = fun n => -1*f n := by
    ext n
    have z : x^2 = 4 := by rw [← sq_abs,hx]; norm_num
    simp only [Tail,definition_2_1_14,evenWeighted,pow_mul,z,f,
      Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.alternating,idx,Nat.cast_add,Nat.cast_one,
      pow_succ]
    field_simp <;> ring
  have c : seriesConv (evenWeighted p x) ↔ 0 < p := by
    rw [proposition_2_5_6 1,e]
    refine Iff.trans ?_ (example_4_3_19 p).2.1
    constructor <;> rintro ⟨s,t⟩ <;> exact ⟨-s,by simpa [f,idx,Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.index] using! scaleOrdered (-1) t⟩
  have d : absolute (evenWeighted p x) ↔ 1 < p := by
    unfold absolute
    rw [proposition_2_5_6 1,show Tail (fun n => |evenWeighted p x n|) 1 = fun n => |f n| by
      ext n; change |Tail (evenWeighted p x) 1 n| = _; rw [e]; simp]
    exact (example_4_3_19 p).1
  exact ⟨c,d,by simp only [Conditional,definition_2_5_14,c,d,not_lt]⟩

def reciprocalPair (n : ℕ) := 1/(idx n*(idx n+1))

lemma logarithmPair (p : |x| < 1) :
    OrderedSum (fun n => x^2*(reciprocalPair n*x^n)) (x+log (1-x)*(1-x)) := by
  have t := (p591_l14 (abs_lt.mp p)).2
  have d := remainderOrdered t 1
  have k := (theorem_4_3_3 (scaleOrdered x t) d 1).2.2
  convert k using 1
  · ext n
    simp only [Pi.sub_apply,Tail,definition_2_1_14,reciprocalPair,idx,Nat.cast_add,Nat.cast_one,
      pow_succ]
    field_simp <;> ring
  · simp [prefixSum]; ring

-- @289:33-46 AbelEvaluationFromLogarithm
theorem exercise_4_5_29 : OrderedSum reciprocalPair 1 := by
  have k : Summable reciprocalPair := by
    apply Summable.of_nonneg_of_le (fun n => by unfold reciprocalPair idx; positivity) _ shiftedSquares
    intro n
    apply one_div_le_one_div_of_le (by unfold idx; positivity)
    nlinarith [idxPos n]
  obtain ⟨s,t⟩ := (nonnegBridge (x := reciprocalPair) (fun n => by unfold reciprocalPair idx; positivity)).mpr k
  have h := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (f := reciprocalPair) t
  have i : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have j : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using i.const_sub 1,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hx))
  have d := i.add ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp j)
  simp only [Function.comp_apply,rpow_one,add_zero] at d
  have u := (i.pow 2).mul h
  have e : s = 1 := by
    simp only [one_pow,one_mul] at u
    apply tendsto_nhds_unique u
    refine d.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
    have w : HasSum (fun n => reciprocalPair n*x^n) (∑' n, reciprocalPair n*x^n) := by
      apply Summable.hasSum
      apply absoluteBridge.mp
      apply majorize k
      filter_upwards with n
      have z : 0 ≤ reciprocalPair n := by unfold reciprocalPair idx; positivity
      rw [abs_mul,abs_of_nonneg z,abs_pow]
      exact mul_le_of_le_one_right z (pow_le_one₀ (abs_nonneg _) (abs_lt.mpr hx).le)
    exact theorem_4_3_2 (logarithmPair (abs_lt.mpr hx)) (scaleOrdered (x^2) w.tendsto_sum_nat)
  exact e ▸ t

abbrev IntegratedSincExpansion := @exercise_4_4_27_b -- 266:53-60
abbrev SineCoefficientsDivergeAtBothEnds := @example_4_5_1 -- 268:24-45
abbrev EvenPowersWithAlternatingEndpoints := @example_4_5_5 -- 270:35-66
abbrev AbelEvaluationFromLogarithm := @exercise_4_5_29 -- 289:33-46

end Trench.IntroductionToRealAnalysis.Chapter04
