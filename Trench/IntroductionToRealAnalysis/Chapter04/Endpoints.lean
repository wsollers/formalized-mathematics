import Trench.IntroductionToRealAnalysis.Chapter04.Powers
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Bruckner.ElementaryRealAnalysis.Chapter10.UniformPowers
import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExercises
import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExamples
import Bruckner.ElementaryRealAnalysis.Chapter10.PowerAlgebraExamples
import Bruckner.ElementaryRealAnalysis.Chapter10.BernsteinExamples
import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTestsBinomial
import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTestsPower
import Bruckner.ElementaryRealAnalysis.Chapter03.SummabilityMethodsAbel

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Set Filter Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open Bruckner.ElementaryRealAnalysis.Chapter09
open scoped Topology
variable {u v : ℕ → ℝ} {a x r R s : ℝ}

-- @267:26-268:16 CenteredRadiusTrichotomy
abbrev p267_l26 := Bruckner.ElementaryRealAnalysis.Chapter10.theorem_10_9
open Bruckner.ElementaryRealAnalysis.Chapter10 in
-- @279:52-85 LocalAnalyticDivision
theorem p279_l52 {f g : ℝ → ℝ} (hr : 0 < r) (hR : 0 < R)
    (hf : RepresentsOn u a f (Ioo (a-r) (a+r)))
    (hg : RepresentsOn v a g (Ioo (a-R) (a+R))) (hv : v 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ min r R ∧
      (∀ x ∈ Ioo (a-δ) (a+δ), g x ≠ 0) ∧
      RepresentsOn (LongDivision u v) a (fun x => f x/g x) (Ioo (a-δ) (a+δ)) := by
  have shift {t : ℝ} {w : ℕ → ℝ} {h : ℝ → ℝ} (e : min r R ≤ t)
      (k : RepresentsOn w a h (Ioo (a-t) (a+t))) :
      RepresentsOn w 0 (fun y => h (a+y)) (Ioo (-(min r R)) (min r R)) := by
    intro y hy
    have b := k (a+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    change OrderedSum (Power w (a+y-a)) (h (a+y)) at b
    change OrderedSum (Power w (y-0)) (h (a+y))
    simpa using b
  obtain ⟨δ,d,k,b,t⟩ := theorem_10_32 (lt_min hr hR)
    (shift (min_le_left _ _) hf) (shift (min_le_right _ _) hg) hv
  have l (x : ℝ) (hx : x ∈ Ioo (a-δ) (a+δ)) : x-a ∈ Ioo (-δ) δ :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨δ,d,k,fun x hx => ?_,fun x hx => ?_⟩
  · simpa using (b (x-a) (l x hx)).1
  · have z := t (x-a) (l x hx)
    change OrderedSum (Power (LongDivision u v) (x-a-0)) (f (a+(x-a))/g (a+(x-a))) at z
    change OrderedSum (Power (LongDivision u v) (x-a)) (f x/g x)
    simpa using z
-- @280:3-26 RecursiveQuotientCoefficients
abbrev p280_l03 := Bruckner.ElementaryRealAnalysis.Chapter10.p648_l10
-- @280:27-281:6 TangentThroughDegreeFive
abbrev example_4_5_13 := Bruckner.ElementaryRealAnalysis.Chapter10.exercise_10_6_4
-- @280:29-31 VanishingEvenTangentDerivatives
theorem p280_l29 (n : ℕ) : iteratedDeriv (2*n) tan 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2*n) tan 0
  simp [tan_neg,pow_mul] at h
  linarith
-- @283:15-24 ContinuityAtConvergentEndpoints
abbrev p283_l15 := @Bruckner.ElementaryRealAnalysis.Chapter10.theorem_10_11

lemma abelScale (e : R ≠ 0) {l : Filter ℝ}
    (p : Tendsto (fun x => (x-a)/R) l (𝓝[<] 1)) (h : OrderedSum (Power u R) s) :
    Tendsto (value u a) l (𝓝 s) := by
  have t := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt (f := Power u R) h).comp p
  exact t.congr' (Eventually.of_forall fun x => tsum_congr fun n => by
    change u n*R^n*((x-a)/R)^n = u n*(x-a)^n
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ e])
-- @283:25-33 AbelRightEndpoint
theorem theorem_4_5_12_a (p : 0 < R) (h : OrderedSum (Power u R) s) :
    Tendsto (value u a) (𝓝[<] (a+R)) (𝓝 s) := by
  refine abelScale p.ne' (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩) h
  · simpa [p.ne'] using
      ((show Continuous (fun x : ℝ => (x-a)/R) by fun_prop).continuousWithinAt
        (x := a+R) (s := Iio (a+R))).tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (div_lt_iff₀ p).mpr (by linarith [show x < a+R from hx])
-- @283:34-42 AbelLeftEndpoint
theorem theorem_4_5_12_b (p : 0 < R) (h : OrderedSum (Power u (-R)) s) :
    Tendsto (value u a) (𝓝[>] (a-R)) (𝓝 s) := by
  refine abelScale (neg_ne_zero.mpr p.ne') (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩) h
  · have t : Tendsto (fun x : ℝ => (x-a)/(-R)) (𝓝[>] (a-R)) (𝓝 ((a-R-a)/(-R))) :=
      (show Continuous (fun x : ℝ => (x-a)/(-R)) by fun_prop).continuousWithinAt
    rwa [show (a-R-a)/(-R) = 1 by field_simp; ring] at t
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (div_lt_iff_of_neg (neg_neg_of_pos p)).mpr (by linarith [show a-R < x from hx])
-- @283:43-284:79 AbelNormalizedLimit
abbrev p283_l43 := @Real.tendsto_tsum_powerSeries_nhdsWithin_lt
-- @284:3-40 AbelCenteredIdentity
theorem p284_l03 (h : OrderedSum u s) (e : |x| < 1) :
    let g := ∑' n, u n*x^n
    OrderedSum (fun n => prefixSum u (n+1)*x^n) (g/(1-x)) ∧
    OrderedSum (fun n => (prefixSum u (n+1)-s)*x^n) ((g-s)/(1-x)) := by
  intro g
  have t : seriesConv (Power u 1) := by rw [show Power u 1 = u by funext n; simp [Power,p106_l65]]; exact (show seriesConv u from ⟨s,h⟩)
  have a := example_4_5_11 (innerOfConv t) (by simpa using e) e
  refine ⟨a,?_⟩
  convert addOrdered a (scaleOrdered (-s) (p109_l17.2 _ e)) using 1
  · ext n; ring
  · dsimp [g]; ring
-- @285:3-14 ConverseToAbelFails
theorem example_4_5_16 : ¬seriesConv (fun n => (-1:ℝ)^n) ∧
    Tendsto (fun x : ℝ => 1/(1+x)) (𝓝[<] 1) (𝓝 (1/2)) := by
  refine ⟨noDecay (Eventually.of_forall fun i => by simp [abs_pow]),?_⟩
  have h : ContinuousAt (fun x : ℝ => 1/(1+x)) 1 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  simpa [one_add_one_eq_two] using (h.continuousWithinAt (s := Iio 1)).tendsto
-- @285:14-26 LogOnePlusSeries
theorem p285_l14 (p : |x| < 1) :
    OrderedSum (fun n => (-1:ℝ)^n*x^(n+1)/idx n) (log (1+x)) := by
  have k := (p591_l14 (x := -x) (abs_lt.mp (by rwa [abs_neg]))).2
  have l := scaleOrdered (-1) k
  simp only [sub_neg_eq_add,neg_one_mul,neg_neg] at l
  convert! l using 1
  funext n; rw [neg_pow x,pow_succ (-1:ℝ)]; unfold idx; ring
-- @285:20-26 LogTwoAlternatingValue
abbrev p285_l20_corrected := Bruckner.ElementaryRealAnalysis.Chapter09.p560_l43
-- @285:20-26 ReversedLogarithmicSignAtOne
theorem p285_l20_counterexample :
    OrderedSum (fun n => (-1:ℝ)^(n+1)/idx n) (-(log 2)) ∧
    ¬OrderedSum (fun n => (-1:ℝ)^(n+1)/idx n) (log 2) := by
  have t : OrderedSum (fun n => (-1:ℝ)^(n+1)/idx n) (-(log 2)) := by
    simpa [idx,pow_succ,neg_div] using scaleOrdered (-1) p285_l20_corrected.2
  exact ⟨t,fun h => by linarith [theorem_4_3_2 t h,log_pos (by norm_num : (1:ℝ) < 2)]⟩

-- @285:91-95 EndpointAbsoluteSymmetry
theorem exercise_4_5_1 (u : ℕ → ℝ) (R : ℝ) : absolute (Power u (-R)) ↔ absolute (Power u R) := by
  simp [absolute,Power,p106_l65,abs_mul,abs_pow]
-- @286:20-23 ReciprocalDiagonalInfiniteRadius
abbrev exercise_4_5_2_e := Bruckner.ElementaryRealAnalysis.Chapter10.example_10_6
-- @286:31-33 ZeroRationalMultiplier
theorem exercise_4_5_4_counterexample :
    Radius (Power (fun _ => 1)) 1 ∧ entire (Power (fun _ => 1*0)) := by
  unfold Power p106_l65
  refine ⟨by simpa using p109_l17.1,fun x => absoluteBridge.mpr ?_⟩
  simp [Power,p106_l65]
-- @286:48-61 SubstitutionOfPositivePower
theorem exercise_4_5_6 {k : ℕ} (hk : 0 < k) (h : Radius (Power u) R)
    (e : 0 ≤ r) (z : r^k = R) : Radius (fun x n => u n*x^(k*n)) r := by
  simp_rw [pow_mul]
  refine ⟨e,fun x hx => h.2.1 (x^k) ?_,fun x hx => h.2.2 (x^k) ?_⟩
  · rw [abs_pow,← z]; exact pow_lt_pow_left₀ hx (abs_nonneg _) hk.ne'
  · rw [abs_pow,← z]; exact pow_lt_pow_left₀ hx e hk.ne'
-- @286:48-61 PositivePowerSubstitutionPreservesEntireConvergence
theorem p286_l48 {k : ℕ} (hk : 0 < k) (h : entire (Power u)) :
    entire (fun x n => u n*x^(k*n)) := by
  intro x
  simpa only [Power,p106_l65,pow_mul] using! h (x^k)
-- @286:68-70 LogCoefficientRadius
theorem exercise_4_5_8_a : Radius (Power (fun n => log n)) 1 := by
  have e (x) : seriesConv (Power (fun n => log n) x) ↔ |x| < 1 := by
    rw [proposition_2_5_6 2]
    exact Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_3_b x
  refine ⟨zero_le_one,fun x hx => ?_,fun x hx h => hx.not_ge ((e x).mp h).le⟩
  obtain ⟨y,l,p⟩ := exists_between hx
  have h : |y| = y := abs_of_pos ((abs_nonneg _).trans_lt l)
  exact innerOfConv ((e y).mpr (by rwa [h])) x (by rwa [h])
open Bruckner.ElementaryRealAnalysis.Chapter02 in
-- @287:3-13 RootLowerBoundFromRatio
theorem exercise_4_5_9_a (u : ℕ → ℝ) (h : ∀ᶠ n in atTop, u n ≠ 0) :
    seqLower (fun n => |u (n+1)/u n|) ≤ seqLower (fun n => |u n|^(1/(n:ℝ))) :=
  (Bruckner.ElementaryRealAnalysis.Chapter10.note_250 u h).1
open Bruckner.ElementaryRealAnalysis.Chapter02 in
-- @287:14-21 RootUpperBoundFromRatio
theorem exercise_4_5_9_b (u : ℕ → ℝ) (h : ∀ᶠ n in atTop, u n ≠ 0) :
    seqUpper (fun n => |u n|^(1/(n:ℝ))) ≤ seqUpper (fun n => |u (n+1)/u n|) :=
  (Bruckner.ElementaryRealAnalysis.Chapter10.note_250 u h).2.2
-- @287:22-22 RatioDeterminesRootRadius
abbrev p287_l22 := @Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_25_e
-- @566:85-85 GaussianCoefficientIdentification
abbrev answer_4_5_12 := Bruckner.ElementaryRealAnalysis.Chapter10.exercise_10_5_7_b
-- @288:3-14 ArctangentAndSixthTurn
theorem p288_l03 (h : |x| < 1) :
    OrderedSum (fun n => (-1:ℝ)^n*x^(2*n+1)/↑(2*n+1)) (arctan x) ∧
    OrderedSum (fun n => (-1:ℝ)^n*(√3)⁻¹^(2*n+1)/↑(2*n+1)) (π/6) := by
  refine ⟨(Real.hasSum_arctan (by rwa [Real.norm_eq_abs])).tendsto_sum_nat,?_⟩
  rw [← arctan_inv_sqrt_three]
  apply HasSum.tendsto_sum_nat
  apply Real.hasSum_arctan
  rw [Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity)]
  exact inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))
-- @567:13-23 HyperbolicSeriesValues
theorem answer_4_5_22 (x : ℝ) :
    OrderedSum (fun n => x^(2*n)/(2*n).factorial) (cosh x) ∧
    OrderedSum (fun n => x^(2*n+1)/(2*n+1).factorial) (sinh x) :=
  ⟨(hasSum_cosh x).tendsto_sum_nat,(hasSum_sinh x).tendsto_sum_nat⟩

-- @567:70-70 TelescopingValue
abbrev answer_4_5_29 := exercise_2_5_3_d

-- @289:64-72 WeightedTailBoundByDiscreteParts
theorem hint_4_5_31_a {ε : ℝ} {m n : ℕ} (p : 0 < ε) (h : m ≤ n)
    (w : ∀ k ≥ m, |∑ i ∈ Finset.Icc m k, u i| < ε) (e : x ∈ Icc (0:ℝ) 1) :
    |∑ i ∈ Finset.Icc m n, u i*x^i| < 2*ε := by
  have t (k : ℕ) (a : m ≤ k) :
      |(∑ i ∈ Finset.Icc m k, u i*x^i) - (∑ i ∈ Finset.Icc m k, u i)*x^k| ≤
        ε*(x^m-x^k) := by
    induction k, a using Nat.le_induction with
    | base => simp
    | succ k a ih =>
      rw [Finset.sum_Icc_succ_top (a.trans (Nat.le_succ k)),
        Finset.sum_Icc_succ_top (a.trans (Nat.le_succ k))]
      have j := pow_le_pow_of_le_one e.1 e.2 (Nat.le_succ k)
      have v : |(∑ i ∈ Finset.Icc m k, u i)*(x^k-x^(k+1))| ≤ ε*(x^k-x^(k+1)) := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr j)]
        exact mul_le_mul_of_nonneg_right (w k a).le (sub_nonneg.mpr j)
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp ih).1,(abs_le.mp ih).2,(abs_le.mp v).1,(abs_le.mp v).2]
  have v := mul_le_mul_of_nonneg_right (w n h).le (pow_nonneg e.1 n)
  have k : |(∑ i ∈ Finset.Icc m n, u i)*x^n| ≤ ε*x^n := by
    rwa [abs_mul,abs_of_nonneg (pow_nonneg e.1 n)]
  have a := t n h
  rw [abs_lt]
  constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp k).1,(abs_le.mp k).2,
    mul_le_of_le_one_right p.le (pow_le_one₀ e.1 e.2 (n := m))]

-- @289:60-73 UniformAbelOnClosedUnitInterval
theorem exercise_4_5_31_a (h : OrderedSum u s) :
    ∃ f, UniformSeriesOn (fun n x => u n*x^n) f (Icc 0 1) := by
  refine (theorem_9_14 _ _).mpr fun ε he => ?_
  obtain ⟨N,t⟩ := theorem_4_3_5.mp ⟨s,h⟩ (ε/2) (half_pos he)
  refine ⟨N,fun m hm n hn x hx => ?_⟩
  have a (k : ℕ) (hk : m ≤ k) : |∑ i ∈ Finset.Icc m k, u i| < ε/2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc]; exact t m hm _ (by omega)
  exact (hint_4_5_31_a (half_pos he) hn a hx).trans_eq (by ring)
-- @290:3-5 NormalizedAbelByContinuity
theorem exercise_4_5_31_b (h : OrderedSum u s) :
    ∃ f, UniformSeriesOn (fun n x => u n*x^n) f (Icc 0 1) ∧
      f 1 = s ∧ Tendsto f (𝓝[<] 1) (𝓝 s) := by
  obtain ⟨f,e⟩ := exercise_4_5_31_a h
  have p : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have k : f 1 = s := tendsto_nhds_unique (e.tendsto_at p) (by
    change OrderedSum (fun n => u n*1^n) s; simpa using h)
  refine ⟨f,e,k,?_⟩
  rw [← k]
  exact (corollary_9_23 e (by intro n; fun_prop) 1 p).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      (fun _ hx => ⟨hx.1.le,hx.2.le⟩)))
-- @290:6-25 AbelProductByEndpointContinuity
theorem exercise_4_5_32 {b c : ℝ} (h : OrderedSum u a) (k : OrderedSum v b)
    (j : OrderedSum (Convolution u v) c) : a*b = c := by
  obtain ⟨f,u₁,_,t⟩ := exercise_4_5_31_b h
  obtain ⟨g,v₁,_,l⟩ := exercise_4_5_31_b k
  obtain ⟨w,w₁,_,m⟩ := exercise_4_5_31_b j
  refine tendsto_nhds_unique ((t.mul l).congr' ?_) m
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have p : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have s : seriesConv (Power u 1) := by
    rw [show Power u 1 = u by funext n; simp [Power,p106_l65]]; exact (show seriesConv u from ⟨a,h⟩)
  have ax : absolute (Power u x) := innerOfConv s x (by simpa [abs_of_pos hx.1] using hx.2)
  have prod := theorem_2_6_5 (x := Power u x) (y := Power v x)
    (u₁.tendsto_at p) (v₁.tendsto_at p) (.inl ax)
  rw [← powerProduct] at prod
  exact theorem_4_3_2 prod (w₁.tendsto_at p)

abbrev CenteredRadiusTrichotomy := @p267_l26 -- 267:26-268:16
abbrev LocalAnalyticDivision := @p279_l52 -- 279:52-85
abbrev RecursiveQuotientCoefficients := @p280_l03 -- 280:3-26
abbrev TangentThroughDegreeFive := @example_4_5_13 -- 280:27-281:6
abbrev VanishingEvenTangentDerivatives := @p280_l29 -- 280:29-31
abbrev ContinuityAtConvergentEndpoints := @p283_l15 -- 283:15-24
abbrev AbelRightEndpoint := @theorem_4_5_12_a -- 283:25-33
abbrev AbelLeftEndpoint := @theorem_4_5_12_b -- 283:34-42
abbrev AbelNormalizedLimit := @p283_l43 -- 283:43-284:79
abbrev AbelCenteredIdentity := @p284_l03 -- 284:3-40
abbrev ConverseToAbelFails := @example_4_5_16 -- 285:3-14
abbrev LogOnePlusSeries := @p285_l14 -- 285:14-26
abbrev LogTwoAlternatingValue := @p285_l20_corrected -- 285:20-26
abbrev ReversedLogarithmicSignAtOne := @p285_l20_counterexample -- 285:20-26
abbrev EndpointAbsoluteSymmetry := @exercise_4_5_1 -- 285:91-95
abbrev ReciprocalDiagonalInfiniteRadius := @exercise_4_5_2_e -- 286:20-23
abbrev ZeroRationalMultiplier := @exercise_4_5_4_counterexample -- 286:31-33
abbrev SubstitutionOfPositivePower := @exercise_4_5_6 -- 286:48-61
abbrev PositivePowerSubstitutionPreservesEntireConvergence := @p286_l48 -- 286:48-61
abbrev LogCoefficientRadius := @exercise_4_5_8_a -- 286:68-70
abbrev RootLowerBoundFromRatio := @exercise_4_5_9_a -- 287:3-13
abbrev RootUpperBoundFromRatio := @exercise_4_5_9_b -- 287:14-21
abbrev RatioDeterminesRootRadius := @p287_l22 -- 287:22-22
abbrev GaussianCoefficientIdentification := @answer_4_5_12 -- 566:85-85
abbrev ArctangentAndSixthTurn := @p288_l03 -- 288:3-14
abbrev HyperbolicSeriesValues := @answer_4_5_22 -- 567:13-23
abbrev TelescopingValue := @answer_4_5_29 -- 567:70-70
abbrev WeightedTailBoundByDiscreteParts := @hint_4_5_31_a -- 289:64-72
abbrev UniformAbelOnClosedUnitInterval := @exercise_4_5_31_a -- 289:60-73
abbrev NormalizedAbelByContinuity := @exercise_4_5_31_b -- 290:3-5
abbrev AbelProductByEndpointContinuity := @exercise_4_5_32 -- 290:6-25

end Trench.IntroductionToRealAnalysis.Chapter04
