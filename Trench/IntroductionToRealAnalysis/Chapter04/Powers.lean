import Trench.IntroductionToRealAnalysis.Chapter04.FunctionSeries
import Trench.IntroductionToRealAnalysis.Chapter02.EndpointTaylor
import Trench.IntroductionToRealAnalysis.Chapter02.SeriesModels
import Trench.IntroductionToRealAnalysis.Chapter02.Convolution
import Lebl.BasicAnalysis1.Chapter06.Series
import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTestsEndpoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology ENNReal
variable {u v : ℕ → ℝ} {a x y r R : ℝ}

-- @267:6-13 CenteredPowerTerms
def definition_4_5_1 (u : ℕ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) := u n*(x-a)^n
-- @267:14-21 ReciprocalUpperRootRate
abbrev p267_l14 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_25_g
-- @267:34-39 AbsoluteAtRadiusGivesClosedUniformMajorant
theorem p267_l34 (p : 0 ≤ r) (h : absolute (Power u r)) (a : ℝ) :
    strongAbs (definition_4_5_1 u a) (Icc (a-r) (a+r)) := by
  apply byMajorant (absoluteBridge.mp h).abs
  intro n x hx
  have e : |x-a| ≤ r := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  simp only [definition_4_5_1,Power,p106_l65,abs_mul,abs_pow,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) e _) (abs_nonneg _)
-- @267:22-23 PowerSeriesOnlyAtCenter
theorem theorem_4_5_2_a (h : rootRate u = ⊤) : seriesConv (Power u x) ↔ x = 0 :=
  ⟨fun s => by_contra fun p => ((proposition_2_6_11 u).1 h).2.2 x (abs_pos.mpr p) s,
    fun e => e.symm ▸ ⟨_,(p106_l73 u).2⟩⟩

lemma uniformPowers (h : inside u R) (hr : 0 ≤ r) (e : r < R) (a : ℝ) :
    strongAbs (definition_4_5_1 u a) (Icc (a-r) (a+r)) := by
  obtain ⟨s,t⟩ := p241_l03 (a := a) h hr e
  exact byMajorant s (fun n x hx => by simpa [Real.norm_eq_abs] using! t n x hx)
-- @267:24-25 EntireSeriesOnBoundedSets
theorem theorem_4_5_2_b (h : rootRate u = 0) :
    entire (Power u) ∧ ∀ a : ℝ, ∀ S : Set ℝ, (∃ r : ℝ, ∀ x ∈ S, |x-a| ≤ r) →
      strongAbs (definition_4_5_1 u a) S := by
  have t := (proposition_2_6_11 u).2.1 h
  refine ⟨t,fun a S ⟨r,hr⟩ => ?_⟩
  obtain ⟨s,k⟩ := p241_l03 (a := a) (u := u) (fun z _ => t z) (abs_nonneg r) (lt_add_one |r|)
  apply byMajorant s
  intro n x hx
  have e := abs_le.mp ((hr x hx).trans (le_abs_self r))
  simpa [Real.norm_eq_abs] using! k n x ⟨by linarith [e.1],by linarith [e.2]⟩
-- @267:26-268:16 FiniteRadiusInteriorAndExterior
theorem theorem_4_5_2_c (p : 0 < R) (e : rootRate u = R) :
    Radius (Power u) (1/R) ∧ ∀ a : ℝ, ∀ S : Set ℝ, IsClosed S →
      S ⊆ Ioo (a-1/R) (a+1/R) → strongAbs (definition_4_5_1 u a) S := by
  have h := (proposition_2_6_11 u).2.2 R p e
  refine ⟨h,fun a S hc hs => ?_⟩
  rcases S.eq_empty_or_nonempty with z|ne
  · subst S; exact byMajorant (M := fun _ => 0) summable_zero (by simp)
  have k := isCompact_Icc.of_isClosed_subset hc (hs.trans Ioo_subset_Icc_self)
  obtain ⟨x,hx,w⟩ := k.exists_isMaxOn ne
    (show ContinuousOn (fun y : ℝ => |y-a|) S by fun_prop)
  have q : |x-a| < 1/R := abs_lt.mpr (by
    obtain ⟨l,m⟩ := hs hx; constructor <;> linarith)
  obtain ⟨f,t⟩ := uniformPowers h.2.1 (abs_nonneg _) q a
  exact ⟨f,t.mono fun y hy => by
    obtain ⟨l,m⟩ := abs_le.mp (show |y-a| ≤ |x-a| from w hy)
    exact ⟨by linarith,by linarith⟩⟩
-- @267:29-32 AllBoundaryPairings
abbrev p267_l29 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_25_h
-- @267:33-34 ConstantTermAtCenter
abbrev p267_l33 := p106_l73
-- @268:17-23 RadiusFromOrderedDomain
abbrev p268_l17 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_25_c
-- @268:46-64 LogarithmicBoundaryAsymmetry
abbrev example_4_5_2 := example_2_6_8
-- @269:5-64 ExtendedCoefficientRatioRadius
abbrev theorem_4_5_3 := @exercise_2_6_9
-- @270:3-19 EntireFactorialDenominator
theorem example_4_5_3 : entire (Power expCoeff) ∧
    ∀ r : ℝ, 0 ≤ r → strongAbs (fun k x => x^k/k.factorial) (Icc (-r) r) := by
  refine ⟨fun x => ?_,fun r hr => ?_⟩
  · unfold Power p106_l65
    simpa [expCoeff,div_eq_mul_inv,mul_comm] using (example_2_6_7 x).1
  · apply byMajorant (summable_pow_div_factorial r)
    intro k x hx
    rw [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) k)
      (Nat.cast_nonneg _)
-- @270:20-34 FactorialNumeratorRadiusZero
abbrev example_4_5_4 := exercise_2_6_5_c
-- @270:70-271:46 TermwisePowerDerivative
abbrev theorem_4_5_4 := @corollary_6_2_13
-- @271:9-46 DifferentiationPreservesRadius
abbrev p271_l09 := p242_l30
-- @271:48-272:34 AllPowerDerivatives
abbrev theorem_4_5_5 := @p241_l69
-- @271:48-272:34 UniformHigherDerivativeSeries
abbrev p271_l48 := @p240_l144
-- @272:35-67 DifferentiatedGeometric
abbrev example_4_5_6 := @example_6_2_15

lemma derivativeCoefficient (u : ℕ → ℝ) (k n : ℕ) :
    (dc^[k] u) n * n.factorial = ((n+k).factorial:ℝ)*u (n+k) := by
  induction k generalizing n with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply',dc,show n+k.succ = n+1+k by omega,← ih]
    simp [idx,Nat.factorial_succ]; ring
-- @272:3-34 ShiftedDerivativeCoefficients
theorem p272_l03 (u : ℕ → ℝ) (k n : ℕ) :
    (dc^[k] u) n = ((n+k).factorial:ℝ)/n.factorial*u (n+k) := by
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  exact derivativeCoefficient u k n
-- @273:29-42 RecoverCoefficientsAtCenter
theorem corollary_4_5_6 (h : inside u R) (p : 0 < R) (a : ℝ) (n : ℕ) :
    iteratedDeriv n (value u a) a = (n.factorial:ℝ)*u n := by
  rw [(p241_l69 h a n).1 (show a ∈ Ioo (a-R) (a+R) by constructor <;> linarith),
    centerValue,p272_l03]
  simp
-- @273:43-274:6 CoefficientsUniqueNearCenter
theorem corollary_4_5_7 (h : inside u R) (k : inside v R) (p : 0 < R)
    (e : value u a =ᶠ[𝓝 a] value v a) : u = v := by
  ext n
  have t := e.iteratedDeriv_eq n
  rw [corollary_4_5_6 h p,corollary_4_5_6 k p] at t
  exact mul_left_cancel₀ (by positivity : (n.factorial:ℝ) ≠ 0) t

-- @274:9-27 OrientedPowerIntegralBetweenPoints
theorem theorem_4_5_8 (h : inside u R) (hx : |x-a| < R) (hy : |y-a| < R) :
    OrderedSum (fun n => u n/idx n*((y-a)^(n+1)-(x-a)^(n+1)))
      (Lebl.BasicAnalysis1.Chapter05.area (value u a) x y) := by
  have t := (theorem_4_3_3 (corollary_6_2_12 h hy).2.2 (corollary_6_2_12 h hx).2.2 1).2.2
  let I := Ioo (a-R) (a+R)
  have mem (z : ℝ) : |z-a| < R ↔ z ∈ I := by
    rw [abs_lt]; unfold I; simp only [mem_Ioo]; constructor <;> rintro ⟨l,r⟩ <;>
      constructor <;> linarith
  have p : a ∈ I := (mem a).mp (by simpa using (abs_nonneg _).trans_lt hx)
  have d : Lebl.BasicAnalysis1.Chapter04.DerivativesOn (value (ic u) a) (value u a) I := by
    intro z hz
    have q := (corollary_6_2_13 (icInside h) ((mem z).mpr hz)).1
    rw [dcIc] at q
    exact q.hasDerivWithinAt
  have eq := fun {c z} (hc : c ∈ I) (hz : z ∈ I) =>
    p240_l03 ordConnected_Ioo d (proposition_6_2_11 h a).2 hc hz
  have l := (mem x).mp hx
  have m := (mem y).mp hy
  have j : Lebl.BasicAnalysis1.Chapter05.area (value u a) x y =
      Lebl.BasicAnalysis1.Chapter05.area (value u a) a y -
        Lebl.BasicAnalysis1.Chapter05.area (value u a) a x := by
    linarith [eq p l,eq p m,eq l m]
  rw [j]
  simpa [Pi.sub_def,mul_sub] using t
-- @274:28-274:47 FormalTaylorCoefficients
abbrev p274_l28 := Chapter02.jet
-- @274:48-275:4 FlatTaylorFailure
abbrev p274_l48 := Chapter02.exercise_2_5_1
-- @275:5-11 LagrangeRemainderCorrected
abbrev p275_l05_corrected := @Chapter02.theorem_2_5_4
-- @275:5-11 QuadraticRemainderRequiresSecondPower
theorem p275_l05_counterexample :
    let f := fun x : ℝ => x^2
    ∀ c : ℝ, f 2-Chapter02.p108_l19 f 1 0 2 ≠
      iteratedDeriv 2 f c / (2:ℕ).factorial * (2-0:ℝ)^(1-1:ℕ) := by
  intro f c
  have d : deriv f = fun x => 2*x := by
    ext x
    unfold f; simp
  have e : iteratedDeriv 2 f c = 2 := by
    rw [iteratedDeriv_succ',iteratedDeriv_one,d]
    simpa using ((hasDerivAt_id' c).const_mul 2).deriv
  rw [(Chapter02.p108_l27 f 1 0).1]
  have v : f 0 = 0 := by simp [f]
  have w : f 2 = 4 := by norm_num [f]
  norm_num [Chapter02.p107_l35,Chapter02.jet,Finset.sum_range_succ,iteratedDeriv_one,
    iteratedDeriv_zero,e,d,Nat.factorial,v,w]

-- @275:11-26 TaylorValueExactlyWhenRemaindersVanish
theorem p275_l11 {f : ℝ → ℝ} {c : ℕ → ℝ}
    (e : ∀ n, f x-Chapter02.p108_l19 f n a x =
      iteratedDeriv (n+1) f (c n)/(n+1).factorial*(x-a)^(n+1)) :
    OrderedSum (Power (Chapter02.jet f a) (x-a)) (f x) ↔
      Lim (fun n => iteratedDeriv (n+1) f (c n)/(n+1).factorial*(x-a)^(n+1)) 0 := by
  let s := prefixSum (Power (Chapter02.jet f a) (x-a))
  have k (n : ℕ) : Chapter02.p108_l19 f n a x = s (n+1) := by
    rw [(Chapter02.p108_l27 f n a).1]; rfl
  simp_rw [← e,k]
  rw [p087_l38]
  constructor
  · intro t
    simpa [s] using t.const_sub (f x)
  intro t
  simpa [s] using t.const_sub (f x)
-- @275:27-49 TaylorSeriesUniformCriterion
theorem theorem_4_5_9 {I : Set ℝ} {f : ℝ → ℝ} {M : ℕ → ℝ}
    (s : I.OrdConnected) (ha : a ∈ I) (hr : 0 ≤ r)
    (d : ∀ n, ∀ x ∈ I, Chapter02.p082_l40 (n+1) f x)
    (b : ∀ᶠ n in atTop, ∀ x ∈ I, |iteratedDeriv n f x| ≤ M n)
    (t : Lim (fun n => r^n/n.factorial*M n) 0) :
    UC (fun n => Chapter02.p108_l19 f n a) f (I ∩ Icc (a-r) (a+r)) := by
  apply smallOn (t.comp (tendsto_add_atTop_nat 1))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually b] with n bn x hx
  simp only [Function.comp_apply]
  have u := bn a ha
  have hp := (abs_nonneg _).trans u
  by_cases e : a = x
  · subst x; rw [Chapter02.p108_l19,taylorWithinEval_self,sub_self,abs_zero]; positivity
  obtain ⟨z,hz,h⟩ := Chapter02.theorem_2_5_4 (n := n) e
    (fun y hy => d n y (s.uIcc_subset ha hx.1 hy))
  rw [abs_sub_comm,h,abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1).factorial)]
  have l : |x-a| ≤ r := abs_le.mpr (by obtain ⟨i,j⟩ := hx.2; constructor <;> linarith)
  rw [show r^(n+1)/↑(n+1).factorial*M (n+1) = M (n+1)/↑(n+1).factorial*r^(n+1) by ring]
  exact mul_le_mul (div_le_div_of_nonneg_right (bn z (s.uIcc_subset ha hx.1 (uIoo_subset_uIcc_self hz)))
    (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) l _) (by positivity) (by positivity)

-- @275:50-276:7 SineJetsAndUnitDerivativeMagnitudes
theorem p275_l50 (n : ℕ) :
    iteratedDeriv (2*n) sin 0 = 0 ∧ iteratedDeriv (2*n+1) sin 0 = (-1:ℝ)^n ∧
    p246_l35 univ (iteratedDeriv n sin) = 1 := by
  have k (f : ℝ → ℝ) (h : ∀ x, |f x| ≤ 1) (x : ℝ) (e : f x = 1) (m : ℕ) :
      p246_l35 univ ((-1)^m * f) = 1 := by
    refine le_antisymm (mag_le fun y _ => ?_) ?_
    · simpa [Real.enorm_eq_ofReal_abs,abs_mul,abs_pow] using ENNReal.ofReal_le_ofReal (h y)
    · simpa [Real.enorm_eq_ofReal_abs,abs_mul,abs_pow,e] using
        at_le_mag (mem_univ x) ((-1)^m*f)
  refine ⟨by simp [Real.iteratedDeriv_even_sin],by simp [Real.iteratedDeriv_odd_sin],?_⟩
  rcases Nat.even_or_odd n with ⟨m,w⟩|⟨m,w⟩
  · rw [w,← two_mul,Real.iteratedDeriv_even_sin]
    exact k sin abs_sin_le_one _ sin_pi_div_two m
  · rw [w,Real.iteratedDeriv_odd_sin]
    exact k cos abs_cos_le_one _ cos_zero m

lemma trigUniform (r : ℝ) (p : 0 ≤ r) (j : ℕ) :
    strongAbs (fun n x => (-1:ℝ)^n*x^(2*n+j)/(2*n+j).factorial) (Icc (-r) r) := by
  apply byMajorant ((summable_pow_div_factorial r).comp_injective
    (show Function.Injective (fun n : ℕ => 2*n+j) by intro m n h; dsimp at h; omega))
  intro n x hx
  simp only [Function.comp_apply,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*n+j).factorial)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) _) (by positivity)
-- @275:50-276:26 TrigonometricMaclaurinUniform
theorem example_4_5_8 (r : ℝ) (p : 0 ≤ r) :
    Bruckner.ElementaryRealAnalysis.Chapter09.UniformSeriesOn
      (fun n x => (-1:ℝ)^n*x^(2*n+1)/(2*n+1).factorial) sin (Icc (-r) r) ∧
    Bruckner.ElementaryRealAnalysis.Chapter09.UniformSeriesOn
      (fun n x => (-1:ℝ)^n*x^(2*n)/(2*n).factorial) cos (Icc (-r) r) := by
  obtain ⟨f,h⟩ := (exercise_4_4_20_b (trigUniform r p 1)).1
  obtain ⟨g,k⟩ := (exercise_4_4_20_b (trigUniform r p 0)).1
  exact ⟨h.congr_right fun x hx => tendsto_nhds_unique (h.tendsto_at hx)
    (hasSum_sin x).tendsto_sum_nat,k.congr_right fun x hx =>
      tendsto_nhds_unique (k.tendsto_at hx) (hasSum_cos x).tendsto_sum_nat⟩
-- @272:68-273:27 SineCosineDifferentialSystem
theorem example_4_5_7 (x : ℝ) :
    OrderedSum (fun n => (-1:ℝ)^n*x^(2*n+1)/(2*n+1).factorial) (sin x) ∧
    OrderedSum (fun n => (-1:ℝ)^n*x^(2*n)/(2*n).factorial) (cos x) ∧
    HasDerivAt sin (cos x) x ∧ HasDerivAt cos (-sin x) x :=
  ⟨(hasSum_sin x).tendsto_sum_nat,(hasSum_cos x).tendsto_sum_nat,hasDerivAt_sin x,hasDerivAt_cos x⟩

-- @273:4-9 MissingDoubleExponentExceedsCosineAtNegativeOne
theorem p273_l04_counterexample :
    ¬OrderedSum (fun n => (-1:ℝ)^n*(-1:ℝ)^n/(2*n).factorial) (cos (-1)) := by
  intro t
  let g := fun n : ℕ => (-1:ℝ)^n*(-1:ℝ)^n/(2*n).factorial
  have p (n : ℕ) : 0 ≤ g n := div_nonneg (mul_self_nonneg _) (by positivity)
  have h := ((p092_l30 p).2.1 _ t).1 (mem_range_self 2)
  have k : prefixSum g 2 = 3/2 := by
    norm_num [prefixSum,g,Finset.sum_range_succ,Nat.factorial]
  rw [k] at h
  exact (cos_le_one (-1)).not_gt (lt_of_lt_of_le (by norm_num) h)

-- @276:27-41 ExponentialMaclaurinUniform
abbrev example_4_5_9 := example_4_4_18
-- @277:61-83 PowerSeriesLinearity
theorem theorem_4_5_10 (h : inside u R) (k : inside v R) (e : |x-a| < R) (s t : ℝ) :
    OrderedSum (Power (fun n => s*u n+t*v n) (x-a)) (s*value u a x+t*value v a x) := by
  unfold Power p106_l65
  simpa [Power,p106_l65,Pi.add_def,add_mul,mul_assoc] using
    addOrdered (scaleOrdered s (p240_l142 h e).2) (scaleOrdered t (p240_l142 k e).2)
-- @278:3-35 PowerSeriesConvolution
theorem theorem_4_5_11 (h : inside u R) (k : inside v R) (e : |x-a| < R) :
    absolute (Power (Convolution u v) (x-a)) ∧
    OrderedSum (Power (Convolution u v) (x-a)) (value u a x*value v a x) := by
  rw [powerProduct]
  exact theorem_4_3_29 (h _ e) (k _ e) (p240_l142 h e).2 (p240_l142 k e).2
-- @278:36-62 PartialSumsAsPowerCoefficients
theorem example_4_5_11 (h : inside u R) (e : |x| < R) (p : |x| < 1) :
    OrderedSum (fun n => prefixSum u (n+1)*x^n) ((∑' n, u n*x^n)/(1-x)) := by
  have t := theorem_2_6_5 (absoluteBridge.mp (h _ e)).hasSum.tendsto_sum_nat
    (p109_l17.2 _ p) (.inl (h _ e))
  have k := powerProduct u (fun _ => 1) x
  have eq : (fun n => prefixSum u (n+1)*x^n) = Convolution (Power u x) (fun i => x^i) := by
    convert! k using 1
    · funext n; simp [Power,p106_l65,Convolution,p104_l38,prefixSum]
    · congr 1; funext n; simp [Power,p106_l65]
  rw [eq,div_eq_mul_inv]; rw [one_div] at t; exact t
-- @282:3-283:13 ExponentialReciprocal
theorem example_4_5_15 (x : ℝ) :
    OrderedSum (fun n => (-1:ℝ)^n*x^n/n.factorial) (exp x)⁻¹ := by
  have h := (example_2_6_7 (-x)).2
  rw [exp_neg] at h
  convert! h using 1
  funext n; rw [neg_pow x]

-- @286:25-27 BoundedEvaluationGivesInteriorConvergence
theorem exercise_4_5_3_a (h : bounded (Power u r)) (e : |x-a| < r) : absolute (Power u (x-a)) := by
  have p := (abs_nonneg _).trans_lt e
  have q : |(x-a)/r| < 1 := by rwa [abs_div,abs_of_pos p,div_lt_iff₀ p,one_mul]
  unfold Power p106_l65
  simpa [Power,p106_l65,mul_assoc,← mul_pow,mul_div_cancel₀ _ p.ne'] using
    boundedProduct h (p109_l17.1.2.1 _ q)
-- @286:28-30 UnboundedEvaluationOutsideRadius
theorem exercise_4_5_3_b (h : Radius (Power u) R) (e : R < |x-a|) : ¬bounded (Power u (x-a)) := by
  intro t
  obtain ⟨z,l,m⟩ := exists_between e
  have p := h.1.trans_lt l
  have b : bounded (Power u |x-a|) := by
    obtain ⟨B,g⟩ := t
    exact ⟨B,fun n => by simpa [Power,p106_l65,abs_mul,abs_pow] using g n⟩
  exact h.2.2 z (by rwa [abs_of_pos p]) (proposition_2_5_15 (by
    simpa using exercise_4_5_3_a b (x := z) (a := 0) (by simpa [abs_of_pos p] using m)))
-- @286:62-65 InfiniteRatioZeroRadius
theorem exercise_4_5_7_a (h : ∀ᶠ n in atTop, u n ≠ 0) (t : Tendsto (ratio u) atTop atTop) :
    Radius (Power u) 0 := (theorem_4_5_3 h).1 t
-- @286:66-67 ZeroRatioInfiniteRadius
theorem exercise_4_5_7_b (h : ∀ᶠ n in atTop, u n ≠ 0) (t : Lim (ratio u) 0) :
    entire (Power u) := (theorem_4_5_3 h).2.1 t
-- @287:91-92 IntegratePowerSeriesExercise
abbrev exercise_4_5_15 := @theorem_4_5_8
-- @288:15-31 PowerSeriesAntiderivative
theorem exercise_4_5_18 {f : ℝ → ℝ} (h : inside u R) (e : |x-a| < R)
    (d : ∀ y ∈ Ioo (a-R) (a+R), HasDerivAt f (value u a y) y) :
    OrderedSum (fun k => u k/idx k*(x-a)^(k+1)) (f x-f a) := by
  have p := (abs_nonneg _).trans_lt e
  have ha : a ∈ Ioo (a-R) (a+R) := by constructor <;> linarith
  have hx : x ∈ Ioo (a-R) (a+R) := by obtain ⟨l,r⟩ := abs_lt.mp e; constructor <;> linarith
  rw [p240_l03 ordConnected_Ioo (fun y hy => (d y hy).hasDerivWithinAt)
    (proposition_6_2_11 h a).2 ha hx,add_sub_cancel_left]
  exact (corollary_6_2_12 h e).2.2
-- @288:48-49 PowerLinearityExercise
abbrev exercise_4_5_21 := @theorem_4_5_10
-- @288:53-55 ProductWithLargerRadius
abbrev exercise_4_5_23 := exercise_2_6_8_b

abbrev CenteredPowerTerms := @definition_4_5_1 -- 267:6-13
abbrev ReciprocalUpperRootRate := @p267_l14 -- 267:14-21
abbrev AbsoluteAtRadiusGivesClosedUniformMajorant := @p267_l34 -- 267:34-39
abbrev PowerSeriesOnlyAtCenter := @theorem_4_5_2_a -- 267:22-23
abbrev EntireSeriesOnBoundedSets := @theorem_4_5_2_b -- 267:24-25
abbrev FiniteRadiusInteriorAndExterior := @theorem_4_5_2_c -- 267:26-268:16
abbrev AllBoundaryPairings := @p267_l29 -- 267:29-32
abbrev ConstantTermAtCenter := @p267_l33 -- 267:33-34
abbrev RadiusFromOrderedDomain := @p268_l17 -- 268:17-23
abbrev LogarithmicBoundaryAsymmetry := @example_4_5_2 -- 268:46-64
abbrev ExtendedCoefficientRatioRadius := @theorem_4_5_3 -- 269:5-64
abbrev EntireFactorialDenominator := @example_4_5_3 -- 270:3-19
abbrev FactorialNumeratorRadiusZero := @example_4_5_4 -- 270:20-34
abbrev TermwisePowerDerivative := @theorem_4_5_4 -- 270:70-271:46
abbrev DifferentiationPreservesRadius := @p271_l09 -- 271:9-46
abbrev AllPowerDerivatives := @theorem_4_5_5 -- 271:48-272:34
abbrev UniformHigherDerivativeSeries := @p271_l48 -- 271:48-272:34
abbrev DifferentiatedGeometric := @example_4_5_6 -- 272:35-67
abbrev ShiftedDerivativeCoefficients := @p272_l03 -- 272:3-34
abbrev RecoverCoefficientsAtCenter := @corollary_4_5_6 -- 273:29-42
abbrev CoefficientsUniqueNearCenter := @corollary_4_5_7 -- 273:43-274:6
abbrev OrientedPowerIntegralBetweenPoints := @theorem_4_5_8 -- 274:9-27
abbrev FormalTaylorCoefficients := @p274_l28 -- 274:28-274:47
abbrev FlatTaylorFailure := @p274_l48 -- 274:48-275:4
abbrev LagrangeRemainderCorrected := @p275_l05_corrected -- 275:5-11
abbrev QuadraticRemainderRequiresSecondPower := @p275_l05_counterexample -- 275:5-11
abbrev TaylorValueExactlyWhenRemaindersVanish := @p275_l11 -- 275:11-26
abbrev TaylorSeriesUniformCriterion := @theorem_4_5_9 -- 275:27-49
abbrev SineJetsAndUnitDerivativeMagnitudes := @p275_l50 -- 275:50-276:7
abbrev TrigonometricMaclaurinUniform := @example_4_5_8 -- 275:50-276:26
abbrev SineCosineDifferentialSystem := @example_4_5_7 -- 272:68-273:27
abbrev MissingDoubleExponentExceedsCosineAtNegativeOne := @p273_l04_counterexample -- 273:4-9
abbrev ExponentialMaclaurinUniform := @example_4_5_9 -- 276:27-41
abbrev PowerSeriesLinearity := @theorem_4_5_10 -- 277:61-83
abbrev PowerSeriesConvolution := @theorem_4_5_11 -- 278:3-35
abbrev PartialSumsAsPowerCoefficients := @example_4_5_11 -- 278:36-62
abbrev ExponentialReciprocal := @example_4_5_15 -- 282:3-283:13
abbrev BoundedEvaluationGivesInteriorConvergence := @exercise_4_5_3_a -- 286:25-27
abbrev UnboundedEvaluationOutsideRadius := @exercise_4_5_3_b -- 286:28-30
abbrev InfiniteRatioZeroRadius := @exercise_4_5_7_a -- 286:62-65
abbrev ZeroRatioInfiniteRadius := @exercise_4_5_7_b -- 286:66-67
abbrev IntegratePowerSeriesExercise := @exercise_4_5_15 -- 287:91-92
abbrev PowerSeriesAntiderivative := @exercise_4_5_18 -- 288:15-31
abbrev PowerLinearityExercise := @exercise_4_5_21 -- 288:48-49
abbrev ProductWithLargerRadius := @exercise_4_5_23 -- 288:53-55

end Trench.IntroductionToRealAnalysis.Chapter04
