import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Zorich.MathematicalAnalysis1.Chapter05.ComplexPlane
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Complex Filter Topology Set FormalMultilinearSeries
open scoped Real NNReal ENNReal
variable {u v : ℕ → ℂ} {z w : ℂ}

-- 288:39-43 definition OrderedComplexSum | Prefix limit starting at index zero (the first term).
def p288_l39 (u : ℕ → ℂ) := ∃ z, Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 z)

-- 289:4-8 proposition ComplexTailCriterion | (5.111) Include both endpoints, including singleton tails.
theorem proposition_5_5_2 : p288_l39 u ↔
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m > N, ∀ n ≥ m, ‖∑ i ∈ Finset.Icc m n, u i‖ < ε := by
  unfold p288_l39
  rw [proposition_5_5_1,Metric.cauchySeq_iff]
  constructor
  · intro h ε he
    obtain ⟨N,k⟩ := h ε he
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [← Finset.Ico_succ_right_eq_Icc,show Order.succ n = n+1 by rfl,Finset.sum_Ico_eq_sub _ (by omega),← dist_eq_norm]
    exact k _ (by omega) _ (by omega)
  intro h ε he
  obtain ⟨N,k⟩ := h ε he
  have aux (m n : ℕ) (hm : N < m) (hn : m < n) :
      dist (∑ i ∈ Finset.range n, u i) (∑ i ∈ Finset.range m, u i) < ε := by
    have r := k m hm (n-1) (by omega)
    rwa [← Finset.Ico_succ_right_eq_Icc,show Order.succ (n-1) = n-1+1 by rfl,Nat.sub_add_cancel (by omega : 1 ≤ n),
      Finset.sum_Ico_eq_sub _ hn.le,← dist_eq_norm] at r
  refine ⟨N+1,fun m hm n hn => ?_⟩
  rcases lt_trichotomy m n with l|rfl|l
  · rw [dist_comm]; exact aux _ _ hm l
  · simpa using he
  exact aux _ _ hn l

-- 289:9-11 claim ComplexTermTest | Successive prefixes force vanishing terms.
theorem p289_l09 (h : p288_l39 u) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨s,h⟩ := h
  simpa [Function.comp_def,Finset.sum_range_succ] using (h.comp (tendsto_add_atTop_nat 1)).sub h

-- 289:12-15 definition AbsoluteComplexSum | (5.112) Sum of norms.
def p289_l12 (u : ℕ → ℂ) := Summable fun n => ‖u n‖

-- 289:16-18 claim ComplexAbsoluteImpliesOrdered | Absolute convergence suffices for convergence in the given order.
theorem p289_l16 (h : p289_l12 u) : p288_l39 u :=
  ⟨_,(Summable.of_norm h).hasSum.tendsto_sum_nat⟩

-- 289:19-41 example AbsoluteExponential | Examples 1 and 1′: factorial denominators give an entire series.
theorem example_5_5_1 (z : ℂ) : p289_l12 (fun n => z^n/n.factorial) := by
  simpa [p289_l12,norm_div,norm_pow] using Real.summable_pow_div_factorial ‖z‖

-- 289:24-41 example AbsoluteSine | Examples 2 and 2′: odd subsequence of the norm majorant.
theorem example_5_5_2 (z : ℂ) : p289_l12 (fun n => (-1)^n*z^(2*n+1)/(2*n+1).factorial) := by
  simpa [p289_l12,Function.comp_def,norm_mul,norm_pow,norm_div] using
    (Real.summable_pow_div_factorial ‖z‖).comp_injective (i := fun n : ℕ => 2*n+1)
      (by intro i j e; dsimp only at e; omega)

-- 289:26-41 example AbsoluteCosine | Examples 3 and 3′: even subsequence.
theorem example_5_5_3 (z : ℂ) : p289_l12 (fun n => (-1)^n*z^(2*n)/(2*n).factorial) := by
  simpa [p289_l12,Function.comp_def,norm_mul,norm_pow,norm_div] using
    (Real.summable_pow_div_factorial ‖z‖).comp_injective (i := fun n : ℕ => 2*n)
      (by intro i j e; dsimp only at e; omega)

-- 289:42-46 example ComplexGeometric | Absolute convergence for norm below one, failure of ordered convergence elsewhere.
theorem example_5_5_4 (z : ℂ) :
    (‖z‖ < 1 → p289_l12 (fun n => z^n) ∧ HasSum (fun n : ℕ => z^n) (1-z)⁻¹) ∧
    (1 ≤ ‖z‖ → ¬ p288_l39 (fun n => z^n)) := by
  refine ⟨fun h => ⟨?_,hasSum_geometric_of_norm_lt_one h⟩,?_⟩
  · simpa [p289_l12,norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) h
  intro h k
  have r := (p289_l09 k).norm
  simp only [norm_zero,norm_pow] at r
  exact (not_le_of_gt (by norm_num : (0:ℝ)<1)) (ge_of_tendsto r (.of_forall fun n => one_le_pow₀ h))

-- 289:47-56 definition CenteredSeries | (5.113–114) Centered complex power series terms.
def p289_l47 (c : ℕ → ℂ) (a z : ℂ) (n : ℕ) := c n*(z-a)^n

-- 290:4-14 open claim p290_l04 | Root-test failure cannot be inferred at equality. The p-series in Example 7 converges even there.
-- 290:15-25 proposition HadamardRadius | (5.115) Extended nonnegative reciprocals account for infinite and zero radii.
theorem proposition_5_5_3 (c : ℕ → ℂ) :
    (ofScalars ℂ c).radius⁻¹ = limsup
      (fun n => ((‖c n‖₊ ^ (1/(n:ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop := by
  have h (n : ℕ) : ‖ofScalars ℂ c n‖₊ = ‖c n‖₊ := NNReal.eq (ofScalars_norm _ _ _)
  simpa [h] using (ofScalars ℂ c).radius_inv_eq_limsup

-- 290:23-25 claim InsideRadius | Absolute convergence inside the radius.
theorem p290_l23 (h : (‖z-w‖₊ : ℝ≥0∞) < (ofScalars ℂ u).radius) :
    p289_l12 (p289_l47 u w z) := by
  simpa [p289_l12,p289_l47,ofScalars_norm,norm_mul,norm_pow] using
    (ofScalars ℂ u).summable_norm_mul_pow h

-- 290:23-25 claim RadiusNecessary | Ordered convergence forces distance no greater than radius.
theorem p290_l24 (h : p288_l39 (p289_l47 u w z)) : (‖z-w‖₊ : ℝ≥0∞) ≤ (ofScalars ℂ u).radius := by
  apply (ofScalars ℂ u).le_radius_of_tendsto (l := 0)
  simpa [p289_l47,norm_mul,norm_pow,ofScalars_norm] using (p289_l09 h).norm

-- 290:23-25 correction OutsideRadius | Strict exterior implies failure of convergence.
theorem p290_l04_corrected (h : (ofScalars ℂ u).radius < (‖z-w‖₊ : ℝ≥0∞)) :
    ¬ p288_l39 (p289_l47 u w z) := fun k => h.not_ge (p290_l24 k)

-- 290:26-46 example GeometricBoundary | Example 5 starts at exponent one.
theorem example_5_5_5 (z : ℂ) :
    (‖z‖ < 1 → p289_l12 (fun n => z^(n+1))) ∧
    (‖z‖ = 1 → ¬ p288_l39 (fun n => z^(n+1))) := by
  constructor
  · intro h
    simpa [p289_l12,pow_succ,norm_mul] using (show Summable _ from ((example_5_5_4 z).1 h).1).mul_right ‖z‖
  intro h k
  have e := (p289_l09 k).norm
  simp [norm_pow,h] at e

def weightedGeometric (z : ℂ) (n : ℕ) := z^(n+1)/((n:ℂ)+1)

-- 290:32-44 example MixedBoundary | Start at exponent one. Absolute convergence inside, harmonic divergence at +1, ordered conditional convergence at −1.
theorem example_5_5_6 :
    (∀ z : ℂ, ‖z‖ < 1 → p289_l12 (weightedGeometric z)) ∧
    ¬ p288_l39 (weightedGeometric 1) ∧ p288_l39 (weightedGeometric (-1)) ∧
    ¬ p289_l12 (weightedGeometric (-1)) := by
  have e (n : ℕ) : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa using Complex.norm_natCast (n+1)
  have h : ¬ ∃ x : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, 1/((i:ℝ)+1)) atTop (𝓝 x) := by
    rintro ⟨x,hx⟩
    obtain ⟨n,hn,kn⟩ := ((hx.eventually (gt_mem_nhds (lt_add_one x))).and
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (x+1)))).exists
    exact (not_lt_of_ge (le_of_lt hn)) kn
  refine ⟨fun z hz => ?_,?_,?_,?_⟩
  · apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ ((example_5_5_5 z).1 hz)
    intro n
    rw [weightedGeometric,norm_div,e]
    exact div_le_self (norm_nonneg _) (by simp)
  · rintro ⟨z,hz⟩
    apply h
    refine ⟨z.re,((continuous_re.tendsto z).comp hz).congr' ?_⟩
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply,re_sum,weightedGeometric,one_pow]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [ofReal_div,ofReal_one,ofReal_add,ofReal_natCast] using
      (ofReal_re (1/((i:ℝ)+1)))
  · have k : Antitone (fun n : ℕ => 1/((n:ℝ)+1)) := by
      intro i j hij
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    obtain ⟨x,hx⟩ := k.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨-(x:ℂ),hx.ofReal.neg.congr' ?_⟩
    refine Eventually.of_forall fun n => ?_
    simp only [ofReal_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold weightedGeometric; push_cast; rw [pow_succ]; ring
  intro k
  apply h
  refine ⟨∑' n, ‖weightedGeometric (-1) n‖,?_⟩
  simpa [weightedGeometric,norm_div,norm_pow,e] using
    (show Summable (fun n => ‖weightedGeometric (-1) n‖) from k).hasSum.tendsto_sum_nat

-- 290:38-47 example SquareSummableBoundary | The reciprocal-square series converges absolutely throughout the closed unit disk. The zero index is an explicit zero coefficient.
theorem example_5_5_7 (h : ‖z‖ ≤ 1) :
    p289_l12 (fun n => if n = 0 then 0 else z^n/(n:ℂ)^2) := by
  unfold p289_l12
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    _ (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  intro n
  by_cases k : n = 0
  · simp [k]
  rw [if_neg k]
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) h) (by positivity)

-- 290:4-14 counterexample BoundaryTermsVanish | The coefficient roots for Example 7 tend to one, but its terms still tend to zero on the unit circle.
theorem p290_l04_obstruction (h : ‖z‖ = 1) :
    Tendsto (fun n : ℕ => (if n = 0 then 0 else 1/(n:ℝ)^2) ^ (1/(n:ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => if n = 0 then 0 else z^n/(n:ℂ)^2) atTop (𝓝 0) := by
  refine ⟨?_,p289_l09 (p289_l16 (example_5_5_7 h.le))⟩
  have k := ((tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow 2).inv₀ (by norm_num)
  rw [one_pow,inv_one] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [if_neg hn.ne',one_div ((n:ℝ)^2),Real.inv_rpow (sq_nonneg _)]
  simp only [Function.comp_apply,pow_two,Real.mul_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg n)]

-- 290:48-51 claim DegenerateRadius | Only the center survives a zero radius.
theorem p290_l48 (h : (ofScalars ℂ u).radius = 0) :
    p288_l39 (p289_l47 u w z) ↔ z = w := by
  constructor
  · intro k; simpa [h,sub_eq_zero] using p290_l24 k
  rintro rfl
  apply p289_l16
  exact summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp [p289_l47,zero_pow (by simpa using hn : n ≠ 0)])

-- 290:53-55 corollary AbelFirst | Absolute convergence at every strictly smaller distance.
theorem corollary_5_5_1 {a : ℂ} (h : p288_l39 (p289_l47 u a z)) (k : ‖w-a‖ < ‖z-a‖) :
    p289_l12 (p289_l47 u a w) := p290_l23 (lt_of_lt_of_le (by exact_mod_cast k) (p290_l24 h))

-- 291:6-291:77 proposition RearrangedComplexSeries | Proposition 4 and note 24: a bijection preserves absolute summability and sum.
theorem proposition_5_5_4 (h : p289_l12 u) (e : Equiv.Perm ℕ) :
    p289_l12 (u ∘ e) ∧ HasSum (u ∘ e) (∑' n, u n) :=
  ⟨e.summable_iff.mpr h,e.hasSum_iff.mpr (Summable.of_norm h).hasSum⟩

-- 291:44-292:15 proposition ProductSeries | Absolute product on pairs, independent of enumeration.
theorem proposition_5_5_5 (hu : p289_l12 u) (hv : p289_l12 v) :
    Summable (fun p : ℕ × ℕ => ‖u p.1*v p.2‖) ∧
    (∑' i, u i)*(∑' j, v j) = ∑' p : ℕ × ℕ, u p.1*v p.2 := by
  refine ⟨?_,tsum_mul_tsum_of_summable_norm hu hv⟩
  simpa [norm_mul] using summable_mul_of_summable_norm (f := fun i => ‖u i‖) (g := fun i => ‖v i‖)
    (by simpa [p289_l12] using hu : Summable fun i => ‖‖u i‖‖) (by simpa [p289_l12] using hv : Summable fun i => ‖‖v i‖‖)

-- 292:71-79 definition ComplexExponentialSum | (5.117) Exponential defined by the factorial series.
theorem p292_l71 (z : ℂ) : HasSum (fun n : ℕ => z^n/n.factorial) (exp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _

-- 292:80-83 definition ComplexCosineSum | (5.118) Alternating even expansion.
abbrev p292_l80 := @Complex.hasSum_cos

-- 292:84-87 definition ComplexSineSum | (5.119) Alternating odd expansion.
abbrev p292_l84 := @Complex.hasSum_sin

-- 292:17-68 example ExponentialProduct | (5.116) Regrouping by total degree gives the sum exponential.
theorem example_5_5_8 (z w : ℂ) :
    (∑' n : ℕ, z^n/n.factorial)*(∑' n : ℕ, w^n/n.factorial) =
    ∑' n : ℕ, (z+w)^n/n.factorial := by
  rw [(p292_l71 z).tsum_eq,(p292_l71 w).tsum_eq,(p292_l71 _).tsum_eq,exp_add]

-- 293:4-34 claim ComplexEuler | (5.120) Complex arguments are allowed.
abbrev p293_l04 := @Complex.exp_mul_I

-- 293:35-43 claim CircularParity | Negation and the negative imaginary exponential.
theorem p293_l35 (z : ℂ) :
    cos (-z) = cos z ∧ sin (-z) = -sin z ∧ exp (-z*I) = cos z-sin z*I := by
  rw [exp_mul_I]
  simp [sub_eq_add_neg]

-- 293:44-65 claim ExponentialCircular | (5.121) Both trigonometric functions recovered from exponentials.
theorem p293_l44 (z : ℂ) :
    cos z = (exp (z*I)+exp (-z*I))/2 ∧ sin z = (exp (z*I)-exp (-z*I))/(2*I) := by
  rw [(p293_l35 z).2.2,exp_mul_I]; constructor
  · ring
  rw [eq_div_iff (by simp)]; ring

-- 294:4-15 open definition p294_l04 | The left side of (5.122) uses y independently of the right-side z. The intended argument must be z.
-- 294:4-15 counterexample CoshVariableMismatch | Setting y=0 and z=1 gives unequal values.
theorem p294_l04_obstruction : cosh 0 ≠ cosh 1 := by
  have e := Real.one_lt_cosh.mpr (by norm_num : (1:ℝ) ≠ 0)
  intro h
  exact e.ne (by simpa [← Complex.ofReal_one, Complex.cosh_ofReal_re] using congrArg Complex.re h)

-- 294:4-15 correction ExponentialHyperbolic | (5.122) Consistent argument.
theorem p294_l04_corrected (z : ℂ) :
    cosh z = (exp z+exp (-z))/2 ∧ sinh z = (exp z-exp (-z))/2 := ⟨rfl,rfl⟩

-- 294:16-26 claim ComplexIdentities | Circular and hyperbolic quadratic identities.
theorem p294_l16 (z : ℂ) : cos z^2+sin z^2 = 1 ∧ cosh z^2-sinh z^2 = 1 :=
  ⟨by rw [add_comm,sin_sq_add_cos_sq],cosh_sq_sub_sinh_sq z⟩

-- 294:27-30 claim ExponentialAddition | (5.123) Homomorphism from addition to multiplication.
abbrev p294_l27 := @Complex.exp_add

-- 294:31-295:10 claim ComplexAddition | (5.124–126) Avoid equating nominal real and imaginary parts for complex inputs.
theorem p294_l31 (z w : ℂ) :
    cos (z+w) = cos z*cos w-sin z*sin w ∧ sin (z+w) = sin z*cos w+cos z*sin w ∧
    cosh (z+w) = cosh z*cosh w+sinh z*sinh w ∧ sinh (z+w) = sinh z*cosh w+cosh z*sinh w :=
  ⟨cos_add z w,sin_add z w,cosh_add z w,sinh_add z w⟩

-- 295:7-13 claim ImaginaryArgument | Imaginary rotation interchanges circular and hyperbolic functions.
theorem p295_l07 (z : ℂ) : cosh z = cos (I*z) ∧ sinh z = -I*sin (I*z) := by
  rw [mul_comm I,cos_mul_I,sin_mul_I]; simp [← mul_assoc,mul_comm,mul_left_comm]

-- 295:14-37 claim EulerIdentityAndPeriod | (5.127) and the imaginary period.
theorem p295_l14 : exp (π*I)+1 = 0 ∧ Function.Periodic exp (2*π*I) := by
  simp [exp_pi_mul_I,Function.Periodic,exp_add,exp_two_pi_mul_I]

-- 295:38-45 claim PolarPower | (5.128) Euler form of de Moivre.
theorem p295_l38 (r θ : ℝ) (n : ℕ) :
    ((r:ℂ)*exp (θ*I))^n = (r:ℂ)^n*exp (n*(θ*I)) := by rw [mul_pow,exp_nat_mul]

abbrev OrderedComplexSum := @p288_l39
abbrev ComplexTailCriterion := @proposition_5_5_2
abbrev ComplexTermTest := @p289_l09
abbrev AbsoluteComplexSum := @p289_l12
abbrev ComplexAbsoluteImpliesOrdered := @p289_l16
abbrev AbsoluteExponential := @example_5_5_1
abbrev AbsoluteSine := @example_5_5_2
abbrev AbsoluteCosine := @example_5_5_3
abbrev ComplexGeometric := @example_5_5_4
abbrev CenteredSeries := @p289_l47
abbrev HadamardRadius := @proposition_5_5_3
abbrev InsideRadius := @p290_l23
abbrev RadiusNecessary := @p290_l24
abbrev OutsideRadius := @p290_l04_corrected
abbrev GeometricBoundary := @example_5_5_5
abbrev MixedBoundary := @example_5_5_6
abbrev SquareSummableBoundary := @example_5_5_7
abbrev BoundaryTermsVanish := @p290_l04_obstruction
abbrev DegenerateRadius := @p290_l48
abbrev AbelFirst := @corollary_5_5_1
abbrev RearrangedComplexSeries := @proposition_5_5_4
abbrev ProductSeries := @proposition_5_5_5
abbrev ComplexExponentialSum := @p292_l71
abbrev ComplexCosineSum := @p292_l80
abbrev ComplexSineSum := @p292_l84
abbrev ExponentialProduct := @example_5_5_8
abbrev ComplexEuler := @p293_l04
abbrev CircularParity := @p293_l35
abbrev ExponentialCircular := @p293_l44
abbrev CoshVariableMismatch := @p294_l04_obstruction
abbrev ExponentialHyperbolic := @p294_l04_corrected
abbrev ComplexIdentities := @p294_l16
abbrev ExponentialAddition := @p294_l27
abbrev ComplexAddition := @p294_l31
abbrev ImaginaryArgument := @p295_l07
abbrev EulerIdentityAndPeriod := @p295_l14
abbrev PolarPower := @p295_l38

end
end Zorich.MathematicalAnalysis1.Chapter05
