import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Zorich.MathematicalAnalysis1.Chapter05.ComplexSeries
import Zorich.MathematicalAnalysis1.Chapter05.TaylorProblems
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.FieldDivision

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Complex Filter Set Topology FormalMultilinearSeries Asymptotics
open scoped Real ENNReal ComplexConjugate
variable {z w : ℂ} {f g : ℂ → ℂ}

-- 296:8-15 definition FourCoordinates | The graph on a domain in the two coordinate planes.
def p296_l08 (E : Set ℂ) (f : ℂ → ℂ) :=
  (fun z => ((z.re,z.im),((f z).re,(f z).im))) '' E

-- 296:4-16 example VerticalStrip | Fig. 5.25: translation by one carries the vertical strip exactly onto the next.
theorem example_5_5_9 : (fun z : ℂ => z+1) '' {z | z.re ∈ Icc (0:ℝ) 1} =
    {z | z.re ∈ Icc (1:ℝ) 2} := by
  ext w; simp only [mem_image,mem_setOf_eq,mem_Icc]
  constructor
  · rintro ⟨z,⟨u,v⟩,rfl⟩; simp; constructor <;> linarith
  rintro ⟨u,v⟩; exact ⟨w-1,by simp; constructor <;> linarith,by ring⟩

-- 296:5-17 example HorizontalStrip | Fig. 5.26: vertical displacement by i.
theorem example_5_5_10 : (fun z : ℂ => z+I) '' {z | z.im ∈ Icc (0:ℝ) 1} =
    {z | z.im ∈ Icc (1:ℝ) 2} := by
  ext w; simp only [mem_image,mem_setOf_eq,mem_Icc]
  constructor
  · rintro ⟨z,⟨u,v⟩,rfl⟩; simp; constructor <;> linarith
  rintro ⟨u,v⟩; exact ⟨w-I,by simp; constructor <;> linarith,by ring⟩

-- 296:19-21 open claim p296_l19 | The displayed rotation adds π/2 to the radius symbol instead of the angle. At fixed radius it would give the same image for opposite points.
-- 296:19-21 counterexample OppositeRotations | Unit points with opposite phases have distinct rotated images.
theorem p296_l19_obstruction : ‖(1:ℂ)‖ = ‖(-1:ℂ)‖ ∧ I*1 ≠ I*(-1) := by
  constructor
  · simp
  intro h; have k := congrArg im h; norm_num at k

-- 296:6-21 correction QuarterTurn | Example 11 and Fig. 5.27: angle increases by π/2.
theorem example_5_5_11 (r θ : ℝ) : I*(r*exp (θ*I)) = r*exp (((θ:ℂ)+π/2)*I) := by
  rw [add_mul,exp_add,exp_pi_div_two_mul_I]; ring

def sector (R α : ℝ) := {z : ℂ | ∃ r ∈ Icc 0 R, ∃ θ ∈ Icc 0 α, z = r*exp (θ*I)}

-- 296:22-297:8 example QuarterDisk | Fig. 5.28: an entire quarter sector squares onto a half sector.
theorem example_5_5_12 (R α : ℝ) (hR : 0 ≤ R) :
    (fun z : ℂ => z^2) '' sector R α = sector (R^2) (2*α) := by
  ext z
  constructor
  · rintro ⟨w,⟨r,⟨hr,h⟩,θ,⟨ht,k⟩,rfl⟩,rfl⟩
    refine ⟨r^2,⟨sq_nonneg _,by nlinarith⟩,2*θ,⟨by linarith,by linarith⟩,?_⟩
    dsimp only
    rw [p295_l38]; push_cast; ring_nf
  rintro ⟨r,⟨hr,h⟩,θ,⟨ht,k⟩,rfl⟩
  refine ⟨√r*exp (↑(θ/2)*I),⟨√r,⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff).mpr ⟨hR,h⟩⟩,
    θ/2,⟨by linarith,by linarith⟩,rfl⟩,?_⟩
  dsimp only
  rw [p295_l38,← ofReal_pow,Real.sq_sqrt hr]; push_cast; ring_nf

-- 297:5-9 example UpperHalfDisk | Fig. 5.29: the two bounding rays map to the same ray; excluding both removes its positive part.
theorem example_5_5_13 (R : ℝ) (h : 0 ≤ R) :
    (fun z : ℂ => z^2) '' sector R π = sector (R^2) (2*π) ∧
    ∀ x : ℝ, (-(x:ℂ))^2 = (x:ℂ)^2 := ⟨example_5_5_12 R π h,by simp⟩

-- 297:6-12 example SquareFibers | Fig. 5.30: the only possible preimages of z² are z and −z, distinct off zero.
theorem example_5_5_14 (z w : ℂ) : w^2 = z^2 ↔ w = z ∨ w = -z := sq_eq_sq_iff_eq_or_eq_neg

-- 297:7-298:9 example PowerDisk | Fig. 5.31: disk image, including the exceptional zero fiber.
theorem example_5_5_15 (n : ℕ) (h : n ≠ 0) (R : ℝ) (hr : 0 ≤ R) :
    (fun z : ℂ => z^n) '' Metric.closedBall 0 R = Metric.closedBall 0 (R^n) ∧
    ∀ z : ℂ, z^n = 0 ↔ z = 0 := by
  refine ⟨?_,fun z => pow_eq_zero_iff h⟩
  ext z; simp only [mem_image,Metric.mem_closedBall,dist_zero_right]
  constructor
  · rintro ⟨w,u,rfl⟩; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) u _
  intro k
  refine ⟨z^((n:ℂ)⁻¹),?_,cpow_nat_inv_pow z h⟩
  by_contra! l
  have v := pow_lt_pow_left₀ l hr h
  rw [← norm_pow,cpow_nat_inv_pow z h] at v
  exact k.not_gt v

-- 298:10-16 definition ComplexContinuity | Neighborhood formulation.
abbrev p298_l10 (f : ℂ → ℂ) (z : ℂ) := ContinuousAt f z

-- 298:17-30 claim ComplexDifferential | (5.129–130) A complex, not merely real, linear first variation.
theorem p298_l17 (f : ℂ → ℂ) (z w : ℂ) :
    (HasDerivAt f w z ↔ Tendsto (fun t => (f t-f z)/(t-z)) (𝓝[≠] z) (𝓝 w)) ∧
    (HasDerivAt f w z ↔ (fun t => f t-f z-w*(t-z)) =o[𝓝 z] (fun t => t-z)) := by
  exact ⟨by simp [hasDerivAt_iff_tendsto_slope,show slope f z = _ from funext (slope_def_field f z)],
    by simp [hasDerivAt_iff_isLittleO,smul_eq_mul,mul_comm]⟩

-- 298:31-39 example ComplexDifferentiation | Addition, multiplication and chain rules use complex derivatives throughout.
theorem example_5_5_16 {a b c : ℂ} (u : HasDerivAt f a z) (v : HasDerivAt g b z)
    (t : HasDerivAt g c (f z)) :
    HasDerivAt (f+g) (a+b) z ∧ HasDerivAt (f*g) (a*g z+f z*b) z ∧
    HasDerivAt (g ∘ f) (c*a) z := ⟨u.add v,u.mul v,t.comp z u⟩

-- 298:40-46 claim ShiftedPolynomialRate | Termwise derivative of a finite polynomial about any complex center.
theorem p298_l40 (c : ℕ → ℂ) (a z : ℂ) (N : ℕ) :
    HasDerivAt (fun w => ∑ n ∈ Finset.range (N+1), c n*(w-a)^n)
      (∑ n ∈ Finset.range (N+1), c n*(n*(z-a)^(n-1))) z := by
  apply HasDerivAt.fun_sum
  intro i hi
  simpa using (((hasDerivAt_id' z).sub_const a).pow i).const_mul (c i)

-- 299:4-300:30 theorem PowerSeriesSmooth | Analyticity and arbitrary finite smoothness inside the disk, factorial coefficient extraction at its center.
theorem theorem_5_5_1 {c : ℕ → ℂ} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall f (ofScalars ℂ c) z r) :
    (∀ w ∈ Metric.eball z r, AnalyticAt ℂ f w ∧ ∀ k : ℕ, ContDiffAt ℂ k f w) ∧
    ∀ n : ℕ, c n = iteratedDeriv n f z / n.factorial := by
  refine ⟨fun w hw => ⟨h.analyticAt_of_mem hw,fun k => (h.analyticAt_of_mem hw).contDiffAt⟩,?_⟩
  intro n
  rw [iteratedDeriv_eq_iteratedFDeriv,h.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [ofScalars_apply_eq, Fintype.card_perm, nsmul_eq_mul, Nat.factorial_ne_zero]

section TermwiseDerivatives
open scoped NNReal

def derivedCoefficients (c : ℕ → ℂ) (n : ℕ) := ((n+1 : ℕ) : ℂ) * c (n+1)

private theorem derivedRadius (c : ℕ → ℂ) :
    (ofScalars ℂ (derivedCoefficients c)).radius = (ofScalars ℂ c).radius := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r inside
    have majorant := (ofScalars ℂ (derivedCoefficients c)).summable_norm_mul_pow inside
    apply (ofScalars ℂ c).le_radius_of_summable
    rw [← summable_nat_add_iff 1]
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ (majorant.mul_right (r : ℝ))
    intro n
    rw [ofScalars_norm, ofScalars_norm, derivedCoefficients, norm_mul, Complex.norm_natCast,
      pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) (by simp)) (by positivity)) (by positivity)
  · apply (ofScalars ℂ c).radius_le_radius_derivSeries.trans
    apply radius_le_of_le
    intro n
    rw [ofScalars_norm, norm_apply_eq_norm_coef]
    have atOne := ((ofScalars ℂ c).derivSeries.coeff n).le_opNorm (1 : ℂ)
    simpa only [derivSeries_coeff_one, coeff_ofScalars, nsmul_eq_mul, norm_one, mul_one,
      derivedCoefficients] using atOne

-- On the diagonal the same polynomial gives the derivative, with no division by zero.
def powerSecant (c : ℕ → ℂ) (a : ℂ) (n : ℕ) (points : ℂ × ℂ) :=
  c (n+1) * ∑ i ∈ Finset.range (n+1), (points.1-a)^i * (points.2-a)^(n+1-1-i)

private theorem uniformPowerSecants (c : ℕ → ℂ) (a : ℂ) {r : ℝ≥0}
    (inside : (r : ℝ≥0∞) < (ofScalars ℂ c).radius) :
    TendstoUniformlyOn (fun N points => ∑ n ∈ Finset.range N, powerSecant c a n points)
      (fun points => ∑' n, powerSecant c a n points) atTop
      (Metric.closedBall a (r : ℝ) ×ˢ Metric.closedBall a (r : ℝ)) := by
  rw [← derivedRadius c] at inside
  apply tendstoUniformlyOn_tsum_nat (f := powerSecant c a)
    ((ofScalars ℂ (derivedCoefficients c)).summable_norm_mul_pow inside)
  rintro n ⟨u,v⟩ ⟨left,right⟩
  have first : ‖u-a‖ ≤ (r : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using left
  have second : ‖v-a‖ ≤ (r : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using right
  rw [ofScalars_norm, derivedCoefficients, norm_mul, Complex.norm_natCast, powerSecant, norm_mul]
  calc
    _ ≤ ‖c (n+1)‖ * ∑ _i ∈ Finset.range (n+1), (r : ℝ)^n := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i inRange
      have index := Finset.mem_range.mp inRange
      rw [norm_mul, norm_pow, norm_pow]
      apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) first i)
        (pow_le_pow_left₀ (norm_nonneg _) second (n+1-1-i)) (by positivity) (by positivity)).trans
      rw [← pow_add, show i+(n+1-1-i) = n by omega]
    _ = _ := by simp; ring

private theorem differentiateOnDisk {c : ℕ → ℂ} {a : ℂ} {R : ℝ≥0∞}
    (expansion : HasFPowerSeriesOnBall f (ofScalars ℂ c) a R) :
    HasFPowerSeriesOnBall (deriv f) (ofScalars ℂ (derivedCoefficients c)) a R := by
  refine ⟨by rw [derivedRadius]; exact expansion.r_le, expansion.r_pos, ?_⟩
  intro offset offsetInside
  let z := a + offset
  have pointInside : z ∈ Metric.eball a R := by
    simpa [z, Metric.mem_eball, edist_eq_enorm_sub] using offsetInside
  obtain ⟨r,nearer,inside⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (show edist z a < R from pointInside)
  have neighborhood : Metric.closedBall a (r : ℝ) ∈ 𝓝 z :=
    Metric.closedBall_mem_nhds_of_mem (by rw [← Metric.eball_coe]; exact nearer)
  have uniform := uniformPowerSecants c a (inside.trans_le expansion.r_le)
  have continuousSum := uniform.continuousOn (Frequently.of_forall (by
    intro N
    apply Continuous.continuousOn
    unfold powerSecant
    fun_prop))
  have secantLimit := (continuousSum.continuousAt (prod_mem_nhds neighborhood neighborhood)).tendsto
  have approach : Tendsto id (𝓝[≠] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
  have varyFirst : Tendsto (fun u : ℂ => (u,z)) (𝓝[≠] z) (𝓝 (z,z)) :=
    approach.prodMk_nhds tendsto_const_nhds
  have sumAt (u : ℂ) (inDisk : u ∈ Metric.eball a R) :
      HasSum (fun n => c n * (u-a)^n) (f u) := by
    simpa only [ofScalars_apply_eq, smul_eq_mul] using expansion.hasSum_sub inDisk
  have derivative : HasDerivAt f (∑' n, powerSecant c a n (z,z)) z := by
    apply (p298_l17 f z _).1.mpr
    apply (secantLimit.comp varyFirst).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_eball.mem_nhds pointInside),
      self_mem_nhdsWithin] with u inDisk distinct
    have different : u-a ≠ z-a := by simpa using (show u ≠ z from distinct)
    have quotient := ((sumAt u inDisk).sub (sumAt z pointInside)).div_const (u-z)
    have shifted := (hasSum_nat_add_iff' 1).mpr quotient
    simp only [Finset.sum_range_one, pow_zero, mul_one, sub_self, zero_div, sub_zero] at shifted
    change (∑' n, powerSecant c a n (u,z)) = (f u-f z)/(u-z)
    rw [← shifted.tsum_eq]
    apply tsum_congr
    intro n
    simp only [powerSecant, geom₂_sum different, sub_sub_sub_cancel_right, mul_div_assoc, ← mul_sub]
  have diagonal (n : ℕ) : powerSecant c a n (z,z) = derivedCoefficients c n * offset^n := by
    simp only [powerSecant, z, add_sub_cancel_left]
    rw [geom_sum₂_self, Nat.add_sub_cancel, derivedCoefficients]
    ring
  have converges := (ofScalars ℂ (derivedCoefficients c)).summable
    (Metric.eball_subset_eball (by rw [derivedRadius]; exact expansion.r_le) offsetInside)
  rw [show deriv f (a+offset) = _ from derivative.deriv]
  simpa only [diagonal, ofScalars_apply_eq, smul_eq_mul] using converges.hasSum

-- 299:8-300:30 claim TermwisePowerDerivatives | Uniform control of secants gives the derivative on the whole disk; iterate without shrinking the radius.
theorem p299_l08 {c : ℕ → ℂ} {a : ℂ} {R : ℝ≥0∞}
    (expansion : HasFPowerSeriesOnBall f (ofScalars ℂ c) a R) :
    (ofScalars ℂ (derivedCoefficients c)).radius = (ofScalars ℂ c).radius ∧
    (∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      TendstoUniformlyOn (fun N points => ∑ n ∈ Finset.range N, powerSecant c a n points)
        (fun points => ∑' n, powerSecant c a n points) atTop
        (Metric.closedBall a (r : ℝ) ×ˢ Metric.closedBall a (r : ℝ))) ∧
    ∀ k : ℕ, HasFPowerSeriesOnBall (iteratedDeriv k f)
      (ofScalars ℂ (fun n => ((n+k).descFactorial k : ℂ) * c (n+k))) a R := by
  refine ⟨derivedRadius c, fun _ inside => uniformPowerSecants c a (inside.trans_le expansion.r_le), ?_⟩
  intro k
  induction k with
  | zero => simpa using expansion
  | succ k previous =>
    have next : (fun n => ((n+(k+1)).descFactorial (k+1) : ℂ) * c (n+(k+1))) =
        derivedCoefficients (fun n => ((n+k).descFactorial k : ℂ) * c (n+k)) := by
      funext n
      rw [derivedCoefficients, Nat.descFactorial_succ, show n+(k+1)-k = n+1 by omega,
        show n+(k+1) = n+1+k by omega, Nat.cast_mul, mul_assoc]
    rw [iteratedDeriv_succ, next]
    exact differentiateOnDisk previous

end TermwiseDerivatives

-- 300:31-39 definition LocalComplexSeries | Analyticity is a local convergent complex expansion.
abbrev p300_l31 (f : ℂ → ℂ) (z : ℂ) := AnalyticAt ℂ f z

-- 300:40-43 claim PowerSeriesInterior | Every center in the convergence disk gives a new analytic expansion.
abbrev p300_l40 := @HasFPowerSeriesOnBall.analyticAt_of_mem

-- 300:44-45 corollary ComplexTaylorNeighborhood | Infinite differentiability and local Taylor convergence.
theorem corollary_5_5_1_a (h : AnalyticAt ℂ f z) :
    ContDiffAt ℂ ⊤ f z ∧ ∀ᶠ w in 𝓝 z,
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (w-z)^n • iteratedDeriv n f z) (f w) := by
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (Complex.analyticAt_iff_eventually_differentiableAt.mp h)
  exact ⟨h.contDiffAt, (show ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z r from Metric.ball_mem_nhds z hr).mono fun w hw =>
    Complex.hasSum_taylorSeries_on_ball (fun x hx => (k hx).differentiableWithinAt) hw⟩

open scoped NNReal in
private theorem analyticOfOrderedExpansion (coeff : ℕ → ℂ)
    (ordered : ∀ᶠ w in 𝓝 z, Tendsto
      (fun N => ∑ n ∈ Finset.range N, p289_l47 coeff z w n) atTop (𝓝 (f w))) :
    AnalyticAt ℂ f z := by
  obtain ⟨radius, radiusPositive, converges⟩ := Metric.mem_nhds_iff.mp ordered
  -- One point halfway to the boundary suffices for Abel's comparison on the smaller disk.
  let sample := z + (↑(radius/2) : ℂ)
  have distance : ‖sample-z‖ = radius/2 := by
    rw [show sample-z = (↑(radius/2) : ℂ) by unfold sample; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos radiusPositive)]
  have inside : sample ∈ Metric.ball z radius := by
    rw [Metric.mem_ball, dist_eq_norm, distance]
    exact half_lt_self radiusPositive
  have sampleSum : p288_l39 (p289_l47 coeff z sample) := ⟨f sample, converges inside⟩
  refine ⟨ofScalars ℂ coeff, (‖sample-z‖₊ : ℝ≥0∞), p290_l24 sampleSum, ?_, ?_⟩
  · apply ENNReal.coe_pos.mpr
    change 0 < ‖sample-z‖
    rw [distance]
    exact half_pos radiusPositive
  intro offset inDisk
  have closer : ‖z+offset-z‖ < ‖sample-z‖ := by
    rw [add_sub_cancel_left]
    have smaller : (‖offset‖₊ : ℝ≥0∞) < ‖sample-z‖₊ := mem_eball_zero_iff.mp inDisk
    exact ENNReal.coe_lt_coe.mp smaller
  have inOriginal : z+offset ∈ Metric.ball z radius := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact closer.trans (by rw [distance]; exact half_lt_self radiusPositive)
  have absolute := corollary_5_5_1 sampleSum closer
  have series := (Summable.of_norm absolute).hasSum
  have orderedLimit : Tendsto (fun N => ∑ n ∈ Finset.range N, p289_l47 coeff z (z+offset) n)
      atTop (𝓝 (f (z+offset))) := converges inOriginal
  have value := tendsto_nhds_unique series.tendsto_sum_nat orderedLimit
  rw [value] at series
  change HasSum (fun n => coeff n * (z+offset-z)^n) (f (z+offset)) at series
  simpa only [add_sub_cancel_left, ofScalars_apply_eq, smul_eq_mul] using series

-- 300:46-48 corollary TaylorAnalyticCriterion | Ordered Taylor sums recover the function locally exactly at analytic points.
theorem corollary_5_5_1_b (_smooth : ContDiffAt ℂ ⊤ f z) :
    (∀ᶠ w in 𝓝 z, Tendsto (fun N => ∑ n ∈ Finset.range N,
      (n.factorial : ℂ)⁻¹ • (w-z)^n • iteratedDeriv n f z) atTop (𝓝 (f w))) ↔
    AnalyticAt ℂ f z := by
  constructor
  · intro ordered
    apply analyticOfOrderedExpansion (fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f z)
    filter_upwards [ordered] with w limit
    simpa only [p289_l47, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using limit
  · intro analytic
    exact (corollary_5_5_1_a analytic).2.mono fun _ series => series.tendsto_sum_nat

-- 300:49-55 claim HolomorphicAnalytic | Differentiability on a complex neighborhood is equivalent to analyticity.
abbrev p300_l49 := @Complex.analyticAt_iff_eventually_differentiableAt

open Polynomial

-- 300:55-60 open claim p300_l56 | The preliminary universal root claim omits the nonconstant hypothesis of the subsequent theorem.
-- 300:55-60 counterexample ConstantPolynomial | The unit polynomial has no complex root.
theorem p300_l56_obstruction : ¬ ∃ z : ℂ, IsRoot (1 : ℂ[X]) z := by simp [IsRoot]

private theorem smallRelativeError {P : ℂ[X]} (monic : P.Monic) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ z : ℂ, ‖z‖ = r → ‖P.eval z / z^P.natDegree - 1‖ < ε := by
  have leading : P.eval ~[Bornology.cobounded ℂ] (fun z : ℂ => z^P.natDegree) := by
    simpa only [monic.leadingCoeff, one_mul] using
      (Polynomial.isEquivalent_cobounded_leading_monomial (P := P))
  have nonzero : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z^P.natDegree ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z large
    exact pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le large))
  have close := Metric.tendsto_nhds.mp ((isEquivalent_iff_tendsto_one nonzero).mp leading)
    ε positive
  simp only [Pi.div_apply, dist_eq_norm] at close
  rw [← comap_norm_atTop, eventually_comap] at close
  exact close

-- 301:4-48 figure LargeCircleWinding | A continuous argument of the image gains one full turn per degree.
theorem figure_5_32 {P : ℂ[X]} (monic : P.Monic) (nonconstant : 0 < P.natDegree)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, (∀ z : ℂ, ‖z‖ = r → ‖P.eval z / z^P.natDegree - 1‖ < ε) ∧
      ∃ phase : ℝ → ℝ, Continuous phase ∧
        (∀ θ, ∃ ρ : ℝ, 0 < ρ ∧ P.eval (circleMap 0 r θ) = circleMap 0 ρ (phase θ)) ∧
        phase (2*π) - phase 0 = P.natDegree * (2*π) ∧ phase 0 < phase (2*π) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), smallRelativeError monic (lt_min positive zero_lt_one)]
    with r radiusPositive close
  refine ⟨fun z onCircle => (close z onCircle).trans_le (min_le_left _ _), ?_⟩
  let ratio (θ : ℝ) := P.eval (circleMap 0 r θ) / (circleMap 0 r θ)^P.natDegree
  have avoidsCut (θ : ℝ) : ratio θ ∈ slitPlane := by
    have small : ‖ratio θ - 1‖ < 1 :=
      (close _ ((norm_circleMap_zero r θ).trans (abs_of_pos radiusPositive))).trans_le
        (min_le_right _ _)
    simpa only [add_sub_cancel] using mem_slitPlane_of_norm_lt_one small
  have leadNonzero (θ : ℝ) : (circleMap 0 r θ)^P.natDegree ≠ 0 :=
    pow_ne_zero _ (circleMap_ne_center radiusPositive.ne')
  have circleContinuous : Continuous (circleMap 0 r) := by
    unfold circleMap
    fun_prop
  have ratioContinuous : Continuous ratio :=
    (P.continuous.comp circleContinuous).div (circleContinuous.pow _) leadNonzero
  -- Only the relative factor needs a single-valued argument. It returns to its initial value.
  let phase (θ : ℝ) := (P.natDegree : ℝ) * θ + (ratio θ).arg
  have correctionContinuous : Continuous (fun θ => (ratio θ).arg) :=
    continuousOn_arg.comp_continuous ratioContinuous avoidsCut
  have gain : phase (2*π) - phase 0 = P.natDegree * (2*π) := by
    have returns : circleMap 0 r (2*π) = circleMap 0 r 0 := by
      simpa only [zero_add] using periodic_circleMap 0 r 0
    unfold phase ratio
    rw [returns]
    ring
  refine ⟨phase, (continuous_const.mul continuous_id).add correctionContinuous, ?_, gain,
    sub_pos.mp (by rw [gain]; positivity)⟩
  intro θ
  refine ⟨r^P.natDegree * ‖ratio θ‖, mul_pos (pow_pos radiusPositive _)
    (norm_pos_iff.mpr (slitPlane_ne_zero (avoidsCut θ))), ?_⟩
  unfold phase
  rw [← circleMap_zero_mul, ← circleMap_zero_pow, circleMap_zero ‖ratio θ‖,
    norm_mul_exp_arg_mul_I, mul_comm]
  exact (div_mul_cancel₀ _ (leadNonzero θ)).symm

-- 302:4-303:6 theorem ComplexRoot | Nonconstant complex polynomials have roots.
abbrev theorem_5_5_2 := @Complex.exists_root

-- 302:63-66 claim BoundedComplexSubsequence | Note 26: bounded sequences in a closed disk have convergent subsequences there.
theorem p302_l63 (u : ℕ → ℂ) (R : ℝ) (h : ∀ n, ‖u n‖ ≤ R) :
    ∃ x ∈ Metric.closedBall (0:ℂ) R, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  (isCompact_closedBall _ _).tendsto_subseq (fun n => by simpa using h n)

-- 302:63-66 claim DiskMinimum | The same compactness gives a minimum on any nonempty closed disk.
theorem p302_l65 {R : ℝ} (h : 0 ≤ R) {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.closedBall 0 R)) :
    ∃ x ∈ Metric.closedBall 0 R, IsMinOn g (Metric.closedBall 0 R) x :=
  (isCompact_closedBall _ _).exists_isMinOn ⟨0,Metric.mem_closedBall_self h⟩ hg

-- 303:12-29 remark ConjugateRoots | Conjugation preserves sums, products and real-polynomial zeros.
theorem remark_5_5_2 (p : ℝ[X]) (z w : ℂ) (h : aeval z p = 0) :
    conj (z+w) = conj z+conj w ∧ conj (z*w) = conj z*conj w ∧ aeval (conj z) p = 0 :=
  ⟨map_add _ _ _,map_mul _ _ _,by simp [aeval_conj,h]⟩

-- 303:30-45 corollary ComplexFactorization | (5.132) Roots as a multiset, ignoring only their order.
theorem corollary_5_5_2_1 (p : ℂ[X]) :
    p = C p.leadingCoeff * (p.roots.map (X - C ·)).prod :=
  (IsAlgClosed.splits p).eq_prod_roots

-- 303:46-304:9 corollary RealFactorDegrees | Each nonconstant irreducible real factor is linear or quadratic.
theorem corollary_5_5_2_2 {p : ℝ[X]} (h : Irreducible p) :
    p.natDegree = 1 ∨ p.natDegree = 2 := by
  have u := h.natDegree_le_two
  have l := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible h)
  omega

-- 304:4-9 claim RealConjugateFactor | A nonreal zero yields the specified real quadratic divisor.
abbrev p304_l04 := @Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero

-- 304:10-15 definition RootOrder | Multiplicity in the grouped factorization.
abbrev p304_l10 (p : ℂ[X]) (z : ℂ) := p.rootMultiplicity z

-- 304:16-20 corollary DerivativeRootOrder | In characteristic zero multiplicity drops by one.
abbrev corollary_5_5_2_3 := @Polynomial.derivative_rootMultiplicity_of_root

-- 304:21-29 claim MonicRootReduction | The monic associate of P/gcd(P,P′) has exactly the original distinct roots, all simple.
theorem p304_l21 (P : ℂ[X]) (hp : P ≠ 0) :
    let Q := EuclideanDomain.gcd P P.derivative
    let R := P/Q
    let T := R * C R.leadingCoeff⁻¹
    T.Monic ∧ ∀ z, (T.IsRoot z ↔ P.IsRoot z) ∧ (P.IsRoot z → T.rootMultiplicity z = 1) := by
  let Q := EuclideanDomain.gcd P P.derivative
  let R := P/Q
  have k := exercise_5_3_12_c P hp
  have r : R ≠ 0 := right_ne_zero_of_mul (show Q*R ≠ 0 by rw [show Q*R = P from k.1]; exact hp)
  have m := monic_mul_leadingCoeff_inv r
  refine ⟨m,fun z => ?_⟩
  have e : (R*C R.leadingCoeff⁻¹).rootMultiplicity z = R.rootMultiplicity z := by
    rw [rootMultiplicity_mul m.ne_zero,rootMultiplicity_C,add_zero]
  refine ⟨?_,fun h => e.trans ((k.2 z).2 h)⟩
  rw [← rootMultiplicity_pos m.ne_zero,e,rootMultiplicity_pos r]
  exact (k.2 z).1

-- 304:30-40 claim PolynomialDivision | Split off the polynomial part; nonconstant denominator gives a strictly smaller remainder.
theorem p304_l30 (P Q : ℂ[X]) (h : 0 < Q.degree) :
    P = Q*(P/Q)+P%Q ∧ (P%Q).degree < Q.degree :=
  ⟨(EuclideanDomain.div_add_mod P Q).symm,degree_mod_lt _ (by intro k; simp [k] at h)⟩

-- 304:41-58 corollary ComplexPartialFractions | (5.134) Cleared identity for powers of distinct monic linear factors.
abbrev corollary_5_5_2_4_a := @Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow

-- 305:4-37 corollary RealPartialFractions | (5.135) Monic coprime linear and quadratic factors with remainders of smaller degree.
abbrev corollary_5_5_2_4_b := @Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow

-- 305:38-51 claim UndeterminedCoefficients | Uniqueness of the degree-bounded cleared representation.
abbrev p305_l38 := @Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique

def numerator17 (x : ℝ) := 2*x^6+3*x^5+6*x^4+6*x^3+10*x^2+3*x+2
def denominator17 (x : ℝ) := x^7+3*x^6+5*x^5+7*x^4+7*x^3+5*x^2+3*x+1

-- 305:52-306:48 open example example_5_5_17 | The printed coefficients −2 and +1 for the two higher linear denominators give the wrong value already at zero.
-- 306:35-48 counterexample WrongPartialFractions | Direct mismatch at a nonpole.
theorem example_5_5_17_obstruction : numerator17 0/denominator17 0 ≠ 1-2+1+(-1)+1 := by
  norm_num [numerator17,denominator17]

-- 305:52-306:48 correction CorrectPartialFractions | Factor the denominator and interchange the absolute values of the two disputed coefficients.
theorem example_5_5_17_corrected (x : ℝ) (h : x ≠ -1) :
    denominator17 x = (x+1)^3*(x^2+1)^2 ∧
    numerator17 x/denominator17 x =
      1/(x+1)-1/(x+1)^2+2/(x+1)^3+(x-1)/(x^2+1)+(x+1)/(x^2+1)^2 := by
  have k : denominator17 x = (x+1)^3*(x^2+1)^2 := by unfold denominator17; ring
  have l : x+1 ≠ 0 := by intro k; apply h; linarith
  refine ⟨k,?_⟩; rw [k]; unfold numerator17; field_simp; ring

abbrev FourCoordinates := @p296_l08
abbrev VerticalStrip := @example_5_5_9
abbrev HorizontalStrip := @example_5_5_10
abbrev OppositeRotations := @p296_l19_obstruction
abbrev QuarterTurn := @example_5_5_11
abbrev QuarterDisk := @example_5_5_12
abbrev UpperHalfDisk := @example_5_5_13
abbrev SquareFibers := @example_5_5_14
abbrev PowerDisk := @example_5_5_15
abbrev ComplexContinuity := @p298_l10
abbrev ComplexDifferential := @p298_l17
abbrev ComplexDifferentiation := @example_5_5_16
abbrev ShiftedPolynomialRate := @p298_l40
abbrev PowerSeriesSmooth := @theorem_5_5_1
abbrev TermwisePowerDerivatives := @p299_l08
abbrev LocalComplexSeries := @p300_l31
abbrev PowerSeriesInterior := @p300_l40
abbrev ComplexTaylorNeighborhood := @corollary_5_5_1_a
abbrev TaylorAnalyticCriterion := @corollary_5_5_1_b
abbrev HolomorphicAnalytic := @p300_l49
abbrev ComplexRoot := @theorem_5_5_2
abbrev ConstantPolynomial := @p300_l56_obstruction
abbrev LargeCircleWinding := @figure_5_32
abbrev BoundedComplexSubsequence := @p302_l63
abbrev DiskMinimum := @p302_l65
abbrev ConjugateRoots := @remark_5_5_2
abbrev ComplexFactorization := @corollary_5_5_2_1
abbrev RealFactorDegrees := @corollary_5_5_2_2
abbrev RealConjugateFactor := @p304_l04
abbrev RootOrder := @p304_l10
abbrev DerivativeRootOrder := @corollary_5_5_2_3
abbrev MonicRootReduction := @p304_l21
abbrev PolynomialDivision := @p304_l30
abbrev ComplexPartialFractions := @corollary_5_5_2_4_a
abbrev RealPartialFractions := @corollary_5_5_2_4_b
abbrev UndeterminedCoefficients := @p305_l38
abbrev WrongPartialFractions := @example_5_5_17_obstruction
abbrev CorrectPartialFractions := @example_5_5_17_corrected

end
end Zorich.MathematicalAnalysis1.Chapter05
