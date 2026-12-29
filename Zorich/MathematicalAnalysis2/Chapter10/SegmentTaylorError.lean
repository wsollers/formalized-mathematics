import Zorich.MathematicalAnalysis2.Chapter10.TaylorFormula
import Zorich.MathematicalAnalysis2.Chapter10.CurveIncrementComparison
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentialsByOrder
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Asymptotics Filter Topology Set

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x h : X} {M : ℝ}

-- On the interval [0,t], apply §10.4 Problem 1 to the comparison
-- function M ‖h‖^(n+1) s^(n+1)/(n+1)!, with s = tu.
theorem segmentPowerComparison {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : ℝ → Z} {n : ℕ} (regular : ContinuousOn G (Icc (0 : ℝ) 1))
    (estimate : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ G s ∧
      ‖deriv G s‖ ≤ M / n.factorial * ‖(s : K) • h‖ ^ n * ‖h‖)
    {t : ℝ} (positive : 0 < t) (upper : t ≤ 1) :
    ‖G t - G 0‖ ≤ M / (n + 1).factorial * ‖(t : K) • h‖ ^ (n + 1) := by
  let C := M / (n + 1).factorial * ‖(t : K) • h‖ ^ (n + 1)
  have inside : MapsTo (fun u => t * u) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
    intro u hu
    exact ⟨mul_pos positive hu.1, (mul_lt_of_lt_one_right positive hu.2).trans_le upper⟩
  have closed : MapsTo (fun u => t * u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro u hu
    exact ⟨mul_nonneg positive.le hu.1, (mul_le_of_le_one_right positive.le hu.2).trans upper⟩
  have scaled (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :=
    (estimate _ (inside hu)).1.hasDerivAt.scomp u ((hasDerivAt_id' u).const_mul t)
  have model (u : ℝ) := (hasDerivAt_pow (n + 1) u).const_mul C
  have bound : ∀ u ∈ Ioo (0 : ℝ) 1, ‖deriv (G ∘ (fun s => t * s)) u‖ ≤
      deriv (fun s => C * s ^ (n + 1)) u := by
    intro u hu
    rw [(scaled u hu).deriv, (model u).deriv, mul_one, norm_smul, Real.norm_of_nonneg positive.le]
    apply (mul_le_mul_of_nonneg_left (estimate _ (inside hu)).2 positive.le).trans_eq
    dsimp only [C]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (mul_pos positive hu.1),
      norm_smul, RCLike.norm_ofReal, abs_of_pos positive, Nat.factorial_succ, Nat.cast_mul,
      Nat.add_sub_cancel, mul_pow, mul_pow, pow_succ, mul_pow]
    field_simp
  have result := exercise_10_4_1
    (regular.comp (continuous_const.mul continuous_id).continuousOn closed)
    (continuous_const.mul (continuous_id.pow _)).continuousOn
    (fun u hu => (scaled u hu).differentiableAt) (fun u _ => (model u).differentiableAt) bound
  simpa only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, id_eq, mul_one, mul_zero, one_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero] using result

-- The parameter is real even for complex X and Y. On the line the
-- increment in X is sh, so its little-o remainder is also o(s).
private theorem derivativeOnRay {L : continuousLinearSubspace K X Y} {t : ℝ}
    (tangent : definition_10_3_2 U f ((t : K) • h) L) :
    letI := NormedSpace.restrictScalars ℝ K Y
    HasDerivAt (fun s : ℝ => f ((s : K) • h)) (L.val h) t := by
  letI := NormedSpace.restrictScalars ℝ K Y
  obtain ⟨inside, α, expansion⟩ := tangent
  let step := fun s : ℝ => (s : K) • h
  have line : Continuous step := RCLike.continuous_ofReal.smul continuous_const
  have small : Tendsto step (𝓝 0) (𝓝 0) := by simpa [step] using line.tendsto 0
  have near := ((continuousAt_const (y := (t : K) • h)).add (line.continuousAt (x := 0)))
  have admissible := near.preimage_mem_nhds (t := U) (by
    simpa [step] using mem_interior_iff_mem_nhds.mp inside)
  have scale : step =O[𝓝 0] (fun s => s) := by
    apply IsBigO.of_bound ‖h‖
    filter_upwards with s
    simp only [step, norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs, mul_comm, le_refl]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply (((remainderLittleONhds inside expansion).comp_tendsto small).trans_isBigO scale).congr'
    _ EventuallyEq.rfl
  filter_upwards [admissible] with s hs
  dsimp only [step, Function.comp_apply]
  rw [RCLike.ofReal_add, add_smul, expansion.1 _ hs, map_smul]
  change _ = (s : K) • L.val h + α _ - (s : K) • L.val h
  rw [add_sub_cancel_left]

variable (K U f x h) in
def segmentTaylorError (n : ℕ) (t : ℝ) : Y :=
  f (segmentPoint K x h t) - taylorPolynomial K U f x n ((t : K) • h)

theorem segmentTaylorError_zero (n : ℕ) : segmentTaylorError K U f x h n 0 = 0 := by
  simp [segmentTaylorError, segmentPoint, taylorPolynomial_atZero]

private theorem operatorEstimate (L : continuousLinearSubspace K X Y) (v : X) :
    ‖L.val v‖ ≤ ‖L‖ * ‖v‖ :=
  formula_10_28 L.val ((finiteLinearNorm_iff_continuous L.val).mpr L.property) v

-- PDF 111:32–44. Supplied solution to §10.6.4 Problem 1(a).
-- At order zero the polynomial is constant. For higher orders,
-- the derivative of the error is the error for f′ evaluated at h.
theorem exercise_10_6_1_a (n : ℕ) (domain : IsOpen U)
    (smooth : continuousOrder K U f n)
    (contained : ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x h t ∈ U)
    (top : ∀ t ∈ Ioo (0 : ℝ) 1,
      segmentPoint K x h t ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (bound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(definition_10_5_1 K U f (n + 1)).representative (segmentPoint K x h t)‖ ≤ M) :
    letI := NormedSpace.restrictScalars ℝ K Y
    let g := segmentTaylorError K U f x h n
    ContinuousOn g (Icc (0 : ℝ) 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ g t ∧ ‖deriv g t‖ ≤ M / n.factorial * ‖(t : K) • h‖ ^ n * ‖h‖ := by
  induction n generalizing Y U with
  | zero =>
    letI := NormedSpace.restrictScalars ℝ K Y
    constructor
    · have regular : ContinuousOn f U := smooth.2
      unfold segmentTaylorError
      simpa only [taylorPolynomial_zeroOrder, Function.comp_def, Pi.sub_def]
        using (regular.comp continuousSegmentPoint.continuousOn (show MapsTo
          (segmentPoint K x h) (Icc (0 : ℝ) 1) U from fun _ ht => contained _ ht)).sub
          (continuousOn_const (c := f x))
    intro t ht
    let L := tangentRepresentative K U f (segmentPoint K x h t)
    have tangent : definition_10_3_2 U f (x + (t : K) • h) L :=
      tangentRepresentativeAt (K := K) (U := U) (f := f) (top t ht)
    obtain ⟨constant, zero⟩ := example_10_3_1 K (x := (t : K) • h) (U := univ)
      (by simp) (fun z _ => taylorPolynomial_zeroOrder K U f x z)
    have polynomial := differentialAt_spec constant
    rw [zero] at polynomial
    have difference := translatedDifference tangent polynomial
    rw [sub_zero] at difference
    have derivative : HasDerivAt (segmentTaylorError K U f x h 0) (L.val h) t :=
      derivativeOnRay difference
    refine ⟨derivative.differentiableAt, ?_⟩
    rw [derivative.deriv, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    exact (operatorEstimate L h).trans (mul_le_mul_of_nonneg_right (bound t ht) (norm_nonneg _))
  | succ n previous =>
    letI := NormedSpace.restrictScalars ℝ K Y
    let D : DifferentialMapping X (continuousLinearSubspace K X Y) := definition_10_5_1 K U f 1
    have existsOn : U ⊆ (definition_10_5_1 K D.domain D.representative n).domain := by
      exact smooth.1.trans (TaylorShift.domain K U f n).subset
    have same : D.domain = U := Set.Subset.antisymm (derivativeDomainSubset K U f 1)
      (existsOn.trans (derivativeDomainSubset K D.domain D.representative n))
    have regular : continuousOrder K D.domain D.representative n :=
      ⟨same.subset.trans existsOn, (TaylorShift.continuous_shift K U f n smooth.2).mono same.subset⟩
    have next : ∀ t ∈ Ioo (0 : ℝ) 1, segmentPoint K x h t ∈
        (definition_10_5_1 K D.domain D.representative (n + 1)).domain := by
      exact fun t ht => (TaylorShift.domain K U f (n + 1)).subset (top t ht)
    have estimate : ∀ t ∈ Ioo (0 : ℝ) 1, ‖(definition_10_5_1 K D.domain D.representative
        (n + 1)).representative (segmentPoint K x h t)‖ ≤ M := by
      intro t ht
      exact (TaylorShift.norm_shift K U f (n + 1) _).trans_le (bound t ht)
    -- Induct on the operator-valued mapping D on the same open set.
    have smaller := previous (same.symm ▸ domain) regular
      (fun t ht => same.symm.subset (contained t ht)) next estimate
    let G := segmentTaylorError K D.domain D.representative x h n
    have atStart : x ∈ U := by
      simpa [segmentPoint] using contained 0 (left_mem_Icc.mpr zero_le_one)
    have derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (segmentTaylorError K U f x h (n + 1)) ((G t).val h) t := by
      have first : definition_10_3_1 U f (x + (t : K) • h) K :=
        same.symm.subset (contained t ht)
      obtain ⟨d, value⟩ := taylorPolynomial_derivative n (smooth.1 atStart) ((t : K) • h)
      have polynomial := differentialAt_spec d
      rw [value] at polynomial
      exact derivativeOnRay (translatedDifference (tangentRepresentativeAt first) polynomial)
    refine ⟨fun t ht => (derivative t ht).continuousAt.continuousWithinAt, ?_⟩
    intro t ht
    have curve := derivative t (Ioo_subset_Icc_self ht)
    refine ⟨curve.differentiableAt, ?_⟩
    rw [curve.deriv]
    apply (operatorEstimate (G t) h).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    letI := NormedSpace.restrictScalars ℝ K ↥(continuousLinearSubspace K X Y)
    -- Apply the power comparison to G up to t. Its initial error is zero.
    have comparison := segmentPowerComparison (G := G) smaller.1 smaller.2 ht.1 ht.2.le
    simpa only [G, segmentTaylorError_zero, sub_zero] using comparison

abbrev TaylorErrorDerivativeBound := @exercise_10_6_1_a

-- PDF 111:45–47. Supplied solution to §10.6.4 Problem 1(b).
-- At t = 1, the power comparison applies on the entire segment.
theorem exercise_10_6_1_b (n : ℕ) (domain : IsOpen U)
    (smooth : continuousOrder K U f n)
    (contained : ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x h t ∈ U)
    (top : ∀ t ∈ Ioo (0 : ℝ) 1,
      segmentPoint K x h t ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (bound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(definition_10_5_1 K U f (n + 1)).representative (segmentPoint K x h t)‖ ≤ M) :
    let g := segmentTaylorError K U f x h n
    ‖g 1 - g 0‖ ≤ M / (n + 1).factorial * ‖h‖ ^ (n + 1) := by
  letI := NormedSpace.restrictScalars ℝ K Y
  obtain ⟨regular, estimate⟩ := exercise_10_6_1_a n domain smooth contained top bound
  have endpoint := segmentPowerComparison regular estimate zero_lt_one le_rfl
  simpa only [RCLike.ofReal_one, one_smul] using endpoint

abbrev TaylorErrorIncrementBound := @exercise_10_6_1_b

-- PDF 111:48–52, 56–58. Supplied solution to §10.6.4 Problem 1(c).
-- The error vanishes at zero, and the other endpoint gives the
-- remainder of the polynomial based at x with increment h.
theorem exercise_10_6_1_c (n : ℕ) (domain : IsOpen U)
    (smooth : continuousOrder K U f n)
    (contained : ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x h t ∈ U)
    (top : ∀ t ∈ Ioo (0 : ℝ) 1,
      segmentPoint K x h t ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (bound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(definition_10_5_1 K U f (n + 1)).representative (segmentPoint K x h t)‖ ≤ M) :
    ‖f (x + h) - taylorPolynomial K U f x n h‖ ≤
      M / (n + 1).factorial * ‖h‖ ^ (n + 1) := by
  have increment := exercise_10_6_1_b n domain smooth contained top bound
  dsimp only at increment
  rw [segmentTaylorError_zero, sub_zero] at increment
  simpa only [segmentTaylorError, segmentPoint, RCLike.ofReal_one, one_smul] using increment

abbrev TaylorFormulaWithBoundedRemainder := @exercise_10_6_1_c

end
end Zorich.MathematicalAnalysis2.Chapter10
