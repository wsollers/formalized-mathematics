import Copson.MetricSpaces.Chapter08.Volterra
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Function Set MeasureTheory
open scoped Interval
namespace Copson.MetricSpaces.Chapter08

variable {a b : ℝ} {K : Kernel}

private lemma triangleSwap {s : ℝ} (ordered : a ≤ s) {g : ℝ → ℝ → ℝ}
    (regular : Continuous (uncurry g)) :
    (∫ u in a..s, ∫ t in a..u, g u t) = ∫ t in a..s, ∫ u in t..s, g u t := by
  let inside := {p : ℝ × ℝ | p.2 ≤ p.1}
  let cut := fun u t => inside.indicator (uncurry g) (u,t)
  have measurable : MeasurableSet inside := (isClosed_le continuous_snd continuous_fst).measurableSet
  have finite : Integrable (uncurry cut)
      ((volume.restrict (Icc a s)).prod (volume.restrict (Icc a s))) := by
    rw [Measure.prod_restrict]
    exact (regular.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).indicator measurable
  rw [intervalIntegral.integral_of_le ordered, intervalIntegral.integral_of_le ordered,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap (f := cut) finite).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have sectionEq : cut u = (Iic u).indicator (g u) := by
      ext t
      simp [cut, inside, indicator, uncurry]
    have interval : Icc a s ∩ Iic u = Icc a u :=
      Set.ext fun t => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hu.2⟩, h.2⟩⟩
    change (∫ t in a..u, g u t) = ∫ t in Icc a s, cut u t
    rw [sectionEq, setIntegral_indicator measurableSet_Iic, interval,
      intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have sectionEq : (fun u => cut u t) = (Ici t).indicator (fun u => g u t) := by
      ext u
      simp [cut, inside, indicator, uncurry]
    have interval : Icc a s ∩ Ici t = Icc t s :=
      Set.ext fun u => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
    change (∫ u in Icc a s, cut u t) = ∫ u in t..s, g u t
    rw [sectionEq, setIntegral_indicator measurableSet_Ici, interval,
      intervalIntegral.integral_of_le ht.2, integral_Icc_eq_integral_Ioc]

private lemma extendKernel (ordered : a ≤ b) (regular : ContinuousOn K (triangle a b)) :
    ∃ H : Kernel, Continuous H ∧ EqOn H K (triangle a b) := by
  let clip := fun u => (projIcc a b ordered u : ℝ)
  let project := fun p : ℝ × ℝ => (clip p.1, min (clip p.1) (clip p.2))
  have continuous : Continuous clip := continuous_subtype_val.comp continuous_projIcc
  have joint : Continuous project := (continuous.comp continuous_fst).prodMk
    ((continuous.comp continuous_fst).min (continuous.comp continuous_snd))
  have range (p) : project p ∈ triangle a b := by
    have member (u) : clip u ∈ Icc a b := (projIcc a b ordered u).property
    exact ⟨member p.1, le_min (member p.1).1 (member p.2).1, min_le_left _ _⟩
  refine ⟨K ∘ project, regular.comp_continuous joint range, fun p hp => ?_⟩
  have second : p.2 ∈ Icc a b := ⟨hp.2.1, hp.2.2.trans hp.1.2⟩
  simp [project, clip, projIcc_of_mem ordered hp.1, projIcc_of_mem ordered second,
    min_eq_right (show p.2 ≤ p.1 from hp.2.2)]

private lemma extendIterate (ordered : a ≤ b) (regular : ContinuousOn K (triangle a b))
    (n : ℕ) : ∃ H : Kernel, Continuous H ∧ EqOn H (IteratedKernel K n) (triangle a b) := by
  induction n with
  | zero => exact extendKernel ordered regular
  | succ n previous =>
    obtain ⟨H, continuousH, agreesH⟩ := extendKernel ordered regular
    obtain ⟨J, continuousJ, agreesJ⟩ := previous
    let g := fun (p : ℝ × ℝ) (u : ℝ) => H (p.1,u) * J (u,p.2)
    have joint : Continuous (uncurry g) :=
      (continuousH.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (continuousJ.comp (continuous_snd.prodMk continuous_fst.snd))
    have upper := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := a) joint continuous_fst
    have lower := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := a) joint continuous_snd
    refine ⟨_, upper.sub lower, ?_⟩
    intro p hp
    have row : Continuous (g p) := joint.comp (continuous_const.prodMk continuous_id)
    change (∫ u in a..p.1, g p u) - (∫ u in a..p.2, g p u) = _
    rw [intervalIntegral.integral_interval_sub_left (row.intervalIntegrable _ _)
      (row.intervalIntegrable _ _)]
    change _ = ∫ u in p.2..p.1, K (p.1,u) * IteratedKernel K n (u,p.2)
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show p.2 ≤ p.1 from hp.2.2)] at hu
    have lower := hp.2.1.trans hu.1
    exact congrArg₂ (· * ·) (agreesH (show (p.1,u) ∈ triangle a b from ⟨hp.1, lower, hu.2⟩))
      (agreesJ (show (u,p.2) ∈ triangle a b from
        ⟨⟨lower, hu.2.trans hp.1.2⟩, hp.2.1, hu.1⟩))

variable (order : a ≤ b) (regular : ContinuousOn K (triangle a b))

include regular in
private lemma nestedKernel (n : ℕ) (x : IntervalFunctions a b) (s : Icc a b) :
    (∫ u in a..(s : ℝ), K (s,u) *
      ∫ t in a..u, IteratedKernel K n (u,t) * extendInterval order x t) =
    ∫ t in a..(s : ℝ), IteratedKernel K (n+1) (s,t) * extendInterval order x t := by
  obtain ⟨H, continuousH, agreesH⟩ := extendKernel order regular
  obtain ⟨J, continuousJ, agreesJ⟩ := extendIterate order regular n
  let g := fun u t => (H (s,u) * J (u,t)) * extendInterval order x t
  have joint : Continuous (uncurry g) :=
    ((continuousH.comp ((continuous_const (y := (s : ℝ))).prodMk continuous_fst)).mul
      continuousJ).mul ((extend_continuous order x).comp continuous_snd)
  refine Eq.trans ?_ ((triangleSwap s.property.1 joint).trans ?_)
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le s.property.1] at hu
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.1] at ht
    dsimp only [g]
    rw [agreesH (show ((s : ℝ),u) ∈ triangle a b from ⟨s.property, hu⟩),
      agreesJ (show (u,t) ∈ triangle a b from ⟨⟨hu.1, hu.2.trans s.property.2⟩, ht⟩), mul_assoc]
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le s.property.1] at ht
    change _ = (∫ u in t..(s : ℝ), K (s,u) * IteratedKernel K n (u,t)) * extendInterval order x t
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.2] at hu
    have lower := ht.1.trans hu.1
    dsimp only [g]
    rw [agreesH (show ((s : ℝ),u) ∈ triangle a b from ⟨s.property, lower, hu.2⟩),
      agreesJ (show (u,t) ∈ triangle a b from ⟨⟨lower, hu.2.trans s.property.2⟩, ht.1, hu.1⟩)]

theorem p135_l21 (scale : ℝ) (n : ℕ) (x : IntervalFunctions a b) (s : Icc a b) :
    (VolterraStep order regular 0 scale)^[n+1] x s =
      scale^(n+1) * ∫ t in a..(s : ℝ), IteratedKernel K n (s,t) * extendInterval order x t := by
  induction n generalizing s with
  | zero => simp [VolterraStep, p134_l23, integralStep, integralPart, IteratedKernel, p135_l11]
  | succ n previous =>
    let linear := VolterraStep order regular 0 scale
    rw [iterate_succ_apply']
    change (0 : IntervalFunctions a b) s +
      scale * (∫ u in a..(s : ℝ), K (s,u) * extendInterval order (linear^[n+1] x) u) = _
    rw [ContinuousMap.zero_apply, zero_add, ← nestedKernel order regular, pow_succ' scale (n+1),
      mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le s.property.1] at hu
    have member : u ∈ Icc a b := ⟨hu.1, hu.2.trans s.property.2⟩
    change K (s,u) * ((VolterraStep order regular 0 scale)^[n+1] x) (projIcc a b order u) = _
    rw [projIcc_of_mem order member, previous ⟨u,member⟩, mul_left_comm]
abbrev VolterraPowerKernelFormula := @p135_l21

-- Integrals stop at `s` because of Errata Copson-049.
theorem p135_l09_kernel (φ : IntervalFunctions a b) (scale : ℝ) (n : ℕ)
    (x : IntervalFunctions a b) (s : Icc a b) :
    (VolterraStep order regular φ scale)^[n+1] x s =
      φ s + (∑ i ∈ Finset.range n, scale^(i+1) *
        ∫ t in a..(s : ℝ), IteratedKernel K i (s,t) * extendInterval order φ t) +
      scale^(n+1) * ∫ t in a..(s : ℝ), IteratedKernel K n (s,t) * extendInterval order x t := by
  rw [p135_l09_corrected order regular φ scale (n+1) x, Finset.sum_range_succ',
    ContinuousMap.add_apply, ContinuousMap.add_apply, iterate_zero_apply, add_comm _ (φ s),
    p135_l21 order regular scale n x s]
  congr 1
  congr 1
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => p135_l21 order regular scale i φ s
abbrev VolterraAffineKernelExpansion := @p135_l09_kernel

theorem p135_l21_b (φ : IntervalFunctions a b) (scale : ℝ) (n : ℕ)
    (x y : IntervalFunctions a b) (s : Icc a b) :
    let step := VolterraStep order regular φ scale
    step^[n+1] x s - step^[n+1] y s =
      scale^(n+1) * ∫ t in a..(s : ℝ), IteratedKernel K n (s,t) *
        (extendInterval order x t - extendInterval order y t) := by
  intro step
  let linear := VolterraStep order regular 0 scale
  have difference (m : ℕ) : step^[m] x - step^[m] y = linear^[m] (x-y) := by
    induction m with
    | zero => rfl
    | succ m previous =>
      rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ← previous]
      ext u
      rw [ContinuousMap.sub_apply]
      change integralStep order (triangleData regular) φ scale _ u -
        integralStep order (triangleData regular) φ scale _ u = _
      rw [integral_difference]
      simp [linear, VolterraStep, p134_l23, integralStep, integralPart, extendInterval]
  rw [← ContinuousMap.sub_apply, difference]
  exact p135_l21 order regular scale n (x-y) s
abbrev VolterraPowerDifferenceKernel := @p135_l21_b

theorem p135_l22 {M : ℝ} (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (φ : IntervalFunctions a b) (scale : ℝ) (n : ℕ)
    (x y : IntervalFunctions a b) (s : Icc a b) :
    let step := VolterraStep order regular φ scale
    let weight := fun t : ℝ => M^(n+1) * ((s : ℝ)-t)^n / (n.factorial : ℝ)
    dist (step^[n+1] x s) (step^[n+1] y s) ≤
      |scale|^(n+1) * ∫ t in a..(s : ℝ), weight t * |extendInterval order x t - extendInterval order y t| := by
  intro step weight
  have weightContinuous : Continuous weight := by unfold weight; fun_prop
  have gapContinuous := (extend_continuous order x).sub (extend_continuous order y)
  rw [Real.dist_eq, p135_l21_b order regular φ scale n x y s, abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le s.property.1
    (Filter.Eventually.of_forall fun t ht => ?_)
    ((weightContinuous.mul gapContinuous.abs).intervalIntegrable _ _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (p135_l17 positive bound n (s,t) ⟨s.property, ht.1.le, ht.2⟩) (abs_nonneg _)
abbrev KernelWeightedGapEstimate := @p135_l22

end Copson.MetricSpaces.Chapter08
