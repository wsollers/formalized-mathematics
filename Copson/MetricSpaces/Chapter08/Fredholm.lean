import Copson.MetricSpaces.Chapter08.Contractions
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set Metric Filter Topology Function MeasureTheory
open scoped Interval
namespace Copson.MetricSpaces.Chapter08

abbrev p133_l08 (a b : ℝ) := C(Icc a b, ℝ)
abbrev IntervalFunctions := p133_l08

variable {a b scale M k δ : ℝ}
variable (order : a ≤ b)

theorem p133_l10 (x y : IntervalFunctions a b) :
    dist x y = ⨆ s, |x s-y s| := by simp only [ContinuousMap.dist_eq_iSup, Real.dist_eq]
abbrev IntervalUniformDistance := @p133_l10

theorem p133_l09 (a b : ℝ) : CompleteSpace (IntervalFunctions a b) := inferInstance
abbrev CompleteIntervalFunctions := p133_l09

def extendInterval (x : IntervalFunctions a b) (t : ℝ) := x (projIcc a b order t)
lemma extend_continuous (x : IntervalFunctions a b) : Continuous (extendInterval order x) :=
  x.continuous.comp continuous_projIcc

abbrev Kernel := ℝ × ℝ → ℝ
def integralRegion (a b : ℝ) (upper : ℝ → ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a (upper p.1)}

structure IntegralData (a b : ℝ) (upper : ℝ → ℝ) (K : Kernel) : Prop where
  limit : Continuous upper
  range : MapsTo upper (Icc a b) (Icc a b)
  regular : ContinuousOn K (integralRegion a b upper)

variable {upper : ℝ → ℝ} {K : Kernel}

lemma kernel_bound (data : IntegralData a b upper K) :
    ∃ M, 0 < M ∧ ∀ p ∈ integralRegion a b upper, |K p| ≤ M := by
  have compact : IsCompact (integralRegion a b upper) := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (s := Icc a b ×ˢ Icc a b)
    · exact (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (data.limit.comp continuous_fst)))
    · exact fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans (data.range hp.1).2⟩
  obtain ⟨C, bound⟩ := compact.exists_bound_of_continuousOn data.regular
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun p hp => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (bound p hp).trans (le_max_right _ _)

def integralPart (upper : ℝ → ℝ) (K : Kernel) (x : IntervalFunctions a b) (s : Icc a b) :=
  ∫ t in a..upper s, K (s,t) * extendInterval order x t

lemma integralPart_continuous (data : IntegralData a b upper K) (x : IntervalFunctions a b) :
    Continuous (integralPart order upper K x) := by
  let clipped := fun (s : Icc a b) (t : ℝ) => max a (min t (upper s))
  have regular : Continuous (uncurry fun (s : Icc a b) t =>
      K (s, clipped s t) * extendInterval order x t) := by
    have joint : Continuous (fun p : Icc a b × ℝ => ((p.1 : ℝ), clipped p.1 p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.max
        (continuous_snd.min (data.limit.comp (continuous_subtype_val.comp continuous_fst))))
    exact (data.regular.comp_continuous joint (fun p =>
      ⟨p.1.property, le_max_left _ _, max_le (data.range p.1.property).1 (min_le_right _ _)⟩)).mul
      ((extend_continuous order x).comp continuous_snd)
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := a) (μ := volume) regular (data.limit.comp continuous_subtype_val)).congr
  intro s
  apply intervalIntegral.integral_congr
  intro t ht
  change t ∈ uIcc a (upper s) at ht
  rw [uIcc_of_le (data.range s.property).1] at ht
  simp [clipped, min_eq_left ht.2, max_eq_right ht.1]

def integralStep (data : IntegralData a b upper K) (φ : IntervalFunctions a b)
    (scale : ℝ) (x : IntervalFunctions a b) : IntervalFunctions a b :=
  ⟨fun s => φ s + scale * integralPart order upper K x s,
    φ.continuous.add (continuous_const.mul (integralPart_continuous order data x))⟩

lemma row_integrable (data : IntegralData a b upper K) (x : IntervalFunctions a b) (s : Icc a b) :
    IntervalIntegrable (fun t => K (s,t)*extendInterval order x t) volume a (upper s) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (data.range s.property).1]
  exact (data.regular.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ ht => ⟨s.property, ht⟩)).mul (extend_continuous order x).continuousOn

lemma integral_difference (data : IntegralData a b upper K) (φ x y : IntervalFunctions a b)
    (scale : ℝ) (s : Icc a b) :
    integralStep order data φ scale x s - integralStep order data φ scale y s =
      scale * ∫ t in a..upper s, K (s,t) * (extendInterval order x t - extendInterval order y t) := by
  simp only [integralStep, integralPart, ContinuousMap.coe_mk, mul_sub]
  rw [intervalIntegral.integral_sub (row_integrable order data x s) (row_integrable order data y s)]
  ring

lemma integral_estimate (data : IntegralData a b upper K) (positive : 0 < M)
    (bound : ∀ p ∈ integralRegion a b upper, |K p| ≤ M)
    (φ x y : IntervalFunctions a b) (scale : ℝ) (s : Icc a b) :
    dist (integralStep order data φ scale x s) (integralStep order data φ scale y s) ≤
      |scale| * M*(b-a)*dist x y := by
  rw [Real.dist_eq, integral_difference order data, abs_mul]
  have interval := data.range s.property
  have estimate : ‖∫ t in a..upper s, K (s,t) * (extendInterval order x t - extendInterval order y t)‖
      ≤ M * dist x y * |upper s - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le interval.1] at ht
    rw [Real.norm_eq_abs, abs_mul, ← Real.dist_eq]
    exact mul_le_mul (bound (s,t) ⟨s.property, ht.1.le, ht.2⟩)
      (ContinuousMap.dist_apply_le_dist (f := x) (g := y) (projIcc a b order t))
      dist_nonneg positive.le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr interval.1)] at estimate
  apply (mul_le_mul_of_nonneg_left estimate (abs_nonneg scale)).trans
  nlinarith [mul_nonneg (show 0 ≤ |scale| * M*dist x y by positivity) (sub_nonneg.mpr interval.2)]

abbrev square := fun (a b : ℝ) => Icc a b ×ˢ Icc a b

variable (regular : ContinuousOn K (square a b)) (φ : IntervalFunctions a b)

def squareData (regular : ContinuousOn K (square a b)) :
    IntegralData a b (fun _ => b) K :=
  ⟨continuous_const, fun _ hs => ⟨hs.1.trans hs.2, le_rfl⟩, regular⟩

def p133_l11 (regular : ContinuousOn K (square a b)) (φ : IntervalFunctions a b) (scale : ℝ) :=
  integralStep order (squareData regular) φ scale
abbrev FredholmStep := @p133_l11

include regular in
theorem p133_l18 : ∃ m M : ℝ, 0 < M ∧ (∀ t, |φ t| ≤ m) ∧ ∀ p ∈ square a b, |K p| ≤ M := by
  obtain ⟨M, positive, bound⟩ := kernel_bound (squareData regular)
  refine ⟨dist φ 0, M, positive, fun t => ?_, bound⟩
  simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := φ) (g := 0) t
abbrev CompactKernelAndDatumBounds := @p133_l18

theorem p133_l21 (positive : 0 < M) (bound : ∀ p ∈ square a b, |K p| ≤ M)
    (scale : ℝ) (x y : IntervalFunctions a b) (s : Icc a b) :
    dist (FredholmStep order regular φ scale x s) (FredholmStep order regular φ scale y s)
      ≤ |scale| * M*(b-a)*dist x y :=
  integral_estimate order (squareData regular) positive bound φ x y scale s
abbrev FredholmPointEstimate := @p133_l21

theorem p133_l24 (positive : 0 < M) (bound : ∀ p ∈ square a b, |K p| ≤ M)
    (small : |scale| * M*(b-a) ≤ k) (x y : IntervalFunctions a b) :
    dist (FredholmStep order regular φ scale x) (FredholmStep order regular φ scale y) ≤ k * dist x y := by
  have width := sub_nonneg.mpr order
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small (show 0 ≤ dist x y from dist_nonneg))
  exact (ContinuousMap.dist_le (by positivity)).mpr
    (p133_l21 order regular φ positive bound scale x y)
abbrev FredholmUniformEstimate := @p133_l24

theorem p133_l28 (scale : ℝ) : FredholmStep order regular φ scale 0 = φ := by
  ext s
  simp [FredholmStep, p133_l11, integralStep, integralPart, extendInterval]
abbrev FredholmAtZero := @p133_l28

theorem p133_l30 (positive : 0 < M) (bound : ∀ p ∈ square a b, |K p| ≤ M)
    (small : |scale| * M*(b-a) ≤ k) (ratio : k ∈ Ioo (0 : ℝ) 1)
    {m : ℝ} (size : ∀ s, |φ s| ≤ m) (large : m/(1-k) < δ) :
    ∃! x, x ∈ ball 0 δ ∧ FredholmStep order regular φ scale x = x := by
  have nonneg := (abs_nonneg _).trans (size ⟨a,le_rfl,order⟩)
  have fits := (div_lt_iff₀ (sub_pos.mpr ratio.2)).mp large
  have radius := pos_of_mul_pos_left (nonneg.trans_lt fits) (sub_nonneg.mpr ratio.2.le)
  apply p118_l27 radius ⟨⟨ratio.1, fun x _ y _ =>
    p133_l24 order regular φ positive bound small x y⟩, ratio.2⟩
  rw [p133_l28, dist_comm]
  exact ((ContinuousMap.dist_le nonneg).mpr fun s => by simpa [Real.dist_eq] using size s).trans_lt fits
abbrev FredholmBallSolution := @p133_l30

theorem p133_l03 : ∀ᶠ scale in 𝓝 (0 : ℝ), ∃! x, FredholmStep order regular φ scale x = x := by
  obtain ⟨M, positive, bound⟩ := kernel_bound (squareData regular)
  have width := sub_nonneg.mpr order
  have continuousFactor : Continuous (fun r : ℝ => |r| * M*(b-a)) := by fun_prop
  have near : ∀ᶠ r in 𝓝 (0 : ℝ), |r| * M*(b-a) < 1 :=
    (continuousFactor.tendsto 0).eventually
      (gt_mem_nhds (show |(0 : ℝ)| * M*(b-a) < 1 by simp))
  exact near.mono fun r small => globalFixed (by positivity) small
    (p133_l24 order regular φ positive bound le_rfl)
abbrev FredholmExistenceUniqueness := @p133_l03

theorem p134_l05 :
    ∀ᶠ scale in 𝓝 (0 : ℝ), ∀ x, FredholmStep order regular 0 scale x = x ↔ x = 0 := by
  filter_upwards [p133_l03 order regular 0] with r unique x
  exact ⟨fun fixed => unique.unique fixed (p133_l28 order regular 0 r),
    fun eq => eq.symm ▸ p133_l28 order regular 0 r⟩
abbrev FredholmHomogeneousKernelTrivial := @p134_l05

theorem p134_l08 {x y : IntervalFunctions a b} (solves : FredholmStep order regular φ scale x = x)
    (null : FredholmStep order regular 0 scale y = y) : FredholmStep order regular φ scale (x+y) = x+y := by
  ext s
  have first := DFunLike.congr_fun solves s
  have second := DFunLike.congr_fun null s
  have extend_sum (t : ℝ) : extendInterval order (x+y) t =
      extendInterval order x t + extendInterval order y t := rfl
  simp only [FredholmStep, p133_l11, integralStep, integralPart, ContinuousMap.coe_mk,
    ContinuousMap.zero_apply, ContinuousMap.add_apply, extend_sum, mul_add] at first second ⊢
  rw [intervalIntegral.integral_add (row_integrable order (squareData regular) x s)
    (row_integrable order (squareData regular) y s)]
  linarith
abbrev FredholmSuperposition := @p134_l08

end Copson.MetricSpaces.Chapter08
