import Vasudeva.MetricSpaces.Chapter00.Integration
import Vasudeva.MetricSpaces.Chapter01.Differentiable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology MeasureTheory intervalIntegral
variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E]

def area (a b : ℝ) (f g : ℝ → E) := ∫ x in a..b, ‖f x - g x‖

lemma areaTriangle {f g h : ℝ → E} (order : a ≤ b)
    (first : IntervalIntegrable f volume a b) (middle : IntervalIntegrable g volume a b)
    (last : IntervalIntegrable h volume a b) :
    area a b f h ≤ area a b f g + area a b g h := by
  unfold area
  rw [← intervalIntegral.integral_add (first.sub middle).norm (middle.sub last).norm]
  exact integral_mono_on order (first.sub last).norm
    ((first.sub middle).norm.add (middle.sub last).norm) (fun t _ => p030_l24 _ _ (g t))

lemma areaZero {f g : ℝ → E} (order : a < b) (left : Continuous f) (right : Continuous g)
    (zero : area a b f g = 0) : EqOn f g (Icc a b) := by
  intro t inside
  by_contra different
  have strict := integral_lt_integral_of_continuousOn_of_le_of_exists_lt order
    (continuousOn_const (c := (0 : ℝ))) (left.sub right).norm.continuousOn
    (fun _ _ => norm_nonneg _) ⟨t, inside, norm_pos_iff.mpr (sub_ne_zero.mpr different)⟩
  unfold area at zero
  simpa [zero] using strict

def extension (order : a ≤ b) (f : C(Icc a b, E)) (t : ℝ) := f (projIcc a b order t)
def areaDistance (order : a ≤ b) (f g : C(Icc a b, E)) :=
  area a b (extension order f) (extension order g)

-- `a < b` added because of Errata Vasudeva-009.
theorem example_1_2_2_x (E : Type*) [NormedAddCommGroup E] (order : a < b) :
    definition_1_2_1 (areaDistance (E := E) order.le) := by
  have regular (f : C(Icc a b, E)) : Continuous (extension order.le f) :=
    f.continuous.comp continuous_projIcc
  refine ⟨inferInstance, fun _ _ => integral_nonneg_of_forall order.le (fun _ => norm_nonneg _),
    ?_, ?_, fun f g h => areaTriangle order.le ((regular f).intervalIntegrable _ _)
      ((regular g).intervalIntegrable _ _) ((regular h).intervalIntegrable _ _)⟩
  · intro f g
    constructor
    · intro zero
      ext t
      simpa [extension] using areaZero order (regular f) (regular g) zero t.property
    · rintro rfl; simp [areaDistance, area]
  · intro f g
    exact integral_congr (fun _ _ => norm_sub_rev _ _)
abbrev AreaBetweenContinuousGraphs := @example_1_2_2_x

theorem p040_l11_counterexample (a : ℝ) :
    ¬definition_1_2_1 (areaDistance (E := ℝ) (le_refl a)) := by
  intro laws
  have equal := (laws.zero 0 1).mp (by simp [areaDistance, area])
  have impossible := DFunLike.congr_fun equal ⟨a, le_rfl, le_rfl⟩
  norm_num at impossible
abbrev SingletonIntervalLosesSeparation := p040_l11_counterexample

abbrev RiemannCurves (a b : ℝ) := {f : ℝ → ℝ // Chapter00.RiemannData f a b}

def endpointJump (a t : ℝ) : ℝ := if t = a then 0 else 1

theorem example_1_2_6 (order : a ≤ b) :
    let d := fun f g : RiemannCurves a b => area a b f.val g.val
    definition_1_2_5 d ∧ ¬definition_1_2_1 d ∧
    ∃ f g : RiemannCurves a b, f.val = endpointJump a ∧ g.val = (fun _ => 1) ∧
      d f g = 0 ∧ f.val a ≠ g.val a := by
  intro d
  let one : RiemannCurves a b := ⟨fun _ => 1, intervalIntegrable_const,
    ⟨1, fun _ _ => by simp⟩, Eventually.of_forall fun _ => continuousWithinAt_const⟩
  have away : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), t ≠ a :=
    ae_restrict_of_ae (volume.ae_ne a)
  have jumpData : Chapter00.RiemannData (endpointJump a) a b := by
    constructor
    · apply one.property.integrable.congr_uIoo
      rw [uIoo_of_le order]
      intro t inside
      simp [one, endpointJump, inside.1.ne']
    · exact ⟨1, fun t _ => by unfold endpointJump; split <;> norm_num⟩
    · filter_upwards [away] with t different
      apply ContinuousAt.continuousWithinAt
      exact (continuousAt_const (y := (1 : ℝ))).congr
        ((eventually_ne_nhds different).mono fun s ne => by simp [endpointJump, ne])
  let jump : RiemannCurves a b := ⟨endpointJump a, jumpData⟩
  have zero : d jump one = 0 := by
    change (∫ t in a..b, ‖endpointJump a t - 1‖) = 0
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℝ)]
    exact integral_congr_Ioo_of_le order fun t inside => by simp [endpointJump, inside.1.ne']
  have different : jump.val a ≠ one.val a := by simp [jump, one, endpointJump]
  refine ⟨⟨⟨one⟩, fun _ _ => integral_nonneg_of_forall order (fun _ => norm_nonneg _),
    fun f => by simp [d, area], fun _ _ => integral_congr fun _ _ => norm_sub_rev _ _,
    fun f g h => areaTriangle order f.property.integrable g.property.integrable
      h.property.integrable⟩, fun metric => ?_, jump, one, rfl, rfl, zero, different⟩
  exact different (congrArg (fun f : RiemannCurves a b => f.val a)
    ((metric.zero jump one).mp zero))
abbrev RiemannAreaPseudometric := @example_1_2_6

theorem example_1_3_5_i (order : a < b) (u : ℕ → C(Icc a b, E)) (f : C(Icc a b, E)) :
    Approaches (areaDistance order.le) u f ↔
      Tendsto (fun n => ∫ t in a..b,
        ‖extension order.le (u n) t - extension order.le f t‖) atTop (𝓝 0) := by
  letI := (example_1_2_2_x E order).space
  exact p045_l13 u f
abbrev AreaConvergenceCriterion := @example_1_3_5_i

def ramp (n : ℕ) : UnitCurve := ⟨fun x => min 1 (((n : ℝ)+1)*x.val), by fun_prop⟩

theorem p050_l40 (n : ℕ) :
    areaDistance zero_le_one (ramp n) 1 = 1 / (2 * ((n : ℝ)+1)) := by
  let k := (n : ℝ)+1
  have large : 1 ≤ k := by unfold k; simp
  have positive : 0 < k := zero_lt_one.trans_le large
  have small : 1 / k ≤ 1 := (div_le_iff₀ positive).mpr (by linarith)
  let error := fun t => ‖extendCurve (ramp n) t - extendCurve 1 t‖
  have continuous : Continuous error := ((continuousExtension _).sub (continuousExtension _)).norm
  change (∫ t in (0 : ℝ)..1, error t) = 1 / (2*k)
  rw [← integral_add_adjacent_intervals (continuous.intervalIntegrable 0 (1/k))
    (continuous.intervalIntegrable _ _)]
  have first : EqOn error (fun t => 1-k*t) (Set.uIcc 0 (1/k)) := by
    rw [uIcc_of_le (by positivity)]
    intro t member
    have inside : t ∈ UnitSegment := ⟨member.1, member.2.trans small⟩
    have below : k*t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ positive).mp member.2
    simp only [error, extendCurve, projIcc_of_mem zero_le_one inside, ramp, ContinuousMap.coe_mk,
      ContinuousMap.one_apply, Real.norm_eq_abs]
    change |min 1 (k*t) - 1| = _
    rw [min_eq_right below, abs_of_nonpos (sub_nonpos.mpr below), neg_sub]
  have last : EqOn error (fun _ => 0) (Set.uIcc (1/k) 1) := by
    rw [uIcc_of_le small]
    intro t member
    have inside : t ∈ UnitSegment := ⟨(by positivity : 0 ≤ 1/k).trans member.1, member.2⟩
    have above : 1 ≤ k*t := by rw [mul_comm]; exact (div_le_iff₀ positive).mp member.1
    simp only [error, extendCurve, projIcc_of_mem zero_le_one inside, ramp, ContinuousMap.coe_mk,
      ContinuousMap.one_apply, Real.norm_eq_abs]
    change |min 1 (k*t) - 1| = _
    rw [min_eq_left above, sub_self, abs_zero]
  have linear : IntervalIntegrable (fun t => k*t) volume 0 (1/k) :=
    (continuous_id'.intervalIntegrable _ _).const_mul k
  rw [integral_congr first, integral_congr last, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_sub intervalIntegrable_const linear,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul k (fun t => t),
    integral_id, smul_eq_mul]
  field_simp
  ring
abbrev RisingRampArea := p050_l40

theorem p050_l26 :
    Approaches (areaDistance zero_le_one) ramp 1 ∧
      ¬∀ t, Tendsto (fun n => ramp n t) atTop (𝓝 ((1 : UnitCurve) t)) := by
  constructor
  · intro ε positive
    obtain ⟨N, tail⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds positive))
    refine ⟨N, fun n larger => ?_⟩
    rw [p050_l40]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])) (tail n larger)
  · intro pointwise
    have atZero := pointwise ⟨0, by norm_num⟩
    have wrong : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by simpa [ramp] using atZero
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds wrong)
abbrev AreaLimitNotPointwise := p050_l26

end Vasudeva.MetricSpaces.Chapter01
