import Copson.MetricSpaces.Chapter04.RadialMeans

noncomputable section
open Metric Set Filter Topology
namespace Copson.MetricSpaces.Chapter04

def exercise_4_11_carrier := {f : ℂ → ℂ // DifferentiableOn ℂ f disc ∧
  (∀ z ∉ disc, f z = 0) ∧ BddAbove (range (radial f))}
abbrev HardyDisc := exercise_4_11_carrier

theorem exercise_4_11_bound (f : ℂ → ℂ) :
    BddAbove (range (radial f)) ↔ BddAbove (range fun r : Radius =>
      ∫ θ in -Real.pi..Real.pi, ‖f (circleMap 0 r.val θ)‖ ^ 2) := by
  have positive := Real.two_pi_pos
  constructor
  · rintro ⟨bound, controls⟩
    refine ⟨2 * Real.pi * bound ^ 2, ?_⟩
    rintro _ ⟨r, rfl⟩
    have squared := pow_le_pow_left₀ (radialNonneg f r) (controls (mem_range_self r)) 2
    rw [exercise_4_11_integral, inv_mul_le_iff₀ positive] at squared
    exact squared
  · rintro ⟨bound, controls⟩
    refine ⟨Real.sqrt ((2 * Real.pi)⁻¹ * bound), ?_⟩
    rintro _ ⟨r, rfl⟩
    rw [← Real.sqrt_sq (radialNonneg f r), exercise_4_11_integral]
    exact Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (controls (mem_range_self r)) (inv_nonneg.mpr positive.le))
abbrev HardyIntegralBoundCriterion := exercise_4_11_bound

def exercise_4_11_distance (f g : HardyDisc) := ⨆ r : Radius, radial (f.val - g.val) r
abbrev HardyDistance := exercise_4_11_distance

lemma circleBound (f g : HardyDisc) (r : Radius) :
    radial (f.val - g.val) r ≤ HardyDistance f g := by
  obtain ⟨a, first⟩ := f.property.2.2
  obtain ⟨b, second⟩ := g.property.2.2
  apply le_ciSup (f := radial (f.val - g.val)) _ r
  refine ⟨a + b, ?_⟩
  rintro _ ⟨s, rfl⟩
  rw [sub_eq_add_neg]
  apply (radialTriangle f.property.1.continuousOn g.property.1.continuousOn.neg s).trans
  have same : radial (-g.val) s = radial g.val s := by simp [radial]
  rw [same]
  exact add_le_add (first (mem_range_self s)) (second (mem_range_self s))

lemma hardyNonneg (f g : HardyDisc) : 0 ≤ HardyDistance f g :=
  (radialNonneg _ _).trans (circleBound f g ⟨0, le_rfl, one_pos⟩)

lemma interiorEstimate (f g : HardyDisc) (outer : Radius) {z : ℂ} (inside : ‖z‖ < outer.val) :
    dist (f.val z) (g.val z) ≤ outer.val / (outer.val - ‖z‖) * HardyDistance f g := by
  rw [dist_eq_norm]
  exact (exercise_4_11_ii (f.property.1.sub g.property.1) outer inside).trans
    (mul_le_mul_of_nonneg_left (circleBound _ _ _)
      (div_nonneg outer.property.1 (sub_nonneg.mpr inside.le)))

theorem exercise_4_11_i : Chapter02.IsMetric HardyDistance := by
  constructor
  · intro f g
    constructor
    · intro zero
      apply Subtype.ext
      funext z
      by_cases member : z ∈ disc
      · have smaller : ‖z‖ < 1 := by simpa [disc, mem_ball] using member
        obtain ⟨radius, inside, valid⟩ := exists_between smaller
        have bound := interiorEstimate f g ⟨radius, (norm_nonneg _).trans inside.le, valid⟩ inside
        rw [zero, mul_zero] at bound
        exact eq_of_dist_eq_zero (bound.antisymm dist_nonneg)
      · exact (f.property.2.1 _ member).trans (g.property.2.1 _ member).symm
    · rintro rfl
      simp [HardyDistance, exercise_4_11_distance, radial, Real.circleAverage_const]
  · intro f g h
    apply ciSup_le
    intro r
    have bound := radialTriangle (g.property.1.continuousOn.sub f.property.1.continuousOn)
      (f.property.1.continuousOn.sub h.property.1.continuousOn) r
    change radial ((g.val - f.val) + (f.val - h.val)) r ≤
      radial (g.val - f.val) r + radial (f.val - h.val) r at bound
    rw [sub_add_sub_cancel, radialSymmetry g.val f.val] at bound
    exact bound.trans (add_le_add (circleBound _ _ _) (circleBound _ _ _))
abbrev HardyRadialMetric := exercise_4_11_i

private lemma discCauchy {terms : ℕ → HardyDisc} (cauchy : CauchyFor HardyDistance terms)
    (inner : Radius) : UniformCauchySeqOn (fun n => (terms n).val) atTop
      (closedBall (0 : ℂ) inner.val) := by
  obtain ⟨radius, larger, valid⟩ := exists_between inner.property.2
  let outer : Radius := ⟨radius, inner.property.1.trans larger.le, valid⟩
  let factor := radius / (radius - inner.val)
  have positive : 0 < factor := div_pos (inner.property.1.trans_lt larger) (sub_pos.mpr larger)
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε tolerance
  obtain ⟨start, bound⟩ := cauchy (ε / factor) (div_pos tolerance positive)
  refine ⟨start, fun m lateM n lateN z inside => ?_⟩
  have size : ‖z‖ ≤ inner.val := by simpa [mem_closedBall] using inside
  apply (interiorEstimate (terms m) (terms n) outer (size.trans_lt larger)).trans_lt
  apply lt_of_le_of_lt _ ((lt_div_iff₀' positive).mp (bound m lateM n lateN))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left outer.property.1
    (sub_pos.mpr larger) (sub_le_sub_left size _)) (hardyNonneg _ _)

private lemma discLimits {terms : ℕ → HardyDisc} (cauchy : CauchyFor HardyDistance terms) :
    ∃ limit : ℂ → ℂ, DifferentiableOn ℂ limit disc ∧ (∀ z ∉ disc, limit z = 0) ∧
      ∀ r : Radius, TendstoUniformlyOn (fun n => (terms n).val) limit atTop
        (closedBall (0 : ℂ) r.val) := by
  have pointCauchy (z : ℂ) : CauchySeq (fun n => (terms n).val z) := by
    by_cases member : z ∈ disc
    · have small : ‖z‖ < 1 := by simpa [disc, mem_ball] using member
      have control := discCauchy cauchy ⟨‖z‖, norm_nonneg _, small⟩
      exact control.cauchy_map (by simp [mem_closedBall] : z ∈ closedBall (0 : ℂ) ‖z‖)
    · have zero : (fun n => (terms n).val z) = fun _ => 0 :=
        funext fun n => (terms n).property.2.1 _ member
      rw [zero]
      exact tendsto_const_nhds.cauchySeq
  choose limit converges using fun z => cauchySeq_tendsto_of_complete (pointCauchy z)
  have uniform (r : Radius) :=
    (discCauchy cauchy r).tendstoUniformlyOn_of_tendsto (f := limit) (fun z _ => converges z)
  refine ⟨limit, ?_, ?_, uniform⟩
  · have locally : TendstoLocallyUniformlyOn (fun n => (terms n).val) limit atTop disc := by
      apply Metric.tendstoLocallyUniformlyOn_iff.mpr
      intro ε positive z member
      obtain ⟨radius, inside, valid⟩ := exists_between (mem_ball.mp member)
      exact ⟨closedBall 0 radius, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem inside),
        Metric.tendstoUniformlyOn_iff.mp (uniform ⟨radius, dist_nonneg.trans inside.le, valid⟩)
          ε positive⟩
    exact locally.differentiableOn (Eventually.of_forall fun n => (terms n).property.1) isOpen_ball
  · intro z outside
    exact tendsto_nhds_unique (converges z)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        ((terms n).property.2.1 _ outside).symm))

theorem exercise_4_11_iii : CompleteFor HardyDistance := by
  intro terms cauchy
  obtain ⟨limit, regular, outside, uniform⟩ := discLimits cauchy
  have tail (ε : ℝ) (positive : 0 < ε) :
      ∃ start, ∀ n ≥ start, ∀ r : Radius, radial ((terms n).val - limit) r ≤ ε := by
    obtain ⟨start, bound⟩ := cauchy (ε / 2) (half_pos positive)
    refine ⟨start, fun n late r => ?_⟩
    obtain ⟨m, later, close⟩ := ((eventually_ge_atTop start).and
      (Metric.tendstoUniformlyOn_iff.mp (uniform r) _ (half_pos positive))).exists
    have small : radial (limit - (terms m).val) r ≤ ε / 2 := by
      apply radialUniformBound (regular.continuousOn.sub (terms m).property.1.continuousOn) r
        (half_pos positive).le
      intro z member
      rw [abs_of_nonneg r.property.1] at member
      exact (dist_eq_norm _ _).symm.trans_le (close z (mem_sphere.mp member).le).le
    have step := radialTriangle (f := (terms n).val - (terms m).val)
      (g := (terms m).val - limit)
      ((terms n).property.1.continuousOn.sub (terms m).property.1.continuousOn)
      ((terms m).property.1.continuousOn.sub regular.continuousOn) r
    rw [sub_add_sub_cancel, radialSymmetry (terms m).val limit] at step
    linarith [circleBound (terms n) (terms m) r, bound n late m later]
  have bounded : BddAbove (range (radial limit)) := by
    obtain ⟨n, close⟩ := tail 1 one_pos
    obtain ⟨bound, controls⟩ := (terms n).property.2.2
    refine ⟨1 + bound, ?_⟩
    rintro _ ⟨r, rfl⟩
    have step := radialTriangle (f := limit - (terms n).val) (g := (terms n).val)
      (regular.continuousOn.sub (terms n).property.1.continuousOn)
      (terms n).property.1.continuousOn r
    rw [sub_add_cancel, radialSymmetry] at step
    exact step.trans (add_le_add (close n le_rfl r) (controls (mem_range_self r)))
  let target : HardyDisc := ⟨limit, regular, outside, bounded⟩
  refine ⟨target, Metric.tendsto_nhds.mpr fun ε positive => ?_⟩
  obtain ⟨start, close⟩ := tail _ (half_pos positive)
  filter_upwards [eventually_ge_atTop start] with n late
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hardyNonneg _ _)]
  exact (ciSup_le (close n late)).trans_lt (half_lt_self positive)
abbrev CompleteHardyDisc := exercise_4_11_iii

end Copson.MetricSpaces.Chapter04
