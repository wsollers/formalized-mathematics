import Zorich.MathematicalAnalysis2.Chapter09.Density

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace Filter Topology MeasureTheory
open Zorich.MathematicalAnalysis1.Chapter06

variable {a b p : ℝ}

-- PDF 32:5–6. For the Riemann classes use a fixed sequence of
-- tagged partitions of decreasing mesh, as in Volume I §6.1.
namespace RationalSteps

def tolerance (n : ℕ) := 1 / ((n : ℝ)+1)

lemma positive (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

lemma shrinking : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def partition (ab : a < b) (n : ℕ) : Tagged a b := (p353_l24 ab (positive n)).choose

lemma fine (ab : a < b) (n : ℕ) : p353_l13 (partition ab n).p < tolerance n :=
  (p353_l24 ab (positive n)).choose_spec

-- Each stair function is bounded and continuous away from the cuts.
-- The criterion of §6.1 therefore puts it in the original space.
private lemma properStair (ab : a < b) (P : Division a b) (v : ℕ → ℝ) :
    Proper (stair P v) a b := by
  apply (theorem_6_1 ab).mpr
  constructor
  · refine ⟨∑ i ∈ Finset.range P.n, |v i|, ?_⟩
    intro x _
    unfold stair
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases member : x ∈ Ioc (P.x i) (P.x (i+1))
    · rw [indicator_of_mem member]
    · rw [indicator_of_notMem member, abs_zero]
      exact abs_nonneg _
  · have cuts : ∀ᵐ x ∂volume, x ∉ range P.x :=
      ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using
        (countable_range P.x).measure_zero volume)
    filter_upwards [cuts] with x outside inside
    obtain ⟨i, index, here⟩ := locate P inside
    have right := here.2.lt_of_ne (fun e => outside ⟨_,e.symm⟩)
    have agrees : stair P v =ᶠ[𝓝 x] fun _ => v i := by
      filter_upwards [Ioo_mem_nhds here.1 right] with t member
      exact stair_at P v index ⟨member.1, member.2.le⟩
    exact (continuousAt_const.congr_of_eventuallyEq agrees).continuousWithinAt

abbrev Heights (ab : a < b) (n : ℕ) := Fin (partition ab n).p.n → ℚ

def values (ab : a < b) (n : ℕ) (q : Heights ab n) (i : ℕ) : ℝ :=
  if h : i < (partition ab n).p.n then (q ⟨i,h⟩ : ℝ) else 0

def step (ab : a < b) (n : ℕ) (q : Heights ab n) : RiemannRepresentative a b :=
  ⟨_, properStair ab (partition ab n).p (values ab n q)⟩

def family (ab : a < b) : Set (RiemannClasses a b) :=
  ⋃ n : ℕ, range fun q : Heights ab n => Quotient.mk (p021_l19 a b) (step ab n q)

lemma countable (ab : a < b) : (family ab).Countable :=
  countable_iUnion fun _ => countable_range _

-- Round each sampled value to a rational within the mesh tolerance.
private lemma rounded (ab : a < b) (f : ℝ → ℝ) (n : ℕ) :
    ∃ q : Heights ab n, ∀ i < (partition ab n).p.n,
      dist (values ab n q i) (f ((partition ab n).t i)) < tolerance n := by
  have dense : DenseRange (fun q : ℚ => (q : ℝ)) := example_9_2_6
  choose q close using fun i : Fin (partition ab n).p.n =>
    Metric.denseRange_iff.mp dense (f ((partition ab n).t i)) _ (positive n)
  refine ⟨q, fun i hi => ?_⟩
  rw [values, dif_pos hi, dist_comm]
  exact close ⟨i,hi⟩

def sample (ab : a < b) (f : ℝ → ℝ) (n : ℕ) : RiemannRepresentative a b :=
  step ab n (rounded ab f n).choose

private lemma sampleNear (ab : a < b) (f : ℝ → ℝ) (n : ℕ) {x : ℝ}
    (member : x ∈ Ioc a b) :
    ∃ t ∈ Icc a b, dist t x < tolerance n ∧
      dist ((sample ab f n).val x) (f t) < tolerance n := by
  let P := partition ab n
  obtain ⟨i,index,here⟩ := locate P.p member
  have tag := P.mem i index
  refine ⟨P.t i, inside P.p index tag, ?_, ?_⟩
  · apply lt_of_le_of_lt _ ((width_le P.p index).trans_lt (fine ab n))
    rw [Real.dist_eq, abs_le]
    unfold dx
    constructor <;> linarith [here.1,here.2,tag.1,tag.2]
  · let q := (rounded ab f n).choose
    change dist (stair P.p (values ab n q) x) (f (P.t i)) < tolerance n
    rw [stair_at P.p _ index here]
    exact (rounded ab f n).choose_spec i index

-- At every relative continuity point the tag and the rounded
-- function value are both close, with the same tolerance.
private lemma sampleLimit (ab : a < b) (f : ℝ → ℝ) {x : ℝ} (member : x ∈ Ioc a b)
    (continuous : ContinuousWithinAt f (Icc a b) x) :
    Tendsto (fun n => (sample ab f n).val x) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, variation⟩ := Metric.continuousWithinAt_iff.mp continuous _ (half_pos hε)
  filter_upwards [shrinking.eventually (gt_mem_nhds hδ),
    shrinking.eventually (gt_mem_nhds (half_pos hε))] with n short accurate
  obtain ⟨t,inside,near,rounding⟩ := sampleNear ab f n member
  exact (dist_triangle _ (f t) _).trans_lt
    ((add_lt_add (rounding.trans accurate) (variation inside (near.trans short))).trans_eq
      (add_halves ε))

end RationalSteps

namespace RationalSteps

-- The power of the error has a single integrable constant majorant.
-- The argument repeats the convergence proof for stair functions in
-- Volume I §6.1, now with the additional rational rounding error.
lemma approximation (ab : a < b) (hp : 1 ≤ p) (f : RiemannRepresentative a b) :
    Tendsto (fun n => p020_l40 a b p f.val (sample ab f.val n).val) atTop (𝓝 0) := by
  have exponent := zero_lt_one.trans_le hp
  let μ := volume.restrict (Ioc a b)
  let error := fun n x => |f.val x - (sample ab f.val n).val x| ^ p
  have measurable (n : ℕ) : AEStronglyMeasurable (error n) μ := by
    have difference : Proper (f.val - (sample ab f.val n).val) a b := by
      simpa [sub_eq_add_neg] using proposition_6_1_4_a f.property
        (proposition_6_1_4_b (sample ab f.val n).property (-1))
    have integral := (bridge (exercise_6_2_4_a difference exponent.le)).1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab.le).mp integral).aestronglyMeasurable
  obtain ⟨C, bounded⟩ := proposition_6_1_1 f.property
  let majorant := fun _ : ℝ => (2*C+1) ^ p
  have integrable : Integrable majorant μ := integrableOn_const measure_Ioc_lt_top.ne
  have domination (n : ℕ) : ∀ᵐ x ∂μ, ‖error n x‖ ≤ majorant x := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with x inside
    obtain ⟨t, member, _, rounding⟩ := sampleNear ab f.val n inside
    have triangle := abs_sub_le (f.val x) (f.val t) ((sample ab f.val n).val x)
    rw [dist_comm, Real.dist_eq] at rounding
    have small : tolerance n ≤ 1 := (div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr
      (le_add_of_nonneg_left (by positivity))
    unfold error majorant
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ exponent.le
    linarith [bounded x (Ioc_subset_Icc_self inside), bounded t member,
      abs_sub (f.val x) (f.val t)]
  have convergence : ∀ᵐ x ∂μ, Tendsto (fun n => error n x) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) x)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [spread_reg f.property] with x regular inside
    have near := sampleLimit ab f.val inside (regular inside)
    have limit := ((tendsto_const_nhds (x := f.val x)).sub near).abs.rpow_const
      (Or.inr exponent.le)
    simpa only [error, sub_self, abs_zero, Real.zero_rpow exponent.ne'] using limit
  have integral := tendsto_integral_of_dominated_convergence majorant
    measurable integrable domination convergence
  have root := integral.rpow_const (Or.inr (one_div_pos.mpr exponent).le)
  simpa only [p020_l40, powerMean, intervalIntegral.integral_of_le ab.le, Pi.sub_apply,
    μ, error, integral_zero, Real.zero_rpow (one_div_pos.mpr exponent).ne'] using root

end RationalSteps

-- The partitions are independent of the functions being approximated.
-- Every height vector on one partition is finite.
theorem exercise_9_2_7_b_riemann (ab : a < b) (hp : 1 ≤ p) :
    @SeparableSpace (RiemannClasses a b) (distanceTopology (example_9_1_9 a b hp)) := by
  letI := (example_9_1_9 a b hp).toMetricSpace
  refine (definition_9_2_8 _).mpr ⟨_, RationalSteps.countable ab, Metric.dense_iff.mpr ?_⟩
  intro x r radius
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  obtain ⟨n, small⟩ := ((RationalSteps.approximation ab hp f).eventually
    (gt_mem_nhds radius)).exists
  refine ⟨Quotient.mk (p021_l19 a b) (RationalSteps.sample ab f.val n),
    mem_ball'.mpr small, mem_iUnion.mpr ⟨n, ?_⟩⟩
  exact ⟨_,rfl⟩

theorem exercise_9_2_7_b_first (ab : a < b) :
    @SeparableSpace (RiemannClasses a b) (distanceTopology (example_9_1_9 a b (le_refl (1:ℝ)))) :=
  exercise_9_2_7_b_riemann ab le_rfl

abbrev SeparableRiemannClasses := @exercise_9_2_7_b_riemann
abbrev SeparableFirstPowerClasses := @exercise_9_2_7_b_first

end
end Zorich.MathematicalAnalysis2.Chapter09
