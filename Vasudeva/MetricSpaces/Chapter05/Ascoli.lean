import Vasudeva.MetricSpaces.Chapter05.Criteria
import Vasudeva.MetricSpaces.Chapter01.Differentiable
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Topology TopologicalSpace Bornology Chapter01 Chapter02

def definition_5_5_1 (K : Set UnitCurve) :=
  ∀ ε > 0, ∃ δ > 0, ∀ f ∈ K, ∀ x y : UnitSegment, dist x y < δ → dist (f x) (f y) < ε
abbrev CommonModulus := definition_5_5_1

theorem p195_l14 (f : UnitCurve) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous f.continuous
abbrev EachCurveUniformlyContinuous := p195_l14

def definition_5_5_3 (K : Set UnitCurve) := ∃ M > 0, ∀ f ∈ K, ∀ x, |f x| ≤ M
abbrev CommonValueBound := definition_5_5_3

theorem p196_l24 (K : Set UnitCurve) : IsBounded K ↔ definition_5_5_3 K := by
  constructor
  · intro bounded
    obtain ⟨M, bound⟩ := bounded.exists_norm_le
    refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun f inside x => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans ((bound f inside).trans (le_max_left _ _))
  · rintro ⟨M, positive, bound⟩
    exact isBounded_iff_forall_norm_le.mpr ⟨M, fun f inside =>
      (ContinuousMap.norm_le f positive.le).mpr fun x => by
        simpa [Real.norm_eq_abs] using bound f inside x⟩
abbrev UniformBoundEqualsMetricBound := p196_l24

lemma compactModulus {K : Set UnitCurve} (compact : IsCompact K) : definition_5_5_1 K := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have evaluation : Continuous (fun pair : K × UnitSegment => pair.1.val pair.2) := by fun_prop
  intro ε positive
  obtain ⟨δ, small, estimate⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous evaluation) ε positive
  refine ⟨δ, small, fun f member x y near => ?_⟩
  exact estimate (a := (⟨f, member⟩, x)) (b := (⟨f, member⟩, y))
    (by simp [Prod.dist_eq, small, near])

theorem example_5_5_2_i {K : Set UnitCurve} (finite : K.Finite) : definition_5_5_1 K :=
  compactModulus finite.isCompact
abbrev FiniteFamiliesEquicontinuous := @example_5_5_2_i

theorem example_5_5_4_i {K : Set UnitCurve} (finite : K.Finite) : definition_5_5_3 K :=
  (p196_l24 K).mp finite.isBounded
abbrev FiniteFamiliesUniformlyBounded := @example_5_5_4_i

lemma primitiveEstimate (f : UnitCurve) (x y : UnitSegment) :
    dist (primitiveAt x f) (primitiveAt y f) ≤ ‖f‖ * dist x y := by
  have sum := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((continuousExtension f).intervalIntegrable (0 : ℝ) y.val)
    ((continuousExtension f).intervalIntegrable y.val x.val)
  rw [dist_eq_norm, primitiveAt, primitiveAt, ← sum, add_sub_cancel_left,
    Subtype.dist_eq, Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ =>
    f.norm_coe_le_norm (projIcc 0 1 zero_le_one t))

def primitive (f : UnitCurve) : UnitCurve :=
  ⟨fun x => primitiveAt x f, (LipschitzWith.of_dist_le_mul (K := ‖f‖₊)
    (f := fun x => primitiveAt x f) (primitiveEstimate f)).continuous⟩

def primitives := primitive '' closedBall (0 : UnitCurve) 1

theorem example_5_5_2_ii :
    (∀ g ∈ primitives, ∀ x y, dist (g x) (g y) ≤ dist x y) ∧ definition_5_5_1 primitives := by
  have bound : ∀ g ∈ primitives, ∀ x y, dist (g x) (g y) ≤ dist x y := by
    rintro _ ⟨f, member, rfl⟩ x y
    rw [mem_closedBall, dist_zero_right] at member
    exact (primitiveEstimate f x y).trans (mul_le_of_le_one_left dist_nonneg member)
  exact ⟨bound, fun ε positive => ⟨ε, positive, fun g inside x y near =>
    (bound g inside x y).trans_lt near⟩⟩
abbrev EquicontinuousUnitBallPrimitives := example_5_5_2_ii

def origin : UnitSegment := ⟨0, by norm_num⟩
def reciprocalPoint (n : ℕ) : UnitSegment :=
  ⟨stepRadius n, (radiusPositive n).le, (p177_l07.1 n).2⟩

theorem example_5_5_4_ii :
    (∀ g ∈ primitives, ∀ x : UnitSegment, |g x| ≤ x.val) ∧ definition_5_5_3 primitives := by
  have bound : ∀ g ∈ primitives, ∀ x : UnitSegment, |g x| ≤ x.val := by
    intro g inside x
    have zero : g origin = 0 := by
      obtain ⟨f, _, rfl⟩ := inside
      simp [primitive, origin, primitiveAt]
    have estimate := example_5_5_2_ii.1 g inside x origin
    rw [zero] at estimate
    simpa [Real.dist_eq, Subtype.dist_eq, origin, abs_of_nonneg x.property.1] using estimate
  exact ⟨bound, 1, one_pos, fun g inside x => (bound g inside x).trans x.property.2⟩
abbrev UnitBoundForPrimitives := example_5_5_4_ii

def hump (n : ℕ) : UnitCurve :=
  ⟨fun x => ((n : ℝ)+1)*x.val / (1 + (((n : ℝ)+1)*x.val)^2), by
    apply Continuous.div <;> first | fun_prop | intro x; positivity⟩

theorem example_5_5_2_iii :
    (∀ n, hump n (reciprocalPoint n) = 1/2 ∧ ∀ x, hump n x ≤ 1/2) ∧
      ¬definition_5_5_1 (range hump) := by
  have peak (n : ℕ) : hump n (reciprocalPoint n) = 1/2 := by
    have cancel : ((n : ℝ)+1) * stepRadius n = 1 := by unfold stepRadius; field_simp
    norm_num [hump, reciprocalPoint, cancel]
  refine ⟨fun n => ⟨peak n, fun x => ?_⟩, fun common => ?_⟩
  · change ((n : ℝ)+1)*x.val / (1 + (((n : ℝ)+1)*x.val)^2) ≤ _
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (((n : ℝ)+1)*x.val-1)]
  · obtain ⟨δ, small, controls⟩ := common (1/2) (by norm_num)
    obtain ⟨n, near⟩ := smallRadius small
    have close := controls _ (mem_range_self n) (reciprocalPoint n) origin
      (by simpa [Subtype.dist_eq, Real.dist_eq, reciprocalPoint, origin,
        abs_of_pos (radiusPositive n)] using near)
    rw [peak] at close
    norm_num [hump, origin, Real.dist_eq] at close
abbrev RationalHumpsLackCommonModulus := example_5_5_2_iii

theorem p197_l07 {K : Set UnitCurve} (bounded : definition_5_5_3 K)
    (u : ℕ → UnitCurve) (inside : ∀ n, u n ∈ K) (points : ℕ → UnitSegment) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, CauchySeq (fun n => u (φ n) (points i)) := by
  obtain ⟨M, _, controls⟩ := bounded
  let rows := fun n i => u n (points i)
  have box : IsCompact (Set.pi univ (fun _ : ℕ => Icc (-M) M)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have members (n : ℕ) : rows n ∈ Set.pi univ (fun _ : ℕ => Icc (-M) M) :=
    fun i _ => abs_le.mp (controls _ (inside n) (points i))
  obtain ⟨values, _, φ, increasing, limit⟩ := box.tendsto_subseq members
  exact ⟨φ, increasing, fun i => (tendsto_pi_nhds.mp limit i).cauchySeq⟩
abbrev SimultaneousCountableSampleSubsequence := @p197_l07

theorem equation_5_5 {K : Set UnitCurve} (common : definition_5_5_1 K) {ε : ℝ}
    (positive : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ K, ∀ x y, dist x y < δ → dist (f x) (f y) < ε/3 :=
  common _ (by positivity)
abbrev ThirdToleranceModulus := @equation_5_5

theorem p197_l34_counterexample (points : ℕ → UnitSegment) (δ : ℝ) :
    ¬ Icc (0 : ℝ) 1 ⊆ ⋃ i, Ioo ((points i).val - δ) ((points i).val - δ) := by
  intro covers
  obtain ⟨i, lower, upper⟩ := mem_iUnion.mp (covers (left_mem_Icc.mpr zero_le_one))
  exact (lt_asymm lower upper)
abbrev EqualEndpointsDoNotCover := p197_l34_counterexample

-- Balls of radius `δ` because of Errata Vasudeva-043.
theorem p197_l34_corrected {points : ℕ → UnitSegment} (dense : DenseRange points)
    {δ : ℝ} (positive : 0 < δ) :
    ∃ indices : Finset ℕ, ∀ x : UnitSegment, ∃ i ∈ indices, dist x (points i) < δ := by
  obtain ⟨indices, covers⟩ := isCompact_univ.elim_finite_subcover
    (fun i => ball (points i) δ) (fun _ => isOpen_ball) (by
      intro x _
      obtain ⟨_, ⟨i, rfl⟩, near⟩ := Metric.mem_closure_iff.mp (dense x) δ positive
      exact mem_iUnion.mpr ⟨i, near⟩)
  refine ⟨indices, fun x => ?_⟩
  obtain ⟨i, selected, near⟩ := mem_iUnion₂.mp (covers (mem_univ x))
  exact ⟨i, selected, mem_ball.mp near⟩
abbrev FiniteDenseSampleCover := @p197_l34_corrected

theorem equation_5_6 {u : ℕ → UnitCurve} {points : ℕ → UnitSegment}
    (cauchy : ∀ i, CauchySeq (fun n => u n (points i))) (indices : Finset ℕ)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i ∈ indices, dist (u m (points i)) (u n (points i)) < ε/3 := by
  choose start estimate using fun i => Metric.cauchySeq_iff.mp (cauchy i)
    (ε/3) (by positivity)
  refine ⟨indices.sup start, fun m lateM n lateN i selected => ?_⟩
  have first := Finset.le_sup (f := start) selected
  exact estimate i m (first.trans lateM) n (first.trans lateN)
abbrev SimultaneousCauchyThreshold := @equation_5_6

theorem p198_l01 {K : Set UnitCurve} (common : definition_5_5_1 K) {u : ℕ → UnitCurve}
    (inside : ∀ n, u n ∈ K) {points : ℕ → UnitSegment} (dense : DenseRange points)
    (cauchy : ∀ i, CauchySeq (fun n => u n (points i))) : CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  obtain ⟨δ, small, controls⟩ := equation_5_5 common (half_pos positive)
  obtain ⟨indices, covers⟩ := p197_l34_corrected dense small
  obtain ⟨N, estimate⟩ := equation_5_6 cauchy indices (half_pos positive)
  refine ⟨N, fun m lateM n lateN => lt_of_le_of_lt
    ((ContinuousMap.dist_le (half_pos positive).le).mpr ?_) (half_lt_self positive)⟩
  intro x
  obtain ⟨i, selected, near⟩ := covers x
  let y := points i
  have first := controls _ (inside m) x y near
  have last := controls _ (inside n) x y near
  have middle : dist (u m y) (u n y) < ε/2/3 := estimate m lateM n lateN i selected
  linarith [dist_triangle (u m x) (u m y) (u n x), dist_triangle (u m y) (u n y) (u n x),
    dist_comm (u n x) (u n y)]
abbrev DenseSamplesGiveUniformCauchy := @p198_l01

theorem theorem_5_5_5 {K : Set UnitCurve} (closed : IsClosed K) :
    IsCompact K ↔ definition_5_5_3 K ∧ definition_5_5_1 K := by
  refine ⟨fun compact => ⟨(p196_l24 K).mp compact.isBounded, compactModulus compact⟩, ?_⟩
  rintro ⟨bounded, common⟩
  apply TotallyBounded.isCompact_of_isClosed _ closed
  apply (theorem_5_1_12 K).mpr
  intro u inside
  obtain ⟨points, dense⟩ := exists_dense_seq UnitSegment
  obtain ⟨φ, increasing, cauchy⟩ := p197_l07 bounded u inside points
  exact ⟨φ, increasing, p198_l01 common (fun n => inside (φ n)) dense cauchy⟩
abbrev ArzelaAscoliOnUnitInterval := @theorem_5_5_5

end Vasudeva.MetricSpaces.Chapter05
