import Vasudeva.MetricSpaces.Chapter00.Integration

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Set Filter Topology MeasureTheory BoxIntegral

variable {a b c d value other : ℝ} {f g : ℝ → ℝ}

private theorem onPositiveSegment (order : a < b) (data : TaggedIntegral f a b value) :
    BoxIntegral.HasIntegral (segmentBox order) IntegrationParams.Riemann
      (fun x => f (x ())) (volume : Measure (Unit → ℝ)).toBoxAdditive.toSMul value := by
  rcases data with ⟨equal, _⟩ | ⟨_, integral⟩
  · exact (order.ne equal).elim
  · exact integral

private theorem coordinateInside (order : a < b) {point : Unit → ℝ}
    (inside : point ∈ Box.Icc (segmentBox order)) : point () ∈ Icc a b :=
  ⟨inside.1 (), inside.2 ()⟩

theorem p018_l25 (first : TaggedIntegral f a b value) (second : TaggedIntegral g a b other)
    (compare : ∀ x ∈ Icc a b, f x ≤ g x) : value ≤ other := by
  rcases first with ⟨rfl, rfl⟩ | ⟨order, integral⟩
  · rcases second with ⟨_, rfl⟩ | ⟨impossible, _⟩
    · exact le_rfl
    · exact (lt_irrefl _ impossible).elim
  · have difference := (onPositiveSegment order second).sub integral
    rw [← sub_nonneg, ← difference.integral_eq]
    exact BoxIntegral.integral_nonneg (fun x member =>
      sub_nonneg.mpr (compare _ (coordinateInside order member))) volume
abbrev OrderedIntegrals := @p018_l25

theorem p018_l31 (left : a ≤ c) (order : c ≤ d) (right : d ≤ b)
    (data : TaggedIntegral f a b value) (nonnegative : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∃ part, TaggedIntegral f c d part ∧ part ≤ value := by
  classical
  rcases order.eq_or_lt with rfl | strict
  · refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rcases data with ⟨_, rfl⟩ | ⟨positive, integral⟩
    · exact le_rfl
    · rw [← integral.integral_eq]
      exact BoxIntegral.integral_nonneg (fun x member =>
        nonnegative _ (coordinateInside positive member)) volume
  have positive := left.trans_lt (strict.trans_le right)
  have whole := onPositiveSegment positive data
  have nested : segmentBox strict ≤ segmentBox positive :=
    Box.le_iff_bounds.mpr ⟨fun _ => left, fun _ => right⟩
  let piece := Prepartition.single _ _ nested
  have apart : Disjoint piece.iUnion piece.compl.iUnion := by
    rw [Prepartition.iUnion_compl]
    exact disjoint_left.mpr fun _ member outside => outside.2 member
  let cover := piece.disjUnion piece.compl apart
  have partition : cover.IsPartition := by
    rw [Prepartition.isPartition_iff_iUnion_eq]
    unfold cover
    rw [Prepartition.iUnion_disjUnion, Prepartition.iUnion_compl]
    exact Subset.antisymm (union_subset piece.iUnion_subset sdiff_subset)
      fun x member => by
        by_cases inside : x ∈ piece.iUnion
        · exact Or.inl inside
        · exact Or.inr ⟨member, inside⟩
  have selected : segmentBox strict ∈ cover.boxes :=
    Prepartition.mem_disjUnion apart |>.mpr (Or.inl ((Prepartition.mem_single nested).mpr rfl))
  have sub := whole.integrable.to_subbox nested
  refine ⟨_, Or.inr ⟨strict, sub.hasIntegral⟩, ?_⟩
  rw [← whole.integral_eq]
  refine (Finset.single_le_sum (f := whole.integrable.toBoxAdditive) ?_ selected).trans_eq
    (whole.integrable.toBoxAdditive.sum_partition_boxes le_rfl partition)
  intro box belongs
  have inside := Box.le_iff_Icc.mp (cover.le_of_mem belongs)
  exact BoxIntegral.integral_nonneg (fun x member =>
    nonnegative _ (coordinateInside positive (inside member))) volume
abbrev PositiveSubintervalComparison := @p018_l31

theorem proposition_0_8_3 {F : ℕ → ℝ → ℝ} {values : RealSequence}
    (each : ∀ n, TaggedIntegral (F n) a b (values n))
    (uniform : TendstoUniformlyOn F f atTop (Icc a b)) :
    ∃ limit, TaggedIntegral f a b limit ∧ Tendsto values atTop (𝓝 limit) := by
  rcases each 0 with ⟨rfl, _⟩ | ⟨order, _⟩
  · refine ⟨0, Or.inl ⟨rfl, rfl⟩, tendsto_const_nhds.congr' (Eventually.of_forall ?_)⟩
    intro n
    rcases each n with ⟨_, zero⟩ | ⟨impossible, _⟩
    · exact zero.symm
    · exact (lt_irrefl _ impossible).elim
  let box := segmentBox order
  let μ : Measure (Unit → ℝ) := volume
  let length := μ.real box
  have nonneg : 0 ≤ length := measureReal_nonneg
  have scale {ε : ℝ} (positive : 0 < ε) : ∃ δ > 0, length * δ < ε := by
    have factor : 0 < length + 1 := by positivity
    refine ⟨ε / (length + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ factor]
    linarith
  have cauchy : CauchySeq values := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨δ, radius, small⟩ := scale positive
    obtain ⟨start, close⟩ := Metric.uniformCauchySeqOn_iff.mp uniform.uniformCauchySeqOn δ radius
    refine ⟨start, fun m first n second => ?_⟩
    have difference := (onPositiveSegment order (each m)).sub (onPositiveSegment order (each n))
    rw [dist_eq_norm, ← difference.integral_eq]
    refine (BoxIntegral.norm_integral_le_of_le_const (c := δ) ?_ μ).trans_lt small
    intro point member
    simpa only [dist_eq_norm, Pi.sub_apply] using
      (close m first n second _ (coordinateInside order member)).le
  obtain ⟨limit, tends⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨limit, Or.inr ⟨order, ?_⟩, tends⟩
  let sums := fun (h : ℝ → ℝ) (π : TaggedPrepartition box) =>
    integralSum (fun x => h (x ())) μ.toBoxAdditive.toSMul π
  have approximation : TendstoUniformlyOnFilter (fun n => sums (F n)) (sums f) atTop
      (IntegrationParams.Riemann.toFilteriUnion box ⊤) := by
    apply Metric.tendstoUniformlyOnFilter_iff.mpr
    intro ε positive
    obtain ⟨δ, radius, small⟩ := scale positive
    apply ((Metric.tendstoUniformlyOn_iff.mp uniform δ radius).prod_mk
      (IntegrationParams.Riemann.eventually_isPartition box)).mono
    rintro ⟨n, π⟩ ⟨close, partition⟩
    have total : ∑ J ∈ π.boxes, μ.real J * δ = length * δ := by
      rw [← Finset.sum_mul, ← π.toPrepartition.measure_iUnion_toReal μ,
        Prepartition.IsPartition.iUnion_eq partition]
    refine lt_of_le_of_lt ?_ (total.trans_lt small)
    change dist (sums f π) (sums (F n) π) ≤ _
    unfold sums integralSum
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun J _ => ?_
    rw [← map_sub, BoxAdditiveMap.toSMul_apply, norm_smul, Measure.toBoxAdditive_apply,
      Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    rw [← dist_eq_norm]
    exact (close _ (coordinateInside order (π.tag_mem_Icc J))).le
  exact approximation.tendsto_of_eventually_tendsto
    (Eventually.of_forall fun n => (onPositiveSegment order (each n)).tendsto) tends
abbrev UniformIntegralLimit := @proposition_0_8_3

end Vasudeva.MetricSpaces.Chapter00
