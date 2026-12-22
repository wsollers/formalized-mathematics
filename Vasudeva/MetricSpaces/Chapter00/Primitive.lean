import Vasudeva.MetricSpaces.Chapter00.Integration

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Set Filter Topology MeasureTheory BoxIntegral

variable {a b c z x y : ℝ} {f : ℝ → ℝ}

private def segmentValue (f : ℝ → ℝ) (I : Box Unit) :=
  BoxIntegral.integral I IntegrationParams.Riemann (fun p => f (p ())) BoxAdditiveMap.volume

def primitive (f : ℝ → ℝ) (a x : ℝ) :=
  if strict : a < x then segmentValue f (segmentBox strict) else 0

private theorem stepValue (strict : a < b)
    (data : BoxIntegral.Integrable (segmentBox strict) IntegrationParams.Riemann
      (fun p => f (p ())) BoxAdditiveMap.volume)
    (left : a ≤ x) (order : x < y) (right : y ≤ b) :
    primitive f a y - primitive f a x = segmentValue f (segmentBox order) := by
  have positive := left.trans_lt order
  rw [primitive, dif_pos positive]
  rcases left.eq_or_lt with rfl | before
  · simp [primitive]
  rw [primitive, dif_pos before]
  have inside : segmentBox positive ≤ segmentBox strict :=
    Box.le_iff_bounds.mpr ⟨le_rfl, fun _ => right⟩
  have interior : x ∈ Ioo ((segmentBox positive).lower ()) ((segmentBox positive).upper ()) :=
    ⟨before, order⟩
  have lower : (segmentBox positive).splitLower () x = ↑(segmentBox before) := by
    rw [Box.splitLower_def interior]
    apply congrArg (fun J : Box Unit => (J : WithBot (Box Unit)))
    apply Box.ext
    intro point
    simp [Box.mem_def, segmentBox]
  have upper : (segmentBox positive).splitUpper () x = ↑(segmentBox order) := by
    rw [Box.splitUpper_def interior]
    apply congrArg (fun J : Box Unit => (J : WithBot (Box Unit)))
    apply Box.ext
    intro point
    simp [Box.mem_def, segmentBox]
  have sum := (data.to_subbox inside).toBoxAdditive.map_split_add
    (I := segmentBox positive) le_rfl () x
  rw [lower, upper] at sum
  exact sub_eq_of_eq_add' sum.symm

private theorem orientEstimate (strict : a < b)
    (data : BoxIntegral.Integrable (segmentBox strict) IntegrationParams.Riemann
      (fun p => f (p ())) BoxAdditiveMap.volume)
    (center : c ∈ Icc a b) (inside : z ∈ Icc a b) (different : z ≠ c) {bound : ℝ}
    (estimate : ∀ {x y : ℝ} (order : x < y), a ≤ x → y ≤ b → c ∈ Icc x y →
      y - x = |z - c| → |segmentValue f (segmentBox order) - (y - x) * f c| ≤ bound) :
    |primitive f a z - primitive f a c - (z - c) * f c| ≤ bound := by
  rcases lt_or_gt_of_ne different with smaller | greater
  · have close := estimate smaller inside.1 center.2 ⟨smaller.le, le_rfl⟩
      (by rw [abs_of_neg (sub_neg.mpr smaller)]; ring)
    rw [← stepValue strict data inside.1 smaller center.2] at close
    rw [← abs_neg, show -(primitive f a z - primitive f a c - (z - c) * f c) =
      primitive f a c - primitive f a z - (c - z) * f c by ring]
    exact close
  · rw [stepValue strict data center.1 greater inside.2]
    exact estimate greater center.1 inside.2 ⟨le_rfl, greater.le⟩
      (abs_of_pos (sub_pos.mpr greater)).symm

private theorem distanceInStep (center : c ∈ Icc x y) (inside : z ∈ Icc x y) :
    |z - c| ≤ y - x := by
  rw [abs_le]
  constructor <;> linarith [center.1, center.2, inside.1, inside.2]

private theorem segmentDeviation (order : x < y) {bound : ℝ}
    (data : BoxIntegral.Integrable (segmentBox order) IntegrationParams.Riemann
      (fun p => f (p ())) (volume : Measure (Unit → ℝ)).toBoxAdditive.toSMul)
    (close : ∀ t ∈ Icc x y, ‖f t - f c‖ ≤ bound) :
    |segmentValue f (segmentBox order) - (y - x) * f c| ≤ (y - x) * bound := by
  have difference := data.hasIntegral.sub (BoxIntegral.hasIntegral_const (f c))
  have estimate := BoxIntegral.norm_integral_le_of_le_const
    (I := segmentBox order) (l := IntegrationParams.Riemann) (c := bound)
    (f := (fun p : Unit → ℝ => f (p ())) - fun _ => f c)
    (fun p member => close (p ()) ⟨member.1 (), member.2 ()⟩)
    (volume : Measure (Unit → ℝ))
  rw [difference.integral_eq, Real.norm_eq_abs, BoxAdditiveMap.toSMul_apply,
    Box.volume_apply, Fintype.prod_unique, smul_eq_mul, measureReal_def,
    Box.volume_apply', Fintype.prod_unique] at estimate
  exact estimate

theorem proposition_0_8_1 {value : ℝ} (integral : TaggedIntegral f a b value) :
    (∀ x ∈ Icc a b, TaggedIntegral f a x (primitive f a x)) ∧
    ContinuousOn (primitive f a) (Icc a b) ∧
    ∀ c ∈ Icc a b, ContinuousWithinAt f (Icc a b) c →
      HasDerivWithinAt (primitive f a) (f c) (Icc a b) c := by
  rcases integral with ⟨rfl, _⟩ | ⟨strict, tagged⟩
  · rw [Icc_self]
    refine ⟨?_, continuousOn_singleton _ _, ?_⟩
    · intro x member
      obtain rfl := mem_singleton_iff.mp member
      exact Or.inl ⟨rfl, by simp [primitive]⟩
    · intro c member _
      obtain rfl := mem_singleton_iff.mp member
      rw [hasDerivWithinAt_iff_tendsto_slope]
      simp
  have data := tagged.integrable
  refine ⟨?_, ?_, ?_⟩
  · intro x inside
    rcases inside.1.eq_or_lt with rfl | positive
    · exact Or.inl ⟨rfl, by simp [primitive]⟩
    · rw [primitive, dif_pos positive]
      exact Or.inr ⟨positive, (data.to_subbox (J := segmentBox positive)
        (Box.le_iff_bounds.mpr ⟨le_rfl, fun _ => inside.2⟩)).hasIntegral⟩
  · intro c center
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε positive
    let tag := fun _ : Unit => c
    let radius := data.convergenceR (ε / 2) 0
    have tagInside : tag ∈ Box.Icc (segmentBox strict) :=
      ⟨fun _ => center.1, fun _ => center.2⟩
    have linear : ContinuousAt (fun z : ℝ => (z - c) * f c) c := by fun_prop
    obtain ⟨δ, pos, small⟩ := Metric.continuousAt_iff.mp linear (ε / 2) (half_pos positive)
    refine ⟨min δ (radius tag).1, lt_min pos (radius tag).2, ?_⟩
    intro z inside near
    by_cases equal : z = c
    · simpa [equal] using positive
    have close : |(z - c) * f c| < ε / 2 := by
      simpa [Real.dist_eq] using small (near.trans_le (min_le_left _ _))
    have error : |primitive f a z - primitive f a c - (z - c) * f c| ≤ ε / 2 := by
      apply orientEstimate strict data center inside equal
      intro x y order left right middle length
      have subset : segmentBox order ≤ segmentBox strict :=
        Box.le_iff_bounds.mpr ⟨fun _ => left, fun _ => right⟩
      let π := TaggedPrepartition.single _ _ subset tag tagInside
      have fine : IntegrationParams.Riemann.MemBaseSet (segmentBox strict) 0 radius π := by
        refine ⟨(TaggedPrepartition.isSubordinate_single subset tagInside).mpr ?_,
          fun _ => (TaggedPrepartition.isHenstock_single_iff subset tagInside).mpr
            ⟨fun _ => middle.1, fun _ => middle.2⟩, by simp [IntegrationParams.Riemann],
            by simp [IntegrationParams.Riemann]⟩
        intro point member
        apply (dist_pi_le_iff (radius tag).2.le).mpr
        intro i
        rw [Real.dist_eq]
        refine (distanceInStep middle ⟨member.1 i, member.2 i⟩).trans ?_
        rw [length, ← Real.dist_eq]
        exact near.le.trans (min_le_right _ _)
      have estimate := data.dist_integralSum_sum_integral_le_of_memBaseSet
        (half_pos positive) fine
      rw [dist_comm, Real.dist_eq] at estimate
      simpa [π, integralSum, TaggedPrepartition.single, Prepartition.single, tag,
        BoxAdditiveMap.toSMul_apply, measureReal_def, segmentBox, segmentValue,
        BoxAdditiveMap.volume] using estimate
    rw [Real.dist_eq]
    have triangle := abs_add_le (primitive f a z - primitive f a c - (z - c) * f c) ((z - c) * f c)
    rw [sub_add_cancel] at triangle
    linarith
  · intro c center continuous
    rw [p018_l04 _ center]
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε positive
    obtain ⟨δ, radius, close⟩ := Metric.tendsto_nhdsWithin_nhds.mp continuous
      (ε / 2) (half_pos positive)
    refine ⟨δ, radius, ?_⟩
    intro z inside near
    have different : z ≠ c := inside.2
    have nonzero := sub_ne_zero.mpr different
    rw [Real.dist_eq, div_sub' nonzero, abs_div, div_lt_iff₀ (abs_pos.mpr nonzero)]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (half_lt_self positive) (abs_pos.mpr nonzero))
    apply orientEstimate strict data center inside.1 different
    intro x y order left right middle length
    have subset : segmentBox order ≤ segmentBox strict :=
      Box.le_iff_bounds.mpr ⟨fun _ => left, fun _ => right⟩
    rw [← length, mul_comm (ε / 2)]
    refine segmentDeviation (f := f) (c := c) order (data.to_subbox subset) ?_
    intro t point
    rw [← dist_eq_norm]
    apply le_of_lt
    apply close (Icc_subset_Icc left right point)
    rw [Real.dist_eq] at near ⊢
    exact (distanceInStep middle point).trans_lt (by rwa [length])
abbrev TaggedFundamentalTheorem := @proposition_0_8_1

end Vasudeva.MetricSpaces.Chapter00
