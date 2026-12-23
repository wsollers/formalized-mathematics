import Zorich.MathematicalAnalysis2.Chapter09.BrokenLines
import Zorich.MathematicalAnalysis2.Chapter09.RationalSteps
import Mathlib.Analysis.Real.Cardinality

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace Cardinal

variable {a b : ℝ}

-- PDF 32:5–6. In metric spaces a countable base passes to a
-- subspace by traces. Apply this to images preserving distances.
private lemma separableOfIsometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [SeparableSpace Y] {f : X → Y} (preserves : Isometry f) : SeparableSpace X := by
  haveI := preserves.isEmbedding.secondCountableTopology
  infer_instance

private def rescale (ab : a < b) : C(↥(Icc (0 : ℝ) 1), ↥(Icc a b)) where
  toFun x := ⟨a+(b-a)*x.val, by
    constructor <;> nlinarith [x.property.1, x.property.2]⟩
  continuous_toFun := by fun_prop

private lemma coversInterval (ab : a < b) : Function.Surjective (rescale ab) := by
  intro t
  have length := sub_pos.mpr ab
  have proportion : (t.val-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr t.property.1) length.le,
      (div_le_one length).mpr (sub_le_sub_right t.property.2 a)⟩
  refine ⟨⟨_,proportion⟩, Subtype.ext ?_⟩
  change a+(b-a)*((t.val-a)/(b-a)) = t.val
  rw [mul_div_cancel₀ _ length.ne', add_sub_cancel]

-- The affine change of parameter preserves the exact maximum error.
theorem exercise_9_2_7_b_continuous (ab : a < b) : SeparableSpace (SegmentFunction a b) := by
  letI := example_9_2_8
  let pull (f : SegmentFunction a b) := f.comp (rescale ab)
  apply separableOfIsometry (f := pull)
  apply isometry_iff_dist_eq.mpr
  intro f g
  apply le_antisymm
  · apply (p020_l33 zero_le_one (pull f) (pull g) _).mpr
    exact fun x => (p020_l24 ab.le f g).2 ⟨rescale ab x,rfl⟩
  · apply (p020_l33 ab.le f g _).mpr
    intro t
    obtain ⟨x, rfl⟩ := coversInterval ab t
    exact (p020_l24 zero_le_one (pull f) (pull g)).2 ⟨x,rfl⟩

-- Use the whole derivative tuple. Independent approximations to
-- its coordinates need not themselves be successive derivatives.
private lemma separableFromCoordinates {X Y : Type*} [MetricSpace Y] [SeparableSpace Y]
    (f : X → Y) (metric : definition_9_1_1 (fun x y => dist (f x) (f y))) :
    @SeparableSpace X (distanceTopology metric) := by
  letI := metric.toMetricSpace
  exact separableOfIsometry (f := f) (isometry_iff_dist_eq.mpr fun _ _ => rfl)

theorem exercise_9_2_7_b_smooth (ab : a < b) (k : ℕ) :
    @SeparableSpace (SmoothSegment a b k) (distanceTopology (example_9_1_10 ab k)) := by
  letI := exercise_9_2_7_b_continuous ab
  exact separableFromCoordinates (p021_l31 ab k) (example_9_1_10 ab k)

-- PDF 32:7–9. Use all bounded functions, without requiring continuity.
abbrev BoundedGraph (a b : ℝ) :=
  {f : ↥(Icc a b) → ℝ // ∃ C : ℝ, ∀ t, |f t| ≤ C}

def p032_l07 (f g : BoundedGraph a b) := sSup (range fun t => |f.val t - g.val t|)

private lemma distanceBound (f g : BoundedGraph a b) (x : Icc a b) :
    |f.val x - g.val x| ≤ p032_l07 f g := by
  obtain ⟨A, first⟩ := f.property
  obtain ⟨B, second⟩ := g.property
  apply le_csSup _ (mem_range_self x)
  refine ⟨A+B, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact (abs_sub _ _).trans (add_le_add (first t) (second t))

theorem p032_l08 (ab : a < b) :
    definition_9_1_1 (p032_l07 (a := a) (b := b)) := by
  letI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr ab.le⟩⟩
  constructor
  · intro f g
    constructor
    · intro zero
      refine Subtype.ext (funext fun x => ?_)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((distanceBound f g x).trans_eq zero)
        (abs_nonneg _)))
    · rintro rfl
      simp [p032_l07]
  · intro f g
    unfold p032_l07
    simp_rw [abs_sub_comm (f.val _) (g.val _)]
  · intro f g h
    apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    exact (abs_sub_le _ (g.val t) _).trans (add_le_add (distanceBound f g t) (distanceBound g h t))

-- For every point use a function which is one there and zero
-- everywhere else. Different spikes are separated by at least one.
private def singleSpike (x : Icc a b) : BoundedGraph a b :=
  ⟨fun y => if y = x then 1 else 0, 1, by intro y; by_cases same : y = x <;> simp [same]⟩

theorem p032_l09 {x y : Icc a b} (different : x ≠ y) :
    1 ≤ p032_l07 (singleSpike x) (singleSpike y) := by
  simpa [singleSpike,different] using distanceBound (singleSpike x) (singleSpike y) x

theorem exercise_9_2_7_c (ab : a < b) :
    ¬ @SeparableSpace (BoundedGraph a b) (distanceTopology (p032_l08 ab)) := by
  letI := (p032_l08 ab).toMetricSpace
  intro separable
  obtain ⟨D, countable, dense⟩ := (definition_9_2_8 _).mp separable
  have approximate (x : Icc a b) : ∃ f : D, p032_l07 (singleSpike x) f.val < 1/2 := by
    obtain ⟨f, near, member⟩ := Metric.dense_iff.mp dense (singleSpike x) (1/2) (by norm_num)
    exact ⟨⟨f, member⟩, mem_ball'.mp near⟩
  choose pick close using approximate
  have injective : Function.Injective pick := by
    intro x y same
    by_contra different
    have triangle := (p032_l08 ab).triangle (singleSpike x) (pick x).val (singleSpike y)
    rw [(p032_l08 ab).symmetry (pick x).val (singleSpike y), same] at triangle
    have first := close x
    rw [same] at first
    linarith [close y, p032_l09 different]
  have size := (mk_le_of_injective injective).trans (le_aleph0_iff_set_countable.mpr countable)
  rw [mk_Icc_real ab] at size
  exact aleph0_lt_continuum.not_ge size

abbrev SeparableContinuousInterval := @exercise_9_2_7_b_continuous
abbrev SeparableDerivativeSpace := @exercise_9_2_7_b_smooth
abbrev BoundedGraphDistance := @p032_l07
abbrev BoundedGraphMetric := @p032_l08
abbrev SeparatedSpikes := @p032_l09
abbrev BoundedFunctionsNotSeparable := @exercise_9_2_7_c

end
end Zorich.MathematicalAnalysis2.Chapter09
