import OSearcoid.MetricSpaces.Chapter08.FunctionSpaces

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric Chapter01 Chapter02 Chapter04 Chapter06 Chapter07
open scoped Topology
local instance indexMetric : MetricSpace CountingWithInfinity := example_1_1_12.2.1.toSpace
variable {X : Type*} [MetricSpace X]

def finiteIndex (n : ℕ) : CountingWithInfinity := some ⟨n+1, Nat.succ_pos n⟩

theorem indexExhaustion (m : ℕ+) : finiteIndex (m.val - 1) = some m := by
  unfold finiteIndex; congr 1; apply Subtype.ext; exact Nat.sub_add_cancel m.property

theorem p160_l29 (a : CountingWithInfinity → X) (m : ℕ+) :
    (a ∘ finiteIndex) (m.val - 1) = a (some m) := by rw [Function.comp_apply, indexExhaustion]
abbrev RestrictionToThePositiveIntegerIndices := @p160_l29

theorem p161_l05 : Tendsto finiteIndex atTop (𝓝 none) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have equality : (fun n => dist (finiteIndex n) none) = reciprocal := by
    funext n
    change inverseDistance (some ⟨n+1, Nat.succ_pos n⟩) none = reciprocal n
    rw [(example_1_1_12.2.2.2 _).1]
    simp [reciprocal, one_div]
  rw [equality]
  exact example_6_1_7
abbrev FiniteIndicesConvergeToTheAddedPoint := p161_l05

theorem p161_l10 {U : Set CountingWithInfinity} (includes : none ∈ U)
    (tail : ∀ᶠ n in atTop, finiteIndex n ∈ U) : Uᶜ.Finite := by
  obtain ⟨N, fromN⟩ := eventually_atTop.mp tail
  refine ((finite_Iio N).image finiteIndex).subset ?_
  rintro (_ | m) outside
  · exact (outside includes).elim
  refine ⟨m.val-1, ?_, indexExhaustion m⟩
  exact lt_of_not_ge fun large => outside (indexExhaustion m ▸ fromN _ large)
abbrev NeighborhoodContainingATailMissesOnlyFinitelyManyIndices := @p161_l10

theorem theorem_8_10_1_iii (a : CountingWithInfinity → X) :
    Continuous a ↔ Tendsto (a ∘ finiteIndex) atTop (𝓝 (a none)) := by
  refine ⟨fun continuous => (continuous.tendsto none).comp p161_l05, fun limit => ?_⟩
  apply continuous_def.mpr
  intro V opened
  rw [example_4_3_9]
  by_cases includes : a none ∈ V
  · exact Or.inr (p161_l10 includes (limit.eventually (opened.mem_nhds includes)))
  exact Or.inl includes
abbrev ContinuousExtendedSequenceExactlyWhenItConvergesToItsInfinityValue :=
  @theorem_8_10_1_iii

theorem theorem_8_10_1_ii (a : CountingWithInfinity → X) :
    Continuous a ↔ ContinuousAt a none :=
  ⟨fun continuous => continuous.continuousAt, fun atInfinity =>
    (theorem_8_10_1_iii a).mpr (atInfinity.tendsto.comp p161_l05)⟩
abbrev OnlyContinuityAtInfinityNeedsChecking := @theorem_8_10_1_ii

abbrev Convergent (X : Type*) [MetricSpace X] :=
  {a : BMap ℕ X // ∃ z, Tendsto a.val atTop (𝓝 z)}

theorem p161_l15 {a : ℕ → X} {x : X} (limit : Tendsto a atTop (𝓝 x)) :
    ∃ b : Convergent X, b.val.val = a :=
  ⟨⟨⟨a, Metric.isBounded_range_of_tendsto _ limit⟩, x, limit⟩, rfl⟩
abbrev TheBoundedSequenceCarrierRetainsEveryConvergentSequence := @p161_l15

def limitOf (a : Convergent X) := definition_6_2_2 a.val.val a.property

theorem tendsToLimit (a : Convergent X) : Tendsto a.val.val atTop (𝓝 (limitOf a)) :=
  Classical.choose_spec a.property

theorem p161_l27 (a b : Convergent X) {ε : ℝ} (positive : 0 < ε) :
    ∃ k, dist (limitOf a) (limitOf b) < dist (a.val.val k) (b.val.val k) + ε := by
  obtain ⟨k, first, second⟩ := ((Metric.tendsto_nhds.mp (tendsToLimit a) _ (half_pos positive)).and
    (Metric.tendsto_nhds.mp (tendsToLimit b) _ (half_pos positive))).exists
  exact ⟨k, by linarith [dist_triangle_left (limitOf a) (limitOf b) (a.val.val k),
    dist_triangle (a.val.val k) (b.val.val k) (limitOf b)]⟩
abbrev OneFiniteIndexApproximatesTheDistanceOfTwoLimits := @p161_l27

theorem p161_l31 (a b : Convergent X) : dist (limitOf a) (limitOf b) ≤ dist a b :=
  le_of_tendsto ((tendsToLimit a).dist (tendsToLimit b))
    (Eventually.of_forall fun n => evalGap a.val b.val n)
abbrev DistanceOfLimitsIsAtMostTheSupremumDistance := @p161_l31

theorem exercise_8_11 : Continuous (limitOf (X := ℝ)) :=
  Metric.continuous_iff.mpr fun _ ε positive => ⟨ε, positive,
    fun _ near => (p161_l31 _ _).trans_lt near⟩
abbrev LimitFunctionalOnConvergentRealSequencesIsContinuous := exercise_8_11

def withLimit (a : Convergent X) : CountingWithInfinity → X
  | none => limitOf a
  | some m => a.val.val (m.val - 1)

def liftSequence (a : Convergent X) : ContinuousPart CountingWithInfinity X := by
  have bounded : BoundedFunction (withLimit a) := by
    refine (a.val.property.insert (limitOf a)).subset ?_
    rintro _ ⟨_ | m, rfl⟩
    · exact Or.inl rfl
    exact Or.inr (mem_range_self _)
  exact ⟨⟨withLimit a, bounded⟩, (theorem_8_10_1_iii _).mpr (tendsToLimit a)⟩

def cutSequence (a : ContinuousPart CountingWithInfinity X) : Convergent X :=
  ⟨⟨a.val.val ∘ finiteIndex, a.val.property.subset (range_comp_subset_range finiteIndex a.val.val)⟩,
    a.val.val none, (theorem_8_10_1_iii _).mp a.property⟩

theorem p161_l32 (a b : Convergent X) : dist (liftSequence a) (liftSequence b) = dist a b := by
  apply le_antisymm
  · change discrepancy (withLimit a) (withLimit b) ≤ _
    refine ciSup_le ?_
    rintro (_ | m)
    · exact p161_l31 a b
    exact evalGap a.val b.val _
  change discrepancy a.val.val b.val.val ≤ _
  exact ciSup_le fun n => evalGap (liftSequence a).val (liftSequence b).val (finiteIndex n)
abbrev AdjoiningBothLimitsLeavesSupremumDistanceUnchanged := @p161_l32

def corollary_8_10_2 (X : Type*) [MetricSpace X] :
    Convergent X ≃ᵢ ContinuousPart CountingWithInfinity X where
  toFun := liftSequence
  invFun := cutSequence
  left_inv a := Subtype.ext (Subtype.ext (funext fun _ => rfl))
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | none => exact limitValue (cutSequence a).property ((theorem_8_10_1_iii _).mp a.property)
    | some m =>
      change a.val.val (finiteIndex (m.val - 1)) = _
      rw [indexExhaustion]
  isometry_toFun := Isometry.of_dist_eq p161_l32
abbrev ExtensionByTheLimitIsAnOntoIsometry := corollary_8_10_2

end OSearcoid.MetricSpaces.Chapter08
