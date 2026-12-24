import OSearcoid.MetricSpaces.Chapter12.Families
import OSearcoid.MetricSpaces.Chapter12.Length
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Metric Function Bornology Chapter07
open scoped NNReal ENNReal
variable {X : Type*} [MetricSpace X] {a b : X}

def pathInfimum (a b : X) : ℝ≥0∞ :=
  ⨅ f : C(unitInterval, X), ⨅ _ : f 0 = a, ⨅ _ : f 1 = b, PathLength f

theorem pathLowerBound {f : C(unitInterval, X)} (start : f 0 = a) (finish : f 1 = b) :
    pathInfimum a b ≤ PathLength f :=
  iInf_le_of_le f (iInf_le_of_le start (iInf_le_of_le finish le_rfl))

theorem chordBound (a b : X) : edist a b ≤ pathInfimum a b := by
  refine le_iInf fun f => le_iInf fun start => le_iInf fun finish => ?_
  rw [← start, ← finish, wholeLength]
  exact eVariationOn.edist_le _ (mem_univ _) (mem_univ _)

theorem p306_l42 (g : C(unitInterval, X)) {r s : unitInterval}
    (before : r < s) (loop : g r = g s) :
    ∃ h : C(unitInterval, X), h 0 = g 0 ∧ h 1 = g 1 ∧
      (∀ t ≤ r, h t = g t) ∧
      (∀ t > r, h t = g (projIcc 0 1 zero_le_one
        (s.val + (t.val-r.val)*(1-s.val)/(1-r.val)))) ∧
      PathLength h = PrefixLength g r + eVariationOn g (Icc s 1) := by
  have positive : 0 < 1-r.val :=
    sub_pos.mpr ((show r.val < s.val from before).trans_le s.property.2)
  let clock (t : unitInterval) : unitInterval :=
    projIcc 0 1 zero_le_one (s.val + (t.val-r.val)*(1-s.val)/(1-r.val))
  have regular : Continuous clock :=
    (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
      (show Continuous (fun t : unitInterval => s.val + (t.val-r.val)*(1-s.val)/(1-r.val)) by
        fun_prop)
  have ordered : Monotone clock := by
    intro x y order
    apply monotone_projIcc
    have elapsedOrder : x.val - r.val ≤ y.val - r.val :=
      sub_le_sub_right (show x.val ≤ y.val from order) r.val
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right elapsedOrder (sub_nonneg.mpr s.property.2)) positive.le)
  have start : clock r = s := by simp [clock]
  have finish : clock 1 = 1 := by
    dsimp [clock]
    rw [mul_comm (1 - r.val), mul_div_cancel_right₀ _ positive.ne',
      add_comm s.val, sub_add_cancel]
    simp
  have trace : clock '' Icc r 1 = Icc s 1 := by
    rw [← start]
    refine Subset.antisymm (image_subset_iff.mpr fun t member =>
      ⟨ordered member.1, unitInterval.le_one'⟩) ?_
    have coversTail := intermediate_value_Icc (show r ≤ (1 : unitInterval) from unitInterval.le_one')
      regular.continuousOn
    simpa only [finish] using coversTail
  let h : C(unitInterval, X) := ⟨fun t => if t ≤ r then g t else g (clock t),
    g.continuous.if_le (g.continuous.comp regular) continuous_id continuous_const
      (by intro t equal; change t = r at equal; subst t; simpa [start] using loop)⟩
  have left (t) (earlier : t ≤ r) : h t = g t := if_pos earlier
  have right (t) (later : r ≤ t) : h t = g (clock t) := by
    rcases later.eq_or_lt with equal | less
    · subst t; rw [left _ le_rfl, start, loop]
    exact if_neg less.not_ge
  refine ⟨h, left 0 unitInterval.nonneg', (right 1 unitInterval.le_one').trans (congrArg g finish),
    left, fun t later => right t later.le, ?_⟩
  change PrefixLength h 1 = _
  rw [← joinLengths h (show r ≤ (1 : unitInterval) from unitInterval.le_one')]
  have samePrefix : EqOn h g (Icc 0 r) := fun t member => left t member.2
  have rescaledTail : EqOn h (g ∘ clock) (Icc r 1) := fun t member => right t member.1
  change eVariationOn h (Icc 0 r) + _ = eVariationOn g (Icc 0 r) + _
  rw [eVariationOn.congr samePrefix, eVariationOn.congr rescaledTail,
    eVariationOn.comp_eq_of_monotoneOn _ _ (ordered.monotoneOn _), trace]
abbrev SpliceOutAClosedSubpathByRescalingTheRemainingTail := @p306_l42

theorem p306_l44 {g : C(unitInterval, X)} {m : ℝ} (positive : 0 < m)
    (speed : ∀ t : unitInterval, PrefixLength g t = ENNReal.ofReal (m * t.val))
    {r s : unitInterval} (before : r < s) (loop : g r = g s) :
    ∃ h : C(unitInterval, X), h 0 = g 0 ∧ h 1 = g 1 ∧
      PathLength h = ENNReal.ofReal (m * (1-s.val+r.val)) ∧ PathLength h < PathLength g := by
  obtain ⟨h, start, finish, _, _, sum⟩ := p306_l42 g before loop
  have tail := joinLengths g (show s ≤ (1 : unitInterval) from unitInterval.le_one')
  rw [speed, speed, Set.Icc.coe_one, mul_one] at tail
  have remaining := ENNReal.sub_eq_of_eq_add_rev ENNReal.ofReal_ne_top tail.symm
  rw [← ENNReal.ofReal_sub _ (mul_nonneg positive.le s.property.1)] at remaining
  have shorter : PathLength h = ENNReal.ofReal (m * (1-s.val+r.val)) := by
    rw [sum, speed, ← remaining, ← ENNReal.ofReal_add (mul_nonneg positive.le r.property.1)
      (sub_nonneg.mpr (mul_le_of_le_one_right positive.le s.property.2))]
    congr 1; ring
  refine ⟨h, start, finish, shorter, ?_⟩
  change PathLength h < PrefixLength g 1
  rw [shorter, speed, Set.Icc.coe_one, mul_one]
  apply (ENNReal.ofReal_lt_ofReal_iff positive).mpr
  exact mul_lt_of_lt_one_right positive (by linarith [show r.val < s.val from before])
abbrev DeletingAPositiveTimeLoopStrictlyDecreasesLength := @p306_l44

theorem exercise_12_16 {g : C(unitInterval, X)} (distinct : a ≠ b)
    (start : g 0 = a) (finish : g 1 = b) (finite : PathLength g ≠ ∞)
    (minimal : PathLength g = pathInfimum a b)
    (speed : ∀ t : unitInterval, PrefixLength g t = ENNReal.ofReal ((PathLength g).toReal * t.val)) :
    Injective g := by
  have positive : 0 < (PathLength g).toReal :=
    ENNReal.toReal_pos (ne_of_gt ((edist_pos.mpr distinct).trans_le
      ((chordBound a b).trans (pathLowerBound start finish)))) finite
  have noLoop {r s} (before : r < s) (loop : g r = g s) : False := by
    obtain ⟨h, begins, ends, _, shorter⟩ := p306_l44 positive speed before loop
    exact shorter.not_ge (minimal.trans_le (pathLowerBound (begins.trans start) (ends.trans finish)))
  intro r s same
  exact le_antisymm (le_of_not_gt fun before => noLoop before same.symm)
    (le_of_not_gt fun before => noLoop before same)
abbrev ConstantSpeedLengthMinimizersBetweenDistinctEndpointsAreInjective := @exercise_12_16

def pathCap (a b : X) (k : ℝ≥0) : Set C(unitInterval, X) :=
  {f | f 0 = a ∧ f 1 = b ∧ LipschitzWith k f}

theorem p236_l23 {k : ℝ≥0} (distinct : a ≠ b) (larger : pathInfimum a b < k) :
    (pathCap a b k).Nonempty := by
  obtain ⟨f, less⟩ := iInf_lt_iff.mp larger
  obtain ⟨start, less⟩ := iInf_lt_iff.mp less
  obtain ⟨finish, less⟩ := iInf_lt_iff.mp less
  have finite := ne_top_of_lt less
  have positive := (edist_pos.mpr distinct).trans_le
    ((chordBound a b).trans (pathLowerBound start finish))
  obtain ⟨g, begins, ends, _, speed, _⟩ := theorem_12_9_7 f finite
    (ENNReal.toReal_pos positive.ne' finite)
  exact ⟨g, begins.trans start, ends.trans finish,
    speed.weaken (ENNReal.toNNReal_lt_of_lt_coe less).le⟩
abbrev EverySpeedCapAboveTheInfimumAdmitsAPath := @p236_l23

theorem p236_l25 (a b : X) (k : ℝ≥0) : IsClosed (pathCap a b k) :=
  (isClosed_eq (continuous_apply 0 |>.comp (show Continuous (fun f : C(unitInterval, X) => ⇑f)
    from continuous_pi fun t => by fun_prop)) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_setOf_lipschitzWith k).preimage (continuous_pi fun t => by fun_prop)))
abbrev FixedEndpointsAndUniformSpeedBoundGiveAClosedFamily := @p236_l25

theorem p236_l26 (a b : X) (k : ℝ≥0) :
    pathCap a b k ⊆ closedBall (ContinuousMap.const unitInterval a) (k : ℝ) := by
  intro f member
  apply mem_closedBall.mpr
  apply (ContinuousMap.dist_le (f := f) (g := ContinuousMap.const unitInterval a) k.property).mpr
  intro t
  change dist (f t) a ≤ _
  rw [← member.1]
  apply (member.2.2.dist_le_mul t 0).trans
  exact mul_le_of_le_one_right k.property
    (by simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg t.property.1] using t.property.2)
abbrev SpeedBoundControlsSupremumDistanceFromTheInitialConstant := @p236_l26

theorem p236_l30 (a b : X) (k : ℝ≥0) :
    LipschitzWith k (evaluation (isBounded_closedBall.subset (p236_l26 a b k))) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  exact (BoundedContinuousFunction.dist_le (mul_nonneg k.property dist_nonneg)).mpr
    fun f => f.property.2.2.dist_le_mul u v
abbrev ACommonSpeedBoundAlsoControlsTheEvaluationMap := @p236_l30

theorem p236_l33 (nearest : definition_7_11_2 X) (a b : X) (k : ℝ≥0) :
    IsCompact (pathCap a b k) :=
  (corollary_12_8_2_ii nearest (p236_l25 a b k)
    (isBounded_closedBall.subset (p236_l26 a b k))).mpr (p236_l30 a b k).continuous
abbrev CompactnessOfTheSpeedConstrainedPaths := @p236_l33

theorem p236_l35 (nearest : definition_7_11_2 X) (distinct : a ≠ b)
    (finite : pathInfimum a b ≠ ∞) :
    ∃ f : C(unitInterval, X), f 0 = a ∧ f 1 = b ∧ PathLength f = pathInfimum a b := by
  let m := (pathInfimum a b).toNNReal
  let family (δ : Ioi (0 : ℝ≥0)) := pathCap a b (m + δ.val)
  have ordered : Monotone family := by
    intro δ ε order f member
    exact ⟨member.1, member.2.1, member.2.2.weaken (add_le_add le_rfl order)⟩
  have inhabited (δ : Ioi (0 : ℝ≥0)) : (family δ).Nonempty := by
    apply p236_l23 distinct
    rw [ENNReal.coe_add, show (m : ℝ≥0∞) = pathInfimum a b from ENNReal.coe_toNNReal finite]
    exact ENNReal.lt_add_right finite (by exact_mod_cast δ.property.ne')
  let one : Ioi (0 : ℝ≥0) := ⟨1, mem_Ioi.mpr zero_lt_one⟩
  letI : Nonempty (Ioi (0 : ℝ≥0)) := ⟨one⟩
  obtain ⟨f, all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed family
    (fun δ ε => ⟨min δ ε, ordered (min_le_left _ _), ordered (min_le_right _ _)⟩)
    inhabited (fun _ => p236_l33 nearest _ _ _) (fun _ => p236_l25 _ _ _)
  have member := mem_iInter.mp all
  have start := (member one).1
  have finish := (member one).2.1
  refine ⟨f, start, finish, le_antisymm (ENNReal.le_of_forall_pos_le_add ?_)
    (pathLowerBound start finish)⟩
  intro ε positive _
  have estimate := exercise_12_15 (member ⟨ε, positive⟩).2.2 1
  change PrefixLength f 1 ≤ ENNReal.ofReal (((m + ε : ℝ≥0) : ℝ) * (1 : unitInterval).val) at estimate
  rw [Set.Icc.coe_one, mul_one, ENNReal.ofReal_coe_nnreal, ENNReal.coe_add,
    show (m : ℝ≥0∞) = pathInfimum a b from ENNReal.coe_toNNReal finite] at estimate
  exact estimate
abbrev IntersectingAllPositiveSlackFamiliesAttainsTheInfimum := @p236_l35

theorem theorem_12_9_8 (nearest : definition_7_11_2 X) (distinct : a ≠ b)
    (f : C(unitInterval, X)) (start : f 0 = a) (finish : f 1 = b) (finite : PathLength f ≠ ∞) :
    ∃ g : C(unitInterval, X), g 0 = a ∧ g 1 = b ∧ PathLength g = pathInfimum a b ∧
      Injective g ∧ LipschitzWith (pathInfimum a b).toNNReal g ∧
      ∀ t : unitInterval, PrefixLength g t = ENNReal.ofReal ((pathInfimum a b).toReal * t.val) := by
  have bounded := ne_top_of_le_ne_top finite (pathLowerBound start finish)
  obtain ⟨h, begins, ends, optimal⟩ := p236_l35 nearest distinct bounded
  have finiteH : PathLength h ≠ ∞ := ne_top_of_le_ne_top bounded optimal.le
  have positive := (edist_pos.mpr distinct).trans_le ((chordBound a b).trans_eq optimal.symm)
  obtain ⟨g, first, last, _, lipschitz, speed⟩ :=
    theorem_12_9_7 h finiteH (ENNReal.toReal_pos positive.ne' finiteH)
  rw [optimal] at lipschitz speed
  have minimal : PathLength g = pathInfimum a b := by
    simpa [PathLength, definition_12_9_1_total, ENNReal.ofReal_toReal bounded] using speed 1
  refine ⟨g, first.trans begins, last.trans ends, minimal, ?_, lipschitz, speed⟩
  apply exercise_12_16 distinct (first.trans begins) (last.trans ends)
    (ne_top_of_le_ne_top bounded minimal.le) minimal
  rwa [minimal]
abbrev ProperSpacesAdmitSimpleConstantSpeedShortestPathsForRectifiablePairs := @theorem_12_9_8

end OSearcoid.MetricSpaces.Chapter12
