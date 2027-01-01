import OSearcoid.MetricSpaces.Chapter11.Filling

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Function Metric Chapter03
open scoped Topology

variable {X : Type*} [MetricSpace X]

private theorem nearbyPointsJoinNearby [CompactSpace X] [LocallyPathConnectedSpace X]
    {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∃ p : Path x y, ∀ s, dist (p s) x < ε := by
  have local_ (z : X) : ∃ U ∈ 𝓝 z, IsPathConnected U ∧ U ⊆ ball z (ε / 2) := by
    obtain ⟨U, ⟨near, joined⟩, inside⟩ :=
      (path_connected_basis z).mem_iff.mp (ball_mem_nhds z (half_pos positive))
    exact ⟨U, near, joined, inside⟩
  choose U near joined inside using local_
  obtain ⟨δ, δpos, fits⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X))
    (c := fun z => interior (U z)) isCompact_univ (fun _ => isOpen_interior)
    (fun z _ => mem_iUnion.mpr ⟨z, mem_interior_iff_mem_nhds.mpr (near z)⟩)
  refine ⟨δ, δpos, fun x y close => ?_⟩
  obtain ⟨z, contained⟩ := fits x (mem_univ x)
  have first := interior_subset (contained (mem_ball_self δpos))
  have second := interior_subset (contained (show y ∈ ball x δ by rwa [mem_ball, dist_comm]))
  obtain ⟨p, stays⟩ := (joined z).joinedIn x first y second
  refine ⟨p, fun s => ?_⟩
  have one := mem_ball.mp (inside z (stays s))
  have two := mem_ball.mp (inside z first)
  rw [dist_comm] at two
  linarith [dist_triangle (p s) z x]

theorem p217_l34_small [CompactSpace X] [LocallyPathConnectedSpace X] (joined : PathwiseConnected X) :
    ∃ P : ∀ x y : X, Path x y, ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ →
      ∀ s, dist (P x y s) x < ε := by
  have choice (x y : X) : ∃ p : Path x y, ∀ r > 0, (∃ q : Path x y, ∀ s, dist (q s) x < r) →
      ∀ s, dist (p s) x < r + dist x y := by
    rcases eq_or_ne x y with rfl | distinct
    · refine ⟨Path.refl x, fun r rpos _ s => ?_⟩
      simpa using rpos
    let radii := {r : ℝ | 0 < r ∧ ∃ q : Path x y, ∀ s, dist (q s) x < r}
    have bounded : BddBelow radii := ⟨0, fun r h => h.1.le⟩
    have inhabited : radii.Nonempty := by
      let q := (joined x y).somePath
      obtain ⟨b, above⟩ := (isCompact_range (q.continuous.dist continuous_const :
        Continuous fun s => dist (q s) x)).bddAbove
      refine ⟨b + 1, ?_, q, fun s => (above ⟨s, rfl⟩).trans_lt (lt_add_one b)⟩
      have := above ⟨0, rfl⟩
      simp only [Path.source, dist_self] at this
      linarith
    obtain ⟨r, ⟨_, p, stays⟩, least⟩ := exists_lt_of_csInf_lt inhabited
      (lt_add_of_pos_right (sInf radii) (dist_pos.mpr distinct))
    exact ⟨p, fun t tpos other s => (stays s).trans
      (least.trans_le (add_le_add_left (csInf_le bounded ⟨tpos, other⟩) _))⟩
  choose P small using choice
  refine ⟨P, fun ε positive => ?_⟩
  obtain ⟨δ, δpos, joins⟩ := nearbyPointsJoinNearby (X := X) (half_pos positive)
  refine ⟨min δ (ε / 2), lt_min δpos (half_pos positive), fun x y close s => ?_⟩
  have bound := small x y (ε / 2) (half_pos positive)
    (joins x y (close.trans_le (min_le_left _ _))) s
  linarith [close.trans_le (min_le_right δ (ε / 2))]
abbrev NearbyEndpointsReceiveUniformlySmallPaths := @p217_l34_small

open Classical in
private def fill (P : ∀ x y : X, Path x y) (f : cantorSet → X) (t : unitInterval) : X :=
  if member : t.val ∈ cantorSet then f ⟨t.val, member⟩
  else
    let gap := chosenGap t member
    (P (f (leftEnd gap)) (f (rightEnd gap))).extend
      ((t.val - gap.val.1) / (gap.val.2 - gap.val.1))

private theorem fillInterval (P : ∀ x y : X, Path x y) (f : cantorSet → X) (gap : Deletion) :
    ContinuousOn (fill P f) {t | t.val ∈ Icc gap.val.1 gap.val.2} := by
  let track (t : unitInterval) := (P (f (leftEnd gap)) (f (rightEnd gap))).extend
    ((t.val - gap.val.1) / (gap.val.2 - gap.val.1))
  have ends := deletedGap gap.property
  have width := sub_pos.mpr ends.2.2.1
  have regular : Continuous track := (Path.continuous_extend _).comp
    ((continuous_subtype_val.sub continuous_const).div_const _)
  refine regular.continuousOn.congr fun t between => ?_
  rcases between.1.eq_or_lt with same | above
  · have member : t.val ∈ cantorSet := same ▸ ends.1
    have parameter : (t.val - gap.val.1) / (gap.val.2 - gap.val.1) = 0 := by
      rw [← same, sub_self, zero_div]
    unfold fill track
    rw [dif_pos member, parameter, Path.extend_zero]
    exact congrArg f (Subtype.ext same.symm)
  rcases between.2.eq_or_lt with same | below
  · have member : t.val ∈ cantorSet := same.symm ▸ ends.2.1
    have parameter : (t.val - gap.val.1) / (gap.val.2 - gap.val.1) = 1 := by
      rw [same, div_self width.ne']
    unfold fill track
    rw [dif_pos member, parameter, Path.extend_one]
    exact congrArg f (Subtype.ext same)
  have outside := ends.2.2.2 _ ⟨above, below⟩
  have chosen := deletedGap (chosenGap t outside).property
  have equal := (gapComponent cantorSet_subset_unitInterval chosen
    (chosenGapContains t outside)).symm.trans
      (gapComponent cantorSet_subset_unitInterval ends (x := t.val) ⟨above, below⟩)
  have unique : chosenGap t outside = gap := by
    apply Subtype.ext
    apply Prod.ext
    · simpa only [csInf_Ioo chosen.2.2.1, csInf_Ioo ends.2.2.1] using congrArg sInf equal
    simpa only [csSup_Ioo chosen.2.2.1, csSup_Ioo ends.2.2.1] using congrArg sSup equal
  unfold fill
  rw [dif_neg outside]
  exact congrArg (fun interval : Deletion =>
    (P (f (leftEnd interval)) (f (rightEnd interval))).extend
      ((t.val - interval.val.1) / (interval.val.2 - interval.val.1))) unique

private theorem fillAt (P : ∀ x y : X, Path x y) (f : cantorSet → X) {t : unitInterval}
    (member : t.val ∈ cantorSet) : fill P f t = f ⟨t.val, member⟩ := dif_pos member

private theorem gapAvoids (gap : Deletion) {t s : ℝ} (member : t ∈ cantorSet)
    (inside : s ∈ Ioo gap.val.1 gap.val.2) :
    (t < s → t ≤ gap.val.1) ∧ (s < t → gap.val.2 ≤ t) := by
  have free := (deletedGap gap.property).2.2.2
  exact ⟨fun below => not_lt.mp fun above => free t ⟨above, below.trans inside.2⟩ member,
    fun above => not_lt.mp fun below => free t ⟨inside.1.trans above, below⟩ member⟩

-- `[LocallyPathConnectedSpace X]` added because of Errata OSearcoid-033.
theorem p217_l39_corrected [CompactSpace X] [LocallyPathConnectedSpace X]
    (joined : PathwiseConnected X) {f : cantorSet → X} (continuous : Continuous f) :
    ∃ g : unitInterval → X, Continuous g ∧ ∀ x, g (cantorTime x) = f x := by
  obtain ⟨P, small⟩ := p217_l34_small joined
  refine ⟨fill P f, ?_, fun x => fillAt P f x.property⟩
  letI := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have uniform := CompactSpace.uniformContinuous_of_continuous continuous
  rw [continuous_iff_continuousAt]
  intro t
  by_cases member : t.val ∈ cantorSet
  swap
  · let gap := chosenGap t member
    have between := chosenGapContains t member
    exact (fillInterval P f gap).continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds between)
      fun s inside => ⟨inside.1.le, inside.2.le⟩)
  rw [Metric.continuousAt_iff]
  intro ε positive
  obtain ⟨δ, δpos, tracks⟩ := small (ε / 2) (half_pos positive)
  obtain ⟨η, ηpos, close⟩ := Metric.uniformContinuous_iff.mp uniform (min δ (ε / 2))
    (lt_min δpos (half_pos positive))
  have valueNear (x : cantorSet) (near : |x.val - t.val| < η) :
      dist (f x) (fill P f t) < ε / 2 := by
    rw [fillAt P f member]
    exact (close (a := x) (b := ⟨t.val, member⟩) near).trans_le (min_le_right _ _)
  have gapNear (s : unitInterval) (outside : s.val ∉ cantorSet)
      (left : |(chosenGap s outside).val.1 - t.val| < η)
      (width : (chosenGap s outside).val.2 - (chosenGap s outside).val.1 < η) :
      dist (fill P f s) (fill P f t) < ε := by
    let gap := chosenGap s outside
    have ends := deletedGap gap.property
    have endpoints : dist (f (leftEnd gap)) (f (rightEnd gap)) < δ := by
      refine (close ?_).trans_le (min_le_left _ _)
      change |gap.val.1 - gap.val.2| < η
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ends.2.2.1)]
      exact width
    have inside := chosenGapContains s outside
    have size := sub_pos.mpr ends.2.2.1
    have parameter : (s.val - gap.val.1) / (gap.val.2 - gap.val.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos (sub_pos.mpr inside.1) size).le,
        ((div_lt_one size).mpr (sub_lt_sub_right inside.2 _)).le⟩
    have value : fill P f s = P (f (leftEnd gap)) (f (rightEnd gap)) ⟨_, parameter⟩ := by
      unfold fill
      rw [dif_neg outside]
      exact Path.extend_apply _ parameter
    have one := tracks _ _ endpoints ⟨_, parameter⟩
    rw [← value] at one
    linarith [dist_triangle (fill P f s) (f (leftEnd gap)) (fill P f t),
      valueNear (leftEnd gap) left]
  have onGap (gap : Deletion) (inside : t.val ∈ Icc gap.val.1 gap.val.2) :
      ∃ r > 0, ∀ s : unitInterval, s.val ∈ Icc gap.val.1 gap.val.2 → |s.val - t.val| < r →
        dist (fill P f s) (fill P f t) < ε := by
    obtain ⟨r, rpos, controlled⟩ :=
      Metric.continuousWithinAt_iff.mp (fillInterval P f gap t inside) ε positive
    exact ⟨r, rpos, fun s here near => controlled here near⟩
  have right : ∃ r > 0, ∀ s : unitInterval, t.val < s.val → s.val - t.val < r →
      dist (fill P f s) (fill P f t) < ε := by
    by_cases approached : ∃ k ∈ cantorSet, t.val < k ∧ k < t.val + η
    · obtain ⟨k, inCantor, above, near⟩ := approached
      refine ⟨k - t.val, sub_pos.mpr above, fun s after before => ?_⟩
      by_cases inside : s.val ∈ cantorSet
      · rw [fillAt P f inside]
        exact (valueNear ⟨s.val, inside⟩ (by rw [abs_of_pos] <;> dsimp only <;> linarith)).trans
          (half_lt_self positive)
      have between := chosenGapContains s inside
      have low := (gapAvoids _ member between).1 after
      have high := (gapAvoids _ inCantor between).2 (by linarith)
      have order := between.1.trans between.2
      exact gapNear s inside (by rw [abs_of_nonneg] <;> linarith) (by linarith)
    rcases t.property.2.eq_or_lt with last | before
    · exact ⟨1, zero_lt_one, fun s after _ => absurd s.property.2 (by linarith)⟩
    let m := min (t.val + η / 2) ((t.val + 1) / 2)
    have mLeft : t.val < m := lt_min (by linarith) (by linarith)
    have mNear : m < t.val + η := (min_le_left _ _).trans_lt (by linarith)
    have mRange : m ∈ Icc (0 : ℝ) 1 :=
      ⟨t.property.1.trans mLeft.le, (min_le_right _ _).trans (by linarith)⟩
    have outside : m ∉ cantorSet := fun h => approached ⟨m, h, mLeft, mNear⟩
    let gap := chosenGap ⟨m, mRange⟩ outside
    have between : m ∈ Ioo gap.val.1 gap.val.2 := chosenGapContains ⟨m, mRange⟩ outside
    have low := (gapAvoids gap member between).1 mLeft
    have same : gap.val.1 = t.val := (not_lt.mp fun above => approached
      ⟨_, (deletedGap gap.property).1, above, between.1.trans mNear⟩).antisymm low
    obtain ⟨r, rpos, controlled⟩ := onGap gap ⟨same.le, (mLeft.trans between.2).le⟩
    refine ⟨min r (m - t.val), lt_min rpos (sub_pos.mpr mLeft), fun s after near => ?_⟩
    have one := near.trans_le (min_le_left _ _)
    have two := near.trans_le (min_le_right _ _)
    exact controlled s ⟨same.le.trans after.le, by linarith [between.2]⟩
      (by rwa [abs_of_pos (sub_pos.mpr after)])
  have left : ∃ r > 0, ∀ s : unitInterval, s.val < t.val → t.val - s.val < r →
      dist (fill P f s) (fill P f t) < ε := by
    by_cases approached : ∃ k ∈ cantorSet, k < t.val ∧ t.val - η < k
    · obtain ⟨k, inCantor, below, near⟩ := approached
      refine ⟨t.val - k, sub_pos.mpr below, fun s after before => ?_⟩
      by_cases inside : s.val ∈ cantorSet
      · rw [fillAt P f inside]
        exact (valueNear ⟨s.val, inside⟩ (by rw [abs_of_neg] <;> dsimp only <;> linarith)).trans
          (half_lt_self positive)
      have between := chosenGapContains s inside
      have high := (gapAvoids _ member between).2 after
      have low := (gapAvoids _ inCantor between).1 (by linarith)
      have order := between.1.trans between.2
      exact gapNear s inside (by rw [abs_of_neg] <;> linarith) (by linarith)
    rcases t.property.1.eq_or_lt with first | before
    · exact ⟨1, zero_lt_one, fun s after _ => absurd s.property.1 (by linarith)⟩
    let m := max (t.val - η / 2) (t.val / 2)
    have mRight : m < t.val := max_lt (by linarith) (by linarith)
    have mNear : t.val - η < m := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have mRange : m ∈ Icc (0 : ℝ) 1 :=
      ⟨(by linarith : (0 : ℝ) ≤ t.val / 2).trans (le_max_right _ _), mRight.le.trans t.property.2⟩
    have outside : m ∉ cantorSet := fun h => approached ⟨m, h, mRight, mNear⟩
    let gap := chosenGap ⟨m, mRange⟩ outside
    have between : m ∈ Ioo gap.val.1 gap.val.2 := chosenGapContains ⟨m, mRange⟩ outside
    have high := (gapAvoids gap member between).2 mRight
    have same : gap.val.2 = t.val := high.antisymm (not_lt.mp fun below => approached
      ⟨_, (deletedGap gap.property).2.1, below, mNear.trans between.2⟩)
    obtain ⟨r, rpos, controlled⟩ := onGap gap ⟨(between.1.trans mRight).le, same.ge⟩
    refine ⟨min r (t.val - m), lt_min rpos (sub_pos.mpr mRight), fun s after near => ?_⟩
    have one := near.trans_le (min_le_left _ _)
    have two := near.trans_le (min_le_right _ _)
    exact controlled s ⟨by linarith [between.1], after.le.trans same.ge⟩
      (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr after)])
  obtain ⟨r, rpos, onRight⟩ := right
  obtain ⟨l, lpos, onLeft⟩ := left
  refine ⟨min r l, lt_min rpos lpos, fun {s} near => ?_⟩
  change |s.val - t.val| < min r l at near
  rcases lt_trichotomy t.val s.val with after | same | before
  · rw [abs_of_pos (sub_pos.mpr after)] at near
    exact onRight s after (near.trans_le (min_le_left _ _))
  · rw [Subtype.ext same, dist_self]; exact positive
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr before)] at near
  exact onLeft s before (near.trans_le (min_le_right _ _))
abbrev SmallGapPathsExtendEveryCantorMap := @p217_l39_corrected

-- `[LocallyPathConnectedSpace X]` added because of Errata OSearcoid-033.
theorem example_11_8_7_corrected (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [LocallyPathConnectedSpace X] (joined : PathwiseConnected X) :
    ∃ f : unitInterval → X, Continuous f ∧ Surjective f := by
  obtain ⟨f, continuous, onto⟩ := p217_l28 X
  obtain ⟨g, regular, agrees⟩ := p217_l39_corrected joined continuous
  refine ⟨g, regular, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨cantorTime x, agrees x⟩
abbrev EveryCompactLocallyPathwiseConnectedSpaceIsAPathImage := @example_11_8_7_corrected

end OSearcoid.MetricSpaces.Chapter11
