import Bruckner.ElementaryRealAnalysis.Chapter06.CantorClassification
import Bruckner.ElementaryRealAnalysis.Chapter13.Category
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetricsHausdorff
import Bruckner.ElementaryRealAnalysis.Chapter13.Separable

/-! §13.14.4, PDF 943–945. The hyperspace has the unit interval as base,
but interior, nowhere density and accumulation of its members refer to ℝ.
In Question 1 we use nondegenerate test intervals. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric TopologicalSpace

abbrev definition_13_120 := Chapter06.IsRealCantorSet

abbrev IsCantorSet := definition_13_120

theorem definition_13_120_iff (E : Set ℝ) :
    IsCantorSet E ↔ E.Nonempty ∧ IsNowhereDense E ∧ IsCompact E ∧ Preperfect E := by
  constructor
  · rintro ⟨hn, hb, hp, hd⟩
    exact ⟨hn, hd, Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.closed, hb⟩, hp.acc⟩
  · rintro ⟨hn, hd, hc, hp⟩
    exact ⟨hn, hc.isBounded, ⟨hc.isClosed, hp⟩, hd⟩

abbrev CantorSetsByCompactnessAndAbsenceOfIsolatedPoints := definition_13_120_iff

theorem p943_l23 : cantorSet ⊆ Icc (0 : ℝ) 1 ∧ IsCantorSet cantorSet :=
  ⟨Chapter06.p385_l15.1, (definition_13_120_iff _).mpr
    ⟨Chapter06.p385_l15.2.1.1, Chapter06.p385_l15.2.2.1,
      isCompact_cantorSet, Chapter06.p385_l15.2.1.2.acc⟩⟩

abbrev TernarySetIsACantorSet := p943_l23

abbrev p944_l12 := TopologicalSpace.NonemptyCompacts (Icc (0 : ℝ) 1)

abbrev ClosedUnitHyperspace := p944_l12

abbrev p944_l12_real (K : ClosedUnitHyperspace) : Set ℝ :=
  Subtype.val '' (K : Set (Icc (0 : ℝ) 1))

abbrev RealCarrier := p944_l12_real

theorem p944_l12_properties (K : ClosedUnitHyperspace) :
    (RealCarrier K).Nonempty ∧ IsCompact (RealCarrier K) ∧ RealCarrier K ⊆ Icc 0 1 := by
  refine ⟨K.nonempty.image _, K.isCompact.image continuous_subtype_val, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact x.property

abbrev RealCarrierIsNonemptyCompactInUnitInterval := p944_l12_properties

theorem p944_l12_iff (E : Set ℝ) :
    (∃ K : ClosedUnitHyperspace, RealCarrier K = E) ↔
      E.Nonempty ∧ IsClosed E ∧ E ⊆ Icc 0 1 := by
  constructor
  · rintro ⟨K, rfl⟩
    obtain ⟨hn, hc, hs⟩ := p944_l12_properties K
    exact ⟨hn, hc.isClosed, hs⟩
  · rintro ⟨⟨x, hx⟩, hc, hs⟩
    let U := (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' E
    have hu : IsCompact U := (show IsClosed U from hc.preimage continuous_subtype_val).isCompact
    refine ⟨⟨⟨U, hu⟩, ⟨⟨x, hs hx⟩, hx⟩⟩, ?_⟩
    exact (Subtype.image_preimage_val _ E).trans (inter_eq_self_of_subset_right hs)

abbrev HyperspaceRepresentsExactlyNonemptyClosedUnitSets := p944_l12_iff

theorem p944_l13 (K L : ClosedUnitHyperspace) :
    dist K L = hausdorffDist (RealCarrier K) (RealCarrier L) := by
  rw [Metric.NonemptyCompacts.dist_eq]
  exact (hausdorffDist_image isometry_subtype_coe).symm

abbrev HyperspaceDistanceIsRealHausdorffDistance := p944_l13

theorem p944_l13_cover (K L : ClosedUnitHyperspace) :
    dist K L = MutualCoverDistance (RealCarrier K) (RealCarrier L) := by
  obtain ⟨hk, _, sk⟩ := p944_l12_properties K
  obtain ⟨hl, _, sl⟩ := p944_l12_properties L
  exact (p944_l13 K L).trans (p832_l16_eq hk hl sk sl).symm

abbrev HyperspaceDistanceByMutualIntervalCovers := p944_l13_cover

theorem p944_l13_complete : CompleteSpace ClosedUnitHyperspace := by infer_instance

abbrev NonemptyClosedUnitHyperspaceIsComplete := p944_l13_complete

theorem p944_l13_near {K L : ClosedUnitHyperspace} {x ε : ℝ}
    (hx : x ∈ RealCarrier K) (h : dist K L < ε) :
    ∃ y ∈ RealCarrier L, dist x y < ε := by
  obtain ⟨hk, ck, _⟩ := p944_l12_properties K
  obtain ⟨hl, cl, _⟩ := p944_l12_properties L
  rw [p944_l13] at h
  exact exists_dist_lt_of_hausdorffDist_lt hx h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hk hl ck.isBounded cl.isBounded)

abbrev NearbyClosedUnitSetsSupplyNearbyPoints := @p944_l13_near

theorem p944_l16 (E : Set ℝ) :
    (interior E).Nonempty ↔ ∃ a b : ℚ, (a : ℝ) < b ∧ Icc (a : ℝ) b ⊆ E := by
  constructor
  · intro h
    obtain ⟨u, v, huv, hs⟩ := isOpen_interior.exists_Ioo_subset h
    obtain ⟨a, hua, hav⟩ := exists_rat_btwn huv
    obtain ⟨b, hab, hbv⟩ := exists_rat_btwn hav
    exact ⟨a, b, hab, fun _ hx =>
      interior_subset (hs ⟨hua.trans_le hx.1, hx.2.trans_lt hbv⟩)⟩
  · rintro ⟨a, b, hab, hs⟩
    exact (nonempty_Ioo.mpr hab).mono (interior_maximal (Ioo_subset_Icc_self.trans hs) isOpen_Ioo)

abbrev InteriorDetectedByRationalClosedIntervals := p944_l16

def p944_l18 (I : Set ℝ) : Set ClosedUnitHyperspace := {K | I ⊆ RealCarrier K}

abbrev UnitSetsContaining := p944_l18

theorem p944_l19 (F : ClosedUnitHyperspace) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ClosedUnitHyperspace, (RealCarrier S).Finite ∧
      RealCarrier S ⊆ range ((↑) : ℚ → ℝ) ∧ dist S F < ε := by
  obtain ⟨hn, hc, hs⟩ := p944_l12_properties F
  let F' : ClosedUnitFamily := ⟨⟨⟨RealCarrier F, hc⟩, hn⟩, hs⟩
  obtain ⟨S, ⟨hf, hr⟩, hd⟩ := note_332.2.exists_dist_lt F' hε
  obtain ⟨K, hK⟩ := (p944_l12_iff (S.val : Set ℝ)).mpr
    ⟨S.val.nonempty, S.val.isCompact.isClosed, S.property⟩
  refine ⟨K, hK ▸ hf, ?_, ?_⟩
  · rw [hK]
    exact fun x hx => (hr hx).2
  · rw [dist_comm, p944_l13, hK]
    exact hd

abbrev ApproximationByFiniteRationalUnitSets := p944_l19

/-- The ball of radius 1/4 about {0} cannot even meet the requirement of
one point in [1/2,1], independently of finiteness or rationality. -/
theorem p944_l20_obstruction :
    ∃ F : ClosedUnitHyperspace, RealCarrier F = {0} ∧
      ∀ S : ClosedUnitHyperspace, dist S F < 1 / 4 →
        RealCarrier S ∩ Icc (1 / 2 : ℝ) 1 = ∅ := by
  obtain ⟨F, hF⟩ := (p944_l12_iff {0}).mpr
    ⟨singleton_nonempty _, isClosed_singleton, singleton_subset_iff.mpr ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨F, hF, fun S h => eq_empty_of_forall_notMem ?_⟩
  rintro x ⟨hx, hxI⟩
  obtain ⟨y, hy, hxy⟩ := p944_l13_near hx h
  rw [hF, mem_singleton_iff] at hy
  rw [hy, Real.dist_eq, sub_zero] at hxy
  linarith [hxI.1, le_abs_self x]

abbrev DistantIntervalMissedByAllCloseApproximations := p944_l20_obstruction

/-- At a centre containing the test interval, adjoin both endpoints to a
finite rational approximation. This is the case needed at a point of A. -/
theorem p944_l20_corrected (F : ClosedUnitHyperspace) (ε : ℝ) (hε : 0 < ε)
    (a b : ℚ) (hab : (a : ℝ) < b) (hI : F ∈ UnitSetsContaining (Icc (a : ℝ) b)) :
    ∃ S : ClosedUnitHyperspace, (RealCarrier S).Finite ∧
      RealCarrier S ⊆ range ((↑) : ℚ → ℝ) ∧ dist S F < ε ∧
      (RealCarrier S ∩ Icc (a : ℝ) b).Nontrivial := by
  obtain ⟨T, ht, hr, hd⟩ := p944_l19 F _ (half_pos hε)
  have ha : (a : ℝ) ∈ RealCarrier F := hI (left_mem_Icc.mpr hab.le)
  have hb : (b : ℝ) ∈ RealCarrier F := hI (right_mem_Icc.mpr hab.le)
  let U : Set ℝ := insert (a : ℝ) (insert (b : ℝ) (RealCarrier T))
  have hf : U.Finite := (ht.insert _).insert _
  have hU : U ⊆ Icc 0 1 :=
    insert_subset ((p944_l12_properties F).2.2 ha)
      (insert_subset ((p944_l12_properties F).2.2 hb) (p944_l12_properties T).2.2)
  obtain ⟨S, hs⟩ := (p944_l12_iff U).mpr ⟨⟨_, mem_insert _ _⟩, hf.isClosed, hU⟩
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rwa [hs]
  · rw [hs]
    exact insert_subset ⟨a, rfl⟩ (insert_subset ⟨b, rfl⟩ hr)
  · rw [p944_l13, hs]
    refine (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
    · intro x hx
      rcases (show x = (a : ℝ) ∨ x = (b : ℝ) ∨ x ∈ RealCarrier T from hx) with rfl | rfl | hx
      · exact ⟨_, ha, (dist_self _).trans_le (half_pos hε).le⟩
      · exact ⟨_, hb, (dist_self _).trans_le (half_pos hε).le⟩
      · obtain ⟨y, hy, hxy⟩ := p944_l13_near hx hd
        exact ⟨y, hy, hxy.le⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := p944_l13_near hx ((dist_comm F T).trans_lt hd)
      exact ⟨y, mem_insert_of_mem _ (mem_insert_of_mem _ hy), hxy.le⟩
  · rw [hs]
    exact ⟨a, ⟨mem_insert _ _, left_mem_Icc.mpr hab.le⟩,
      b, ⟨mem_insert_of_mem _ (mem_insert _ _), right_mem_Icc.mpr hab.le⟩, hab.ne⟩

abbrev RationalApproximationMeetingAContainedIntervalTwice := p944_l20_corrected

theorem p944_l21 (S : ClosedUnitHyperspace) (hf : (RealCarrier S).Finite)
    {a b : ℝ} (hnt : (RealCarrier S ∩ Icc a b).Nontrivial) :
    ∃ u ∈ RealCarrier S ∩ Icc a b, ∃ v ∈ RealCarrier S ∩ Icc a b,
      u < v ∧ ∀ t ∈ RealCarrier S, t ≤ u ∨ v ≤ t := by
  obtain ⟨u, hu, w, hw, huw⟩ := hnt.exists_lt
  obtain ⟨v, hv⟩ := (hf.inter_of_left (Ioi u)).isCompact.exists_isLeast ⟨w, hw.1, huw⟩
  have huv : u < v := hv.1.2
  have hvw : v ≤ w := hv.2 ⟨hw.1, huw⟩
  refine ⟨u, hu, v, ⟨hv.1.1, hu.2.1.trans huv.le, hvw.trans hw.2.2⟩, huv, fun t ht => ?_⟩
  rcases le_or_gt t u with h | h
  · exact Or.inl h
  · exact Or.inr (hv.2 ⟨ht, h⟩)

abbrev ConsecutiveFiniteSetPointsInAnInterval := @p944_l21

theorem p944_l22 (S F : ClosedUnitHyperspace) {a b ε : ℝ}
    (hab : a < b) (hd : dist S F < ε) :
    ∃ δ > 0, δ < |a - b| / 3 ∧ ball S δ ⊆ ball F ε := by
  have hp : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab.ne)
  obtain ⟨δ, hδ, hu⟩ := exists_between (lt_min (show 0 < |a - b| / 3 by positivity)
    (sub_pos.mpr hd))
  exact ⟨δ, hδ, (lt_min_iff.mp hu).1, ball_subset_ball' (by linarith [(lt_min_iff.mp hu).2])⟩

abbrev ChooseSubballSmallerThanOneThirdOfGap := @p944_l22

/-- Figure 13.11: the inner right mark must be `b - δ`, not `a - δ`. -/
theorem figure_13_11_corrected {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hs : δ < |a - b| / 3) :
    a - δ < a ∧ a + δ < (a + b) / 2 ∧ (a + b) / 2 < b - δ := by
  rw [abs_of_neg (sub_neg.mpr hab)] at hs
  constructor
  · linarith
  constructor <;> linarith

abbrev CorrectedMidpointGapInFigureThirteenEleven := @figure_13_11_corrected

theorem p944_l24 (S T : ClosedUnitHyperspace) {a b δ : ℝ}
    (hab : a < b) (hg : ∀ t ∈ RealCarrier S, t ≤ a ∨ b ≤ t)
    (hδ : 0 < δ) (hs : δ < |a - b| / 3) (ht : T ∈ ball S δ) :
    (a + b) / 2 ∉ RealCarrier T := by
  intro hm
  obtain ⟨t, h, hd⟩ := p944_l13_near hm (mem_ball.mp ht)
  rw [Real.dist_eq, abs_lt] at hd
  obtain ⟨_, hl, hr⟩ := figure_13_11_corrected hab hδ hs
  rcases hg t h with h | h <;> linarith [hd.1, hd.2]

abbrev SetsInTheSmallBallOmitTheMidpoint := @p944_l24

private theorem missingPointSubball (S F : ClosedUnitHyperspace) {ε m : ℝ}
    (hd : dist S F < ε) (hm : m ∉ RealCarrier S) :
    ∃ δ > 0, ball S δ ⊆ ball F ε ∧ ∀ T ∈ ball S δ, m ∉ RealCarrier T := by
  obtain ⟨hn, hc, _⟩ := p944_l12_properties S
  have hp := (hc.isClosed.notMem_iff_infDist_pos hn).mp hm
  refine ⟨min (ε - dist S F) (infDist m (RealCarrier S)), lt_min (sub_pos.mpr hd) hp,
    ball_subset_ball' ?_, ?_⟩
  · linarith [min_le_left (ε - dist S F) (infDist m (RealCarrier S))]
  · intro T ht h
    obtain ⟨y, hy, hmy⟩ := p944_l13_near h (mem_ball.mp ht)
    exact ((lt_min_iff.mp hmy).2).not_ge (infDist_le_dist_of_mem hy)

theorem p944_l25 (F : ClosedUnitHyperspace) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ S : ClosedUnitHyperspace, ∃ δ > 0, ball S δ ⊆ ball F ε ∧
      UnitSetsContaining (Icc a b) ∩ ball S δ = ∅ := by
  obtain ⟨S, hf, _, hd⟩ := p944_l19 F _ hε
  have avoid : ∃ m ∈ Icc a b, ∃ δ > 0, ball S δ ⊆ ball F ε ∧
      ∀ T ∈ ball S δ, m ∉ RealCarrier T := by
    by_cases ha : a ∈ RealCarrier S
    · by_cases hb : b ∈ RealCarrier S
      · have hnt : (RealCarrier S ∩ Icc a b).Nontrivial :=
          ⟨a, ⟨ha, left_mem_Icc.mpr hab.le⟩, b, ⟨hb, right_mem_Icc.mpr hab.le⟩, hab.ne⟩
        obtain ⟨u, ⟨_, hu⟩, v, ⟨_, hv⟩, huv, hg⟩ := p944_l21 S hf hnt
        obtain ⟨δ, hp, hs, hsub⟩ := p944_l22 S F huv hd
        exact ⟨(u + v) / 2, ⟨by linarith [hu.1], by linarith [hv.2]⟩, δ, hp, hsub,
          fun T ht => p944_l24 S T huv hg hp hs ht⟩
      · exact ⟨b, right_mem_Icc.mpr hab.le, missingPointSubball S F hd hb⟩
    · exact ⟨a, left_mem_Icc.mpr hab.le, missingPointSubball S F hd ha⟩
  obtain ⟨m, hm, δ, hp, hsub, hmiss⟩ := avoid
  exact ⟨S, δ, hp, hsub, eq_empty_of_forall_notMem fun T h => hmiss T h.2 (h.1 hm)⟩

abbrev SubballAvoidingAllSupersetsOfTheInterval := @p944_l25

theorem p944_l27 {a b : ℝ} (hab : a < b) :
    IsNowhereDense (UnitSetsContaining (Icc a b)) :=
  (definition_13_104_iff _).mpr fun F _ hε => p944_l25 F hab hε

abbrev ContainingAFixedIntervalIsNowhereDense := @p944_l27

abbrev p945_l04 := {p : ℚ × ℚ // 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) < p.2 ∧ (p.2 : ℝ) ≤ 1}

abbrev RationalUnitIntervalIndex := p945_l04

/-- Index zero lists the first interval; the union below is independent of the listing. -/
theorem p945_l04_enum : ∃ e : ℕ → RationalUnitIntervalIndex, Function.Surjective e := by
  letI : Nonempty RationalUnitIntervalIndex := ⟨⟨(0, 1), by norm_num⟩⟩
  exact exists_surjective_nat _

abbrev RationalUnitSubintervalsCanBeEnumerated := p945_l04_enum

def p945_l06 (p : RationalUnitIntervalIndex) :=
  UnitSetsContaining (Icc (p.val.1 : ℝ) p.val.2)

abbrev RationalIntervalFamily := p945_l06

theorem p945_l07 (p : RationalUnitIntervalIndex) : IsNowhereDense (RationalIntervalFamily p) :=
  p944_l27 p.property.2.1

abbrev EachRationalIntervalFamilyIsNowhereDense := p945_l07

theorem p945_l08 : IsMeagre (⋃ p, RationalIntervalFamily p) :=
  isMeagre_iUnion fun p => (p945_l07 p).isMeagre

abbrev RationalIntervalUnionIsMeagre := p945_l08

theorem p945_l13 :
    {K : ClosedUnitHyperspace | (interior (RealCarrier K)).Nonempty} =
      ⋃ p, RationalIntervalFamily p := by
  ext K
  rw [mem_setOf_eq, p944_l16, mem_iUnion]
  constructor
  · rintro ⟨a, b, hab, hs⟩
    have h := hs.trans (p944_l12_properties K).2.2
    exact ⟨⟨(a, b), (h (left_mem_Icc.mpr hab.le)).1, hab,
      (h (right_mem_Icc.mpr hab.le)).2⟩, hs⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.val.1, p.val.2, p.property.2.1, hp⟩

abbrev InteriorExceptionIsExactlyTheRationalIntervalUnion := p945_l13

theorem p945_l14 :
    IsMeagre {K : ClosedUnitHyperspace | (interior (RealCarrier K)).Nonempty} := by
  rw [p945_l13]
  exact p945_l08

abbrev ClosedUnitSetsWithInteriorAreMeagre := p945_l14

theorem p944_l15 :
    {K : ClosedUnitHyperspace | (interior (RealCarrier K)).Nonempty} ∉
      residual ClosedUnitHyperspace := by
  obtain ⟨K, _⟩ := p944_l20_obstruction
  letI : Nonempty ClosedUnitHyperspace := ⟨K⟩
  exact fun h => not_isMeagre_of_mem_residual h p945_l14

abbrev HavingInteriorIsNotTypical := p944_l15

/-- Question 1, equation (47). -/
theorem p945_l16 :
    {K : ClosedUnitHyperspace | IsNowhereDense (RealCarrier K)} ∈ residual ClosedUnitHyperspace := by
  have hA := p945_l14
  rw [IsMeagre] at hA
  apply Filter.mem_of_superset hA
  intro K h
  exact (p944_l12_properties K).2.1.isClosed.isNowhereDense_iff.mpr
    (not_nonempty_iff_eq_empty.mp h)

abbrev TypicallyClosedUnitSetsAreNowhereDense := p945_l16

end Bruckner.ElementaryRealAnalysis.Chapter13
