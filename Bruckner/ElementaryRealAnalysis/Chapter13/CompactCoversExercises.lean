import Bruckner.ElementaryRealAnalysis.Chapter13.CompactCovers
import Bruckner.ElementaryRealAnalysis.Chapter04.CompactSequencesExercises
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! §13.12.3, Exercises 23–29 and 31–34. The Lindelöf exercise is in
`CompactCovers`, before the theorem that uses it. Exercises 24–26 use only
the finite-subfamily hypothesis, not sequential compactness. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set TopologicalSpace

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {K : Set X}

theorem exercise_13_12_23_a :
    MetricOpenCover Chapter04.CountingPoints Chapter04.CountingIntervalFamily ∧
    ¬ ∃ D ⊆ Chapter04.CountingIntervalFamily, D.Finite ∧ Chapter04.CountingPoints ⊆ ⋃₀ D := by
  obtain ⟨hc, hn, _⟩ := Chapter04.example_4_31
  exact ⟨⟨fun U hu => (hc.1 U hu).1, hc.2⟩, hn⟩

abbrev CountingNumbersAdmitACoverWithNoFiniteSubcover := exercise_13_12_23_a

theorem exercise_13_12_23_b :
    MetricOpenCover (Ioo (0 : ℝ) 1) Chapter04.ReciprocalIntervalFamily ∧
    ¬ ∃ D ⊆ Chapter04.ReciprocalIntervalFamily, D.Finite ∧ Ioo (0 : ℝ) 1 ⊆ ⋃₀ D := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact isOpen_Ioo
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.1
    exact mem_sUnion.mpr ⟨Ioo (1 / ((n : ℝ) + 1)) 2, ⟨n, rfl⟩, hn, hx.2.trans one_lt_two⟩
  · rintro ⟨D, hd, hf, hc⟩
    have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.mpr zero_le_one
    have hz' := closure_mono hc hz
    rw [hf.closure_sUnion] at hz'
    obtain ⟨U, hu, hzU⟩ := mem_iUnion₂.mp hz'
    obtain ⟨n, rfl⟩ := hd hu
    have hn : 1 / ((n : ℝ) + 1) ≤ 0 :=
      closure_minimal (fun _ h => h.1.le :
        Ioo (1 / ((n : ℝ) + 1)) 2 ⊆ Ici (1 / ((n : ℝ) + 1))) isClosed_Ici hzU
    exact (not_le.mpr (by positivity)) hn

abbrev OpenUnitIntervalHasNoFiniteReciprocalSubcover := exercise_13_12_23_b

theorem exercise_13_12_23_c :
    ∃ C, MetricOpenCover (Chapter04.RationalPoints ∩ Icc 0 1) C ∧
      ¬ ∃ D ⊆ C, D.Finite ∧ Chapter04.RationalPoints ∩ Icc 0 1 ⊆ ⋃₀ D := by
  rw [inter_comm]
  obtain ⟨C, ho, hc, hn⟩ := Chapter04.exercise_4_5_4
  exact ⟨C, ⟨fun U hu => (ho U hu).1, hc⟩, hn⟩

abbrev RationalUnitIntervalCoverOmittingAnIrrationalLimit := exercise_13_12_23_c

theorem exercise_13_12_24 (h : MetricHeineBorel K) : Bornology.IsBounded K := by
  obtain ⟨s, hf, hs⟩ := finiteIndicesOfMetricCover h (fun x : X => Metric.ball x 1)
    (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
  have hb : Bornology.IsBounded (⋃ x ∈ s, Metric.ball x 1) :=
    (Bornology.isBounded_biUnion hf).mpr fun _ _ => Metric.isBounded_ball
  exact hb.subset hs

abbrev FiniteUnitBallSubcoverGivesBoundedness := @exercise_13_12_24

theorem exercise_13_12_25 (h : MetricHeineBorel K) : IsClosed K := by
  apply isClosed_of_closure_subset
  intro z hz
  by_contra hn
  let r := fun x : K => dist z x.val / 2
  have hp (x : K) : 0 < dist z x.val :=
    dist_pos.mpr (fun he => hn (he.symm ▸ x.property))
  obtain ⟨s, hf, hs⟩ := finiteIndicesOfMetricCover h
    (fun x : K => Metric.ball x.val (r x)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hp ⟨x, hx⟩))⟩)
  have hsub : K ⊆ ⋃ x ∈ s, Metric.closedBall x.val (r x) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_closedBall hxy⟩
  have hc : IsClosed (⋃ x ∈ s, Metric.closedBall x.val (r x)) :=
    hf.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  obtain ⟨x, _, hzx⟩ := mem_iUnion₂.mp (closure_minimal hsub hc hz)
  exact (half_lt_self (hp x)).not_ge (Metric.mem_closedBall.mp hzx)

abbrev FiniteSubcoverAvoidsEachExteriorPoint := @exercise_13_12_25

theorem exercise_13_12_26 (h : MetricHeineBorel K) : SeparableSpace K := by
  have net (n : ℕ) : ∃ S : Set K, S.Finite ∧
      K ⊆ ⋃ x ∈ S, Metric.ball x.val (unitFraction13 n) := by
    have hp : 0 < unitFraction13 n := by unfold unitFraction13; positivity
    exact finiteIndicesOfMetricCover h (fun x : K => Metric.ball x.val (unitFraction13 n))
      (fun _ => Metric.isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hp⟩)
  choose S hf hs using net
  refine ⟨⟨⋃ n, S n, countable_iUnion (fun n => (hf n).countable), fun x => ?_⟩⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs n x.property)
  exact ⟨y, mem_iUnion.mpr ⟨n, hy⟩, (Metric.mem_ball.mp hxy).trans hn⟩

abbrev CountableUnionOfFiniteCenterSetsIsDense := @exercise_13_12_26

theorem exercise_13_12_27 (hd : ∀ x y : X, x ≠ y → dist x y = 1) :
    IsCompact K ↔ K.Finite := by
  constructor
  · intro hk
    obtain ⟨s, hf, hs⟩ := finiteIndicesOfMetricCover (p911_l23_iff.mpr hk)
      (fun x : X => ({x} : Set X)) (fun x => (example_13_18_4 hd {x}).1)
      (fun x _ => mem_iUnion.mpr ⟨x, mem_singleton x⟩)
    rw [biUnion_of_singleton] at hs
    exact hf.subset hs
  · exact fun hf => hf.isCompact

abbrev CompactSetsForUnitDistanceAreExactlyFinite := @exercise_13_12_27

theorem exercise_13_12_28 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  choose r hr hlocal using fun x : X =>
    Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hcover⟩ := finiteIndicesOfMetricCover
    (p911_l23_iff.mpr (isCompact_univ : IsCompact (Set.univ : Set X)))
    (fun x => Metric.ball x (r x / 2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr x))⟩)
  rcases s.eq_empty_or_nonempty with he | hne
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x _ _
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact False.elim (notMem_empty a (he ▸ ha))
  obtain ⟨a, _, hmin⟩ := Set.exists_min_image s r hs hne
  refine ⟨r a / 2, half_pos (hr a), ?_⟩
  intro x y hxy
  obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  have hxb := Metric.mem_ball.mp hx
  have hyb : dist y b < r b := by
    linarith only [dist_triangle_left y b x, hmin b hb, hxb, hxy]
  have hu := hlocal b (hxb.trans (half_lt_self (hr b)))
  have hv := hlocal b hyb
  linarith only [dist_triangle_right (f x) (f y) (f b), hu, hv]

abbrev UniformContinuityFromFiniteHalfRadiusSubcover := @exercise_13_12_28

theorem exercise_13_12_29 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    IsCompact (range f) := by
  apply p911_l23_iff.mp
  intro C hc
  have hpre : (Set.univ : Set X) ⊆ ⋃ U : C, f ⁻¹' U.val := by
    intro x _
    obtain ⟨U, hU, hx⟩ := mem_sUnion.mp (hc.2 (mem_range_self x))
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩
  obtain ⟨s, hs, hcov⟩ := finiteIndicesOfMetricCover (p911_l23_iff.mpr isCompact_univ)
    (fun U : C => f ⁻¹' U.val) (fun U => (hc.1 _ U.property).preimage hf) hpre
  refine ⟨Subtype.val '' s, ?_, hs.image _, ?_⟩
  · rintro _ ⟨U, _, rfl⟩
    exact U.property
  · rintro _ ⟨x, rfl⟩
    obtain ⟨U, hu, hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    exact mem_sUnion.mpr ⟨U.val, mem_image_of_mem _ hu, hx⟩

abbrev PullBackOpenCoversToProveCompactnessOfRange := @exercise_13_12_29

abbrev p913_l14 (K : Set X) : Prop :=
  ∀ C, MetricOpenCover K C → ∃ L : ℝ, 0 < L ∧
    ∀ x ∈ K, ∀ y ∈ K, dist x y < L → ∃ U ∈ C, x ∈ U ∧ y ∈ U

abbrev MetricLebesgueProperty := @p913_l14

theorem exercise_13_12_31 (hk : IsCompact K) : MetricLebesgueProperty K := by
  intro C hc
  obtain ⟨L, hL, hs⟩ := lebesgue_number_lemma_of_metric_sUnion hk hc.1 hc.2
  refine ⟨L, hL, fun x hx y _ hxy => ?_⟩
  obtain ⟨U, hu, hU⟩ := hs x hx
  exact ⟨U, hu, hU (Metric.mem_ball_self hL), hU (Metric.mem_ball'.mpr hxy)⟩

abbrev CompactOpenCoverHasPairLebesgueNumber := @exercise_13_12_31

theorem exercise_13_12_32 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  let C := range fun z : Y => f ⁻¹' Metric.ball z (ε / 2)
  have hc : MetricOpenCover univ C := by
    constructor
    · rintro _ ⟨z, rfl⟩
      exact Metric.isOpen_ball.preimage hf
    · intro x _
      exact mem_sUnion.mpr ⟨f ⁻¹' Metric.ball (f x) (ε / 2), ⟨f x, rfl⟩,
        Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨L, hL, h⟩ := exercise_13_12_31 isCompact_univ C hc
  refine ⟨L, hL, ?_⟩
  intro x y hxy
  obtain ⟨_, ⟨z, rfl⟩, hx, hy⟩ := h x (mem_univ _) y (mem_univ _) hxy
  have hx' : dist (f x) z < ε / 2 := hx
  have hy' : dist (f y) z < ε / 2 := hy
  linarith only [dist_triangle_right (f x) (f y) z, hx', hy']

abbrev UniformContinuityFromThePairLebesgueNumber := @exercise_13_12_32

theorem exercise_13_12_33 :
    ¬ IsCompact Chapter04.CountingPoints ∧ MetricLebesgueProperty Chapter04.CountingPoints := by
  refine ⟨fun hk => exercise_13_12_23_a.2
    (p911_l23_iff.mpr hk _ exercise_13_12_23_a.1), ?_⟩
  intro C hc
  refine ⟨1, zero_lt_one, ?_⟩
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ h
  have he : n = m := by
    by_contra hne
    apply (Nat.pairwise_one_le_dist hne).not_gt
    rw [Nat.dist_eq]
    rwa [Real.dist_eq, add_sub_add_right_eq_sub] at h
  subst m
  obtain ⟨U, hu, hx⟩ := mem_sUnion.mp (hc.2 (show (n : ℝ) + 1 ∈ Chapter04.CountingPoints
    from ⟨n, rfl⟩))
  exact ⟨U, hu, hx, hx⟩

abbrev CountingNumbersHaveLebesgueNumbersButAreNotCompact := exercise_13_12_33

theorem note_363 (F : Set (Set X)) :
    ⋂₀ F = ∅ ↔ (Set.univ : Set X) ⊆ ⋃₀ ((fun (U : Set X) => Uᶜ) '' F) := by
  rw [← compl_sInter, univ_subset_iff, compl_univ_iff]

abbrev EmptyIntersectionIffComplementsCover := @note_363

theorem exercise_13_12_34 :
    CompactSpace X ↔ ∀ F : Set (Set X), (∀ A ∈ F, IsClosed A) → ⋂₀ F = ∅ →
      ∃ D ⊆ F, D.Finite ∧ ⋂₀ D = ∅ := by
  let c := fun (U : Set X) => Uᶜ
  constructor
  · intro hk F hf he
    have hcov : MetricOpenCover univ (c '' F) := by
      refine ⟨?_, (note_363 F).mp he⟩
      rintro _ ⟨A, ha, rfl⟩
      exact (hf A ha).isOpen_compl
    obtain ⟨S, hS, hs, hc⟩ := p911_l23_iff.mpr (isCompact_univ_iff.mpr hk) _ hcov
    obtain ⟨D, hd, hfin, hD⟩ := hs.exists_subset_finite_image_eq hS
    refine ⟨D, hd, hfin, (note_363 D).mpr ?_⟩
    change (Set.univ : Set X) ⊆ ⋃₀ (c '' D)
    rwa [hD]
  · intro h
    apply isCompact_univ_iff.mp
    apply p911_l23_iff.mp
    intro C hc
    have he : ⋂₀ (c '' C) = ∅ := by
      change ⋂₀ ((fun (U : Set X) => Uᶜ) '' C) = ∅
      rw [← compl_sUnion, univ_subset_iff.mp hc.2, compl_univ]
    have hf : ∀ A ∈ c '' C, IsClosed A := by
      rintro _ ⟨U, hu, rfl⟩
      exact (hc.1 U hu).isClosed_compl
    obtain ⟨D, hd, hfin, hD⟩ := h _ hf he
    refine ⟨c '' D, ?_, hfin.image c, (note_363 D).mp hD⟩
    rintro _ ⟨A, ha, rfl⟩
    obtain ⟨U, hu, rfl⟩ := hd ha
    simpa only [c, compl_compl] using hu

abbrev CompactIffFiniteWitnessForEmptyClosedIntersection := @exercise_13_12_34

end Bruckner.ElementaryRealAnalysis.Chapter13
