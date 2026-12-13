import Bruckner.ElementaryRealAnalysis.Chapter05.Discontinuities
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence

/-! §5.9.2. A nontrivial side has a finite limit. Only interior points
are guaranteed to have both sides; an endpoint may be removable. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {I : Set ℝ} {f : ℝ → ℝ} {x a b : ℝ}

abbrev definition_5_56 (f : ℝ → ℝ) (I : Set ℝ) := MonotoneOn f I
abbrev NondecreasingOn := definition_5_56

abbrev definition_5_57 (f : ℝ → ℝ) (I : Set ℝ) := StrictMonoOn f I
abbrev IncreasingOn := definition_5_57

abbrev definition_5_58 (f : ℝ → ℝ) (I : Set ℝ) := AntitoneOn f I
abbrev NonincreasingOn := definition_5_58

abbrev definition_5_59 (f : ℝ → ℝ) (I : Set ℝ) := StrictAntiOn f I
abbrev DecreasingOn := definition_5_59

theorem p356_l04 (f : ℝ → ℝ) (I : Set ℝ) :
    (NondecreasingOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f x ≤ f y) ∧
    (NonincreasingOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f y ≤ f x) :=
  ⟨monotoneOn_iff_forall_lt, antitoneOn_iff_forall_lt⟩

abbrev WeakMonotonicityByStrictInputComparisons := p356_l04

def p356_l09 (f : ℝ → ℝ) (I : Set ℝ) : Prop := MonotoneOn f I ∨ AntitoneOn f I
abbrev MonotonicOn := p356_l09

def p356_l10 (f : ℝ → ℝ) (I : Set ℝ) : Prop := StrictMonoOn f I ∨ StrictAntiOn f I
abbrev StrictlyMonotonicOn := p356_l10

theorem p355_l25 :
    (∃ g : ℝ → ℝ, ∀ y, ¬ ContinuousAt g y) ∧
      ∀ g : ℝ → ℝ, MonotonicOn g (Set.univ : Set ℝ) → ∃ y, ContinuousAt g y := by
  constructor
  · refine ⟨Chapter04.RationalPoints.indicator (fun _ => (1 : ℝ)), ?_⟩
    intro y hc
    exact exercise_5_1_20 y ⟨_, hc.tendsto.mono_left nhdsWithin_le_nhds⟩
  · intro g hg
    have h : {y | ¬ ContinuousAt g y}.Countable := by
      rcases hg with hm | hm
      · exact (monotoneOn_univ.mp hm).countable_not_continuousAt
      · exact (antitoneOn_univ.mp hm).countable_not_continuousAt
    obtain ⟨y, hy⟩ := (h.dense_compl ℝ).nonempty
    exact ⟨y, not_not.mp hy⟩

abbrev MonotonicityExcludesNowhereContinuity := p355_l25

/- Use the increasing sequence argument once, reversing either order as needed.
Index zero represents the first point. On a missing side the filter is bottom,
so the center value is a permissible bound, not a claimed unique limit. -/
private theorem increasingLeft {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [FirstCountableTopology α] [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] {E : Set α} {z : α} {g : α → β}
    (hg : MonotoneOn g E) (hz : z ∈ E) :
    ∃ L, Tendsto g (𝓝[E ∩ Iio z] z) (𝓝 L) ∧ L ≤ g z ∧
      ∀ y ∈ E, y < z → g y ≤ L := by
  by_cases h : (𝓝[E ∩ Iio z] z).NeBot
  · have hs : IsLUB (E ∩ Iio z) z :=
      isLUB_of_mem_closure (fun _ hy => (mem_Iio.mp hy.2).le)
        (mem_closure_iff_nhdsWithin_neBot.mpr h)
    have hn : (E ∩ Iio z).Nonempty := by
      haveI := h
      exact Filter.nonempty_of_mem (self_mem_nhdsWithin (a := z))
    obtain ⟨u, hu, hlt, ht, hE⟩ := hs.exists_seq_strictMono_tendsto_of_notMem
      (fun he => lt_irrefl z he.2) hn
    have hm : Monotone (fun n => g (u n)) :=
      fun i j hij => hg (hE i).1 (hE j).1 (hu.monotone hij)
    have hub (n : ℕ) : g (u n) ≤ g z := hg (hE n).1 hz (hlt n).le
    have hlim := tendsto_atTop_ciSup hm ⟨g z, forall_mem_range.mpr hub⟩
    have hbound (y : α) (hy : y ∈ E) (hyz : y < z) : g y ≤ ⨆ n, g (u n) := by
      apply ge_of_tendsto hlim
      exact (ht.eventually (eventually_gt_nhds hyz)).mono fun n hn' =>
        hg hy (hE n).1 hn'.le
    refine ⟨_, tendsto_order.mpr ⟨?_, ?_⟩, le_of_tendsto' hlim hub, hbound⟩
    · intro l hl
      obtain ⟨n, hn'⟩ := (hlim.eventually (eventually_gt_nhds hl)).exists
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hlt n))] with y hy hy'
      exact hn'.trans_le (hg (hE n).1 hy.1 (mem_Ioi.mp hy').le)
    · intro r hr
      exact eventually_nhdsWithin_of_forall fun y hy => (hbound y hy.1 hy.2).trans_lt hr
  · refine ⟨g z, ?_, le_rfl, fun _ hy hlt => hg hy hz hlt.le⟩
    rw [not_neBot.mp h]
    exact tendsto_bot

theorem p356_l12 (hf : MonotonicOn f I) (hx : x ∈ I) :
    (∃ L, Tendsto f (𝓝[I ∩ Iio x] x) (𝓝 L)) ∧
    (∃ R, Tendsto f (𝓝[I ∩ Ioi x] x) (𝓝 R)) ∧ ¬ EssentialAt f I x := by
  have h : (∃ L, Tendsto f (𝓝[I ∩ Iio x] x) (𝓝 L)) ∧
      (∃ R, Tendsto f (𝓝[I ∩ Ioi x] x) (𝓝 R)) := by
    rcases hf with hm | hm
    · obtain ⟨L, hL, _⟩ := increasingLeft hm hx
      obtain ⟨R, hR, _⟩ := increasingLeft (α := ℝᵒᵈ) (β := ℝᵒᵈ) hm.dual hx
      exact ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    · obtain ⟨L, hL, _⟩ := increasingLeft (β := ℝᵒᵈ) hm.dual_right hx
      obtain ⟨R, hR, _⟩ := increasingLeft (α := ℝᵒᵈ) hm.dual_left hx
      exact ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  exact ⟨h.1, h.2, fun he => he.2.elim (fun hn => hn h.2) (fun hn => hn h.1)⟩

abbrev MonotonicFunctionsHaveNoEssentialPoints := @p356_l12

theorem p356_l14_endpoint :
    MonotoneOn (fun y : ℝ => y) (Icc 0 1) ∧
      ¬ (𝓝[Icc (0 : ℝ) 1 ∩ Iio 0] 0).NeBot := by
  refine ⟨fun _ _ _ _ h => h, not_neBot.mpr ?_⟩
  have he : Icc (0 : ℝ) 1 ∩ Iio 0 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => (mem_Iio.mp h.2).not_ge h.1.1
  rw [he, nhdsWithin_empty]

abbrev MonotonicEndpointNeedNotHaveTwoApproaches := p356_l14_endpoint

private theorem sideFilters (hx : x ∈ interior I) :
    𝓝[I ∩ Iio x] x = 𝓝[<] x ∧ 𝓝[I ∩ Ioi x] x = 𝓝[>] x := by
  have h := mem_interior_iff_mem_nhds.mp hx
  exact ⟨nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds h),
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds h)⟩

theorem theorem_5_60 (hf : MonotonicOn f I) (hx : x ∈ interior I) :
    ∃ L R, Tendsto f (𝓝[<] x) (𝓝 L) ∧ Tendsto f (𝓝[>] x) (𝓝 R) := by
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩, _⟩ := p356_l12 hf (interior_subset hx)
  rw [(sideFilters hx).1] at hL
  rw [(sideFilters hx).2] at hR
  exact ⟨L, R, hL, hR⟩

abbrev MonotonicInteriorSideLimits := @theorem_5_60

theorem p357_l13 (hf : MonotoneOn f I) (hx : x ∈ interior I) :
    ∃ L R, Tendsto f (𝓝[<] x) (𝓝 L) ∧ Tendsto f (𝓝[>] x) (𝓝 R) ∧
      L ≤ f x ∧ f x ≤ R ∧ (∀ y ∈ I, y < x → f y ≤ L) ∧ (∀ y ∈ I, x < y → R ≤ f y) := by
  obtain ⟨L, hL, hl, hleft⟩ := increasingLeft hf (interior_subset hx)
  obtain ⟨R, hR, hr, hright⟩ :=
    increasingLeft (α := ℝᵒᵈ) (β := ℝᵒᵈ) hf.dual (interior_subset hx)
  refine ⟨L, R, ?_, ?_, hl, hr, hleft, hright⟩
  · rw [← (sideFilters hx).1]
    exact hL
  · rw [← (sideFilters hx).2]
    exact hR

abbrev NondecreasingValuesBracketedBySideLimits := @p357_l13

theorem p357_l19 (hf : MonotoneOn f I) (hx : x ∈ interior I) :
    ¬ ContinuousWithinAt f I x ↔ ∃ d > 0, HasSignedJump I f x d := by
  constructor
  · intro hd
    obtain ⟨L, R, hL, hR, hl, hr, _⟩ := p357_l13 hf hx
    have hne : L < R := by
      refine lt_of_le_of_ne (hl.trans hr) ?_
      intro he
      have h : L = f x := le_antisymm hl (hr.trans he.ge)
      apply hd
      apply ContinuousAt.continuousWithinAt
      rw [h] at hL
      rw [← he, h] at hR
      exact continuousAt_iff_continuous_left'_right'.mpr ⟨hL, hR⟩
    refine ⟨R - L, sub_pos.mpr hne, ?_⟩
    unfold HasSignedJump exercise_5_1_27_jump
    rw [(sideFilters hx).1, (sideFilters hx).2]
    exact ⟨inferInstance, inferInstance, R, L, hR, hL, hne.ne', rfl⟩
  · rintro ⟨d, _, hd⟩
    exact (p354_l12 (interior_subset hx) f).mpr
      (.inr (.inl ⟨interior_subset hx, d, hd⟩))

abbrev NondecreasingInteriorDiscontinuityIffPositiveJump := @p357_l19

theorem p357_l25_corrected (hf : MonotonicOn f I) (hx : x ∈ interior I) :
    ¬ RemovableAt f I x ∧ ¬ EssentialAt f I x ∧
      (¬ ContinuousWithinAt f I x ↔ JumpAt f I x) := by
  have hn := (p356_l12 hf (interior_subset hx)).2.2
  have hnr : ¬ RemovableAt f I x := by
    rintro ⟨_, _, v, hv, hne⟩
    obtain ⟨hr, hl⟩ := (LimitSides.split I x f v).mp hv
    haveI : (𝓝[I ∩ Iio x] x).NeBot := by rw [(sideFilters hx).1]; infer_instance
    haveI : (𝓝[I ∩ Ioi x] x).NeBot := by rw [(sideFilters hx).2]; infer_instance
    apply hne
    have hx' := interior_subset hx
    rcases hf with hm | hm
    · exact le_antisymm
        (le_of_tendsto hl (eventually_nhdsWithin_of_forall fun _ hy =>
          hm hy.1 hx' (mem_Iio.mp hy.2).le))
        (ge_of_tendsto hr (eventually_nhdsWithin_of_forall fun _ hy =>
          hm hx' hy.1 (mem_Ioi.mp hy.2).le))
    · exact le_antisymm
        (le_of_tendsto hr (eventually_nhdsWithin_of_forall fun _ hy =>
          hm hx' hy.1 (mem_Ioi.mp hy.2).le))
        (ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun _ hy =>
          hm hy.1 hx' (mem_Iio.mp hy.2).le))
  exact ⟨hnr, hn, by simp only [p354_l12 (interior_subset hx), hnr, hn, false_or, or_false]⟩

abbrev OnlyJumpsAtMonotonicInteriorPoints := @p357_l25_corrected

theorem p357_l25_obstruction :
    ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧ RemovableAt g (Icc 0 1) 0 ∧
      ¬ JumpAt g (Icc 0 1) 0 := by
  let g : ℝ → ℝ := fun y => if y = 0 then 0 else 1
  have ht : Tendsto g (𝓝[Icc 0 1 \ {0}] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    exact eventually_nhdsWithin_of_forall fun y hy => (if_neg (show y ≠ 0 from hy.2)).symm
  refine ⟨g, ?_, ⟨left_mem_Icc.mpr zero_le_one, ?_, 1, ht, by simp [g]⟩,
    fun hj => p353_l28 hj ⟨1, ht⟩⟩
  · intro y hy z _ hyz
    by_cases he : y = 0
    · subst y
      by_cases hz : z = 0 <;> simp [g, hz]
    · have hz := (lt_of_le_of_ne hy.1 (Ne.symm he)).trans_le hyz
      simp [g, he, hz.ne']
  · rw [p285_l11, Icc_sdiff_left]
    exact left_nhdsWithin_Ioc_neBot zero_lt_one

abbrev MonotoneRemovableLeftEndpoint := p357_l25_obstruction

private theorem outsideGap (hf : MonotoneOn f I) (hx : x ∈ interior I)
    {L R : ℝ} (hL : Tendsto f (𝓝[<] x) (𝓝 L)) (hR : Tendsto f (𝓝[>] x) (𝓝 R)) :
    (∀ y ∈ I, y < x → f y ≤ L) ∧ (∀ y ∈ I, x < y → R ≤ f y) := by
  obtain ⟨l, r, hl, hr, _, _, h⟩ := p357_l13 hf hx
  rw [tendsto_nhds_unique hL hl, tendsto_nhds_unique hR hr]
  exact h

theorem p358_l04 (hf : MonotoneOn f I) (hx : x ∈ interior I)
    {L R : ℝ} (hL : Tendsto f (𝓝[<] x) (𝓝 L)) (hR : Tendsto f (𝓝[>] x) (𝓝 R)) :
    Ioo L R ∩ f '' I ⊆ {f x} := by
  obtain ⟨hl, hr⟩ := outsideGap hf hx hL hR
  rintro _ ⟨hv, y, hy, rfl⟩
  rcases lt_trichotomy y x with h | rfl | h
  · exact False.elim (hv.1.not_ge (hl y hy h))
  · exact mem_singleton _
  · exact False.elim (hv.2.not_ge (hr y hy h))

abbrev JumpGapMeetsImageOnlyAtCenterValue := @p358_l04

theorem p358_l06 (hI : I.OrdConnected) (hf : MonotoneOn f I) {y : ℝ}
    (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : x < y)
    {L R L' R' : ℝ} (hL : Tendsto f (𝓝[<] x) (𝓝 L))
    (hR : Tendsto f (𝓝[>] x) (𝓝 R)) (hL' : Tendsto f (𝓝[<] y) (𝓝 L'))
    (hR' : Tendsto f (𝓝[>] y) (𝓝 R')) : Disjoint (Ioo L R) (Ioo L' R') := by
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  have hz : z ∈ I := hI.out (interior_subset hx) (interior_subset hy) ⟨hxz.le, hzy.le⟩
  have h := ((outsideGap hf hx hL hR).2 z hz hxz).trans ((outsideGap hf hy hL' hR').1 z hz hzy)
  exact disjoint_left.mpr fun _ hv hw => hw.1.not_ge (hv.2.le.trans h)

abbrev OrderedPointsGiveDisjointJumpGaps := @p358_l06

theorem theorem_5_61 (hf : MonotonicOn f (Icc a b)) :
    {y ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) y}.Countable ∧
      Icc a b ⊆ closure {y ∈ Icc a b | ContinuousWithinAt f (Icc a b) y} := by
  have hc : {y ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) y}.Countable := by
    rcases hf with h | h
    · exact h.countable_not_continuousWithinAt
    · exact h.countable_not_continuousWithinAt
  refine ⟨hc, ?_⟩
  by_cases hab : a = b
  · subst b
    rw [Icc_self]
    intro y hy
    obtain rfl := mem_singleton_iff.mp hy
    exact subset_closure ⟨mem_singleton _, continuousWithinAt_singleton⟩
  · have hd := (hc.dense_compl ℝ).open_subset_closure_inter
      (show IsOpen (Ioo a b) from isOpen_Ioo)
    have hs : Ioo a b ⊆ closure {y ∈ Icc a b | ContinuousWithinAt f (Icc a b) y} := by
      refine hd.trans (closure_mono ?_)
      rintro y ⟨hy, hn⟩
      have hy' := Ioo_subset_Icc_self hy
      exact ⟨hy', not_not.mp fun h => hn ⟨hy', h⟩⟩
    have h := closure_minimal hs isClosed_closure
    rwa [closure_Ioo hab] at h

abbrev CountableDiscontinuitiesAndDenseContinuity := @theorem_5_61

theorem p358_l10 :
    ∃ g : ℝ → ℝ, Monotone g ∧
      (∀ n : ℤ, ∀ y ∈ Ico (n : ℝ) ((n : ℝ) + 1), g y = n) ∧
      (∀ n : ℤ, HasSignedJump (Set.univ : Set ℝ) g n 1) ∧
      {y | ¬ ContinuousAt g y}.Infinite := by
  let g : ℝ → ℝ := fun y => (⌊y⌋ : ℝ)
  have hj (n : ℤ) : HasSignedJump (Set.univ : Set ℝ) g n 1 := by
    unfold HasSignedJump exercise_5_1_27_jump
    rw [univ_inter, univ_inter]
    refine ⟨inferInstance, inferInstance, (n : ℝ), (n : ℝ) - 1, ?_,
      tendsto_floor_left' n, by linarith, by ring⟩
    exact (tendsto_floor_right' (α := ℝ) n).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine ⟨g, fun _ _ h => Int.cast_le.mpr (Int.floor_mono h), ?_, hj, ?_⟩
  · intro n y hy
    exact congrArg (fun m : ℤ => (m : ℝ)) (Int.floor_eq_iff.mpr hy)
  · have hi : (range ((↑) : ℤ → ℝ)).Infinite := infinite_range_of_injective Int.cast_injective
    refine hi.mono ?_
    rintro _ ⟨n, rfl⟩ hc
    exact p353_l28 ⟨mem_univ _, 1, hj n⟩ ⟨_, hc.tendsto.mono_left nhdsWithin_le_nhds⟩

abbrev IntegerStaircaseHasInfinitelyManyJumps := p358_l10

end Bruckner.ElementaryRealAnalysis.Chapter05
