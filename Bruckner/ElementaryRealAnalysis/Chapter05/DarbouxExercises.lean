import Bruckner.ElementaryRealAnalysis.Chapter05.Darboux
import Bruckner.ElementaryRealAnalysis.Chapter05.Extremal
import Bruckner.ElementaryRealAnalysis.Chapter05.OscillatingIVP
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Set.Subsingleton

/-! §5.8. Intermediate values, compact images, fixed points and the
equivalent formulations for arbitrary real intervals. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {I J : Set ℝ} {a b : ℝ} {f : ℝ → ℝ}

theorem p350_l19 :
    ∃ g : ℝ → ℝ, IntermediateValueOn g (Set.univ : Set ℝ) ∧
      ¬ ContinuousOn g (Set.univ : Set ℝ) :=
  ⟨ReciprocalSine, example_5_28.2.2, fun h => p329_l05.2.2 (continuousOn_univ.mp h).continuousAt⟩

abbrev DarbouxPropertyDoesNotImplyContinuity := p350_l19

theorem exercise_5_8_1 (hI : I.OrdConnected) (hm : MonotoneOn f I)
    (hd : IntermediateValueOn f I) : ContinuousOn f I := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hall : ∀ t ∈ I, l < f t
    · exact eventually_mem_nhdsWithin.mono fun t ht => hall t ht
    push Not at hall
    obtain ⟨u, hu, hu'⟩ := hall
    have hux : u < x := lt_of_not_ge fun h => hl.not_ge ((hm hx hu h).trans hu')
    obtain ⟨d, hld, hdx⟩ := exists_between hl
    obtain ⟨v, hv, he⟩ := hd u hu x hx hux d (mem_uIoo_of_lt (hu'.trans_lt hld) hdx)
    have hvI : v ∈ I := hI.out hu hx (Ioo_subset_Icc_self hv)
    have hleft : ∀ᶠ t in 𝓝[I] x, v < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv.2)
    filter_upwards [hleft, eventually_mem_nhdsWithin] with t hvt ht
    exact (show l < f v by rw [he]; exact hld).trans_le (hm hvI ht hvt.le)
  · intro r hr
    by_cases hall : ∀ t ∈ I, f t < r
    · exact eventually_mem_nhdsWithin.mono fun t ht => hall t ht
    push Not at hall
    obtain ⟨u, hu, hu'⟩ := hall
    have hxu : x < u := lt_of_not_ge fun h => hr.not_ge (hu'.trans (hm hu hx h))
    obtain ⟨d, hxd, hdr⟩ := exists_between hr
    obtain ⟨v, hv, he⟩ := hd x hx u hu hxu d (mem_uIoo_of_lt hxd (hdr.trans_le hu'))
    have hvI : v ∈ I := hI.out hx hu (Ioo_subset_Icc_self hv)
    have hright : ∀ᶠ t in 𝓝[I] x, t < v := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv.1)
    filter_upwards [hright, eventually_mem_nhdsWithin] with t htv ht
    exact (hm ht hvI htv.le).trans_lt (by rw [he]; exact hdr)

abbrev NondecreasingDarbouxFunctionIsContinuous := @exercise_5_8_1

theorem note_5_8_8_b (hI : I.OrdConnected) :
    IntermediateValueOn f I ↔
      ∀ J ⊆ I, IsPreconnected J → IsPreconnected (f '' J) := by
  constructor
  · intro hd J hsub hJ
    apply isPreconnected_iff_ordConnected.mpr
    constructor
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ d hd'
    rcases hd'.1.eq_or_lt with he | hl
    · exact ⟨u, hu, he⟩
    rcases hd'.2.eq_or_lt with he | hr
    · exact ⟨v, hv, he.symm⟩
    obtain ⟨t, ht, he⟩ := note_5_8_8_a.mp hd u (hsub hu) v (hsub hv) (hl.trans hr).ne
      d (mem_uIoo_of_lt hl hr)
    exact ⟨t, hJ.ordConnected.uIcc_subset hu hv (uIoo_subset_uIcc_self ht), he⟩
  · intro h a ha b hb hab d hd
    have hJ := (h (Icc a b) (hI.out ha hb) isPreconnected_Icc).ordConnected
    have hfa := mem_image_of_mem f (left_mem_Icc.mpr hab.le)
    have hfb := mem_image_of_mem f (right_mem_Icc.mpr hab.le)
    obtain ⟨x, hx, he⟩ := hJ.uIcc_subset hfa hfb (uIoo_subset_uIcc_self hd)
    subst d
    refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, rfl⟩
    · rintro rfl
      exact left_notMem_uIoo hd
    · rintro rfl
      exact right_notMem_uIoo hd

abbrev IntermediateValuesIffPreservesConnectedSubsets := @note_5_8_8_b

theorem note_5_8_2 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ m M : ℝ, IsLeast (f '' Icc a b) m ∧ IsGreatest (f '' Icc a b) M ∧
      f '' Icc a b = Icc m M := by
  obtain ⟨⟨M, hM⟩, ⟨m, hm⟩⟩ := theorem_5_52_corrected (nonempty_Icc.mpr hab)
    isClosed_Icc (Metric.isBounded_Icc a b) hf
  have hJ := (note_5_8_8_b ordConnected_Icc).mp (p350_l20 hf)
    (Icc a b) (Subset.refl _) isPreconnected_Icc
  refine ⟨m, M, hm, hM, Subset.antisymm ?_ (hJ.Icc_subset hm.1 hM.1)⟩
  exact fun _ hy => ⟨hm.2 hy, hM.2 hy⟩

abbrev ClosedIntervalImageBetweenAttainedExtrema := @note_5_8_2

theorem exercise_5_8_2 (hK : IsCompact I) (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    IsCompact (f '' I) ∧ (f '' I).OrdConnected := by
  by_cases hn : I.Nonempty
  · have he := eq_Icc_of_connected_compact ⟨hn, hI.isPreconnected⟩ hK
    rw [he] at hn hf ⊢
    obtain ⟨m, M, _, _, him⟩ := note_5_8_2 (nonempty_Icc.mp hn) hf
    rw [him]
    exact ⟨isCompact_Icc, ordConnected_Icc⟩
  · rw [not_nonempty_iff_eq_empty.mp hn, image_empty]
    exact ⟨isCompact_empty, ordConnected_empty⟩

abbrev ContinuousImagesOfCompactIntervals := @exercise_5_8_2

abbrev p352_l05 (f : ℝ → ℝ) (a b x : ℝ) : Prop :=
  x ∈ Icc a b ∧ Function.IsFixedPt f x

abbrev IntervalFixedPoint := p352_l05

theorem exercise_5_8_6 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : MapsTo f (Icc a b) (Icc a b)) : ∃ x, IntervalFixedPoint f a b x :=
  exists_mem_Icc_isFixedPt_of_mapsTo hf hab hm

abbrev ContinuousIntervalSelfMapHasFixedPoint := @exercise_5_8_6

theorem note_5_8_6_counterexample :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      ¬ SurjOn g (Icc 0 1) (Icc 0 1) ∧ IntervalFixedPoint g 0 1 0 := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨fun _ => 0, continuousOn_const, fun _ _ => hz, ?_, hz, rfl⟩
  intro h
  obtain ⟨x, _, he⟩ := h (right_mem_Icc.mpr zero_le_one)
  exact zero_ne_one he

abbrev ConstantSelfMapNeedNotBeOnto := note_5_8_6_counterexample

theorem note_5_8_6_corrected (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hs : SurjOn f (Icc a b) (Icc a b)) :
    (∃ x₁ ∈ Icc a b, f x₁ = a) ∧ (∃ x₂ ∈ Icc a b, f x₂ = b) ∧
      ∃ x, IntervalFixedPoint f a b x :=
  ⟨hs (left_mem_Icc.mpr hab), hs (right_mem_Icc.mpr hab),
    exists_mem_Icc_isFixedPt_of_surjOn hf hab hs⟩

abbrev OntoIntervalMapMeetsDiagonal := @note_5_8_6_corrected

theorem p352_l09 {x₁ : ℝ} (hm : MapsTo f (Icc a b) (Icc a b)) (hx : x₁ ∈ Icc a b) :
    f^[0] x₁ = x₁ ∧ (∀ n : ℕ, f^[n + 1] x₁ = f (f^[n] x₁)) ∧
      ∀ n : ℕ, f^[n] x₁ ∈ Icc a b :=
  ⟨rfl, fun n => Function.iterate_succ_apply' f n x₁, fun n => hm.iterate n hx⟩

abbrev IterationRecursionAndIntervalMembership := @p352_l09

theorem exercise_5_8_7 {x₁ z : ℝ} (hf : ContinuousOn f (Icc a b))
    (hm : MapsTo f (Icc a b) (Icc a b)) (hx : x₁ ∈ Icc a b)
    (hz : Tendsto (fun n : ℕ => f^[n] x₁) atTop (𝓝 z)) :
    IntervalFixedPoint f a b z := by
  obtain ⟨_, hstep, hmem⟩ := p352_l09 hm hx
  have hall : ∀ᶠ n in atTop, f^[n] x₁ ∈ Icc a b := Eventually.of_forall hmem
  have hzI := isClosed_Icc.mem_of_tendsto hz hall
  have hcomp := (hf z hzI).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hall⟩)
  have hnext : Tendsto (fun n : ℕ => f (f^[n] x₁)) atTop (𝓝 z) := by
    have h := hz.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, hstep] using h
  exact ⟨hzI, tendsto_nhds_unique hcomp hnext⟩

abbrev ConvergentIterationLimitsAreFixed := @exercise_5_8_7

private theorem darbouxOnInterval (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    IntermediateValueOn f I := by
  apply (p350_l22 hI).mpr
  intro u hu v hv _ _ hne
  exact theorem_5_53 (hf.mono (hI.out hu hv)) hne

theorem exercise_5_8_8_a (hI : I.OrdConnected) (hf : ContinuousOn f I)
    (ha : a ∈ I) (hb : b ∈ I) (hne : f a ≠ f b) {d : ℝ} (hd : d ∈ uIoo (f a) (f b)) :
    ∃ x ∈ uIoo a b, f x = d :=
  note_5_8_8_a.mp (darbouxOnInterval hI hf) a ha b hb hne d hd

abbrev ContinuousFunctionsAttainStrictIntermediateValues := @exercise_5_8_8_a

theorem exercise_5_8_8_b (hI : I.OrdConnected) (hf : ContinuousOn f I)
    (hsub : J ⊆ I) (hJ : J.OrdConnected) :
    (f '' J).OrdConnected ∧ (J.Nonempty → (∃ y, f '' J = {y}) ∨ (f '' J).Nontrivial) := by
  have hc := (note_5_8_8_b hI).mp (darbouxOnInterval hI hf) J hsub hJ.isPreconnected
  exact ⟨hc.ordConnected, fun hn => (hn.image f).exists_eq_singleton_or_nontrivial⟩

abbrev SubintervalImagesArePointsOrIntervals := @exercise_5_8_8_b

theorem exercise_5_8_9_closed :
    ∃ (g : ℝ → ℝ) (S : Set ℝ), Continuous g ∧ IsClosed S ∧ ¬ IsClosed (g '' S) := by
  refine ⟨Real.exp, (Set.univ : Set ℝ), Real.continuous_exp, isClosed_univ, ?_⟩
  rw [image_univ, Real.range_exp]
  intro hc
  have hz : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  rw [hc.closure_eq] at hz
  exact lt_irrefl _ (mem_Ioi.mp hz)

abbrev ExponentialDoesNotPreserveClosedSets := exercise_5_8_9_closed

theorem exercise_5_8_9_open :
    ∃ (g : ℝ → ℝ) (S : Set ℝ), Continuous g ∧ IsOpen S ∧ ¬ IsOpen (g '' S) := by
  refine ⟨fun _ => 0, (Set.univ : Set ℝ), continuous_const, isOpen_univ, ?_⟩
  rw [(univ_nonempty : (Set.univ : Set ℝ).Nonempty).image_const]
  exact not_isOpen_singleton _

abbrev ConstantMapDoesNotPreserveOpenSets := exercise_5_8_9_open

theorem exercise_5_8_10 (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    (∀ c : ℝ, (∀ x ∈ I, f x ≠ c) →
      (∀ x ∈ I, c < f x) ∨ (∀ x ∈ I, f x < c)) ∧
    IntermediateValueOn f I ∧ (∀ J ⊆ I, J.OrdConnected → (f '' J).OrdConnected) := by
  have him : ∀ J ⊆ I, J.OrdConnected → (f '' J).OrdConnected :=
    fun _ hsub hJ => (exercise_5_8_8_b hI hf hsub hJ).1
  refine ⟨?_, darbouxOnInterval hI hf, him⟩
  intro c hne
  by_contra hfail
  obtain ⟨hl, hu⟩ := not_or.mp hfail
  push Not at hl
  push Not at hu
  obtain ⟨x, hx, hfx⟩ := hl
  obtain ⟨y, hy, hfy⟩ := hu
  obtain ⟨t, ht, he⟩ := (him I (Subset.refl _) hI).out
    (mem_image_of_mem f hx) (mem_image_of_mem f hy) (show c ∈ Icc (f x) (f y) from ⟨hfx, hfy⟩)
  exact hne t ht he

abbrev DarbouxFormulationsOnArbitraryIntervals := @exercise_5_8_10

end Bruckner.ElementaryRealAnalysis.Chapter05
