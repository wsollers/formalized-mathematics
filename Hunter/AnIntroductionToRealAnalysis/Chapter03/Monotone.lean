import Hunter.AnIntroductionToRealAnalysis.Chapter03.DenseExamples
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Monotone

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02

variable {I : Set ℝ} {f : ℝ → ℝ} {c l r : ℝ}

theorem definition_3_50 (I : Set ℝ) (f : ℝ → ℝ) :
    (MonotoneOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f x ≤ f y) ∧
    (StrictMonoOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f x < f y) ∧
    (AntitoneOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f y ≤ f x) ∧
    (StrictAntiOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f y < f x) :=
  ⟨monotoneOn_iff_forall_lt, Iff.rfl, antitoneOn_iff_forall_lt, Iff.rfl⟩

abbrev FourMonotonicityConventions := definition_3_50

abbrev p039_l45 (f : ℝ → ℝ) (I : Set ℝ) := MonotoneOn f I ∨ AntitoneOn f I
abbrev MonotonicOn := p039_l45

abbrev p039_l46 (f : ℝ → ℝ) (I : Set ℝ) := StrictMonoOn f I ∨ StrictAntiOn f I
abbrev StrictlyMonotonicOn := p039_l46

theorem p040_l06 (v : ℝ) (I : Set ℝ) :
    MonotoneOn (fun _ => v) I ∧ AntitoneOn (fun _ => v) I :=
  ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩

abbrev ConstantsHaveBothDirections := p040_l06

theorem p040_l15 (hf : MonotoneOn f I) (hc : c ∈ I) (hi : I ∈ 𝓝[<] c) :
    let S := f '' (I ∩ Iio c)
    S.Nonempty ∧ f c ∈ upperBounds S ∧ sSup S ≤ f c ∧
      Tendsto f (𝓝[<] c) (𝓝 (sSup S)) := by
  intro S
  have hm : ∀ᶠ x in 𝓝[<] c, x ∈ I ∩ Iio c := inter_mem hi self_mem_nhdsWithin
  obtain ⟨x, hx⟩ := hm.exists
  have hn : S.Nonempty := ⟨f x, mem_image_of_mem _ hx⟩
  have hu : f c ∈ upperBounds S := by
    rintro _ ⟨y, hy, rfl⟩
    exact hf hy.1 hc (show y < c from hy.2).le
  have hb : BddAbove S := ⟨_, hu⟩
  refine ⟨hn, hu, csSup_le hn (fun _ h => hu h), tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup hn ha
    have he : ∀ᶠ z in 𝓝[<] c, y < z :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show y < c from hy.2))
    filter_upwards [hm, he] with z hz hyz
    exact h.trans_le (hf hy.1 hz.1 hyz.le)
  · intro b h
    exact hm.mono fun _ hz => (le_csSup hb (mem_image_of_mem _ hz)).trans_lt h

abbrev IncreasingLeftSupremum := @p040_l15

theorem p040_l22 :
    Monotone Real.sign ∧ Tendsto Real.sign (𝓝[<] 0) (𝓝 (-1)) ∧ -1 < Real.sign 0 := by
  refine ⟨?_, example_2_10.2, by norm_num⟩
  intro x y h
  unfold Real.sign
  split_ifs <;> linarith

abbrev LeftLimitStrictlyBelowValue := p040_l22

theorem p040_l31 (hf : MonotoneOn f I) (hc : c ∈ I) (hi : I ∈ 𝓝[>] c) :
    let S := f '' (I ∩ Ioi c)
    S.Nonempty ∧ f c ∈ lowerBounds S ∧ f c ≤ sInf S ∧
      Tendsto f (𝓝[>] c) (𝓝 (sInf S)) := by
  intro S
  have hm : ∀ᶠ x in 𝓝[>] c, x ∈ I ∩ Ioi c := inter_mem hi self_mem_nhdsWithin
  obtain ⟨x, hx⟩ := hm.exists
  have hn : S.Nonempty := ⟨f x, mem_image_of_mem _ hx⟩
  have hl : f c ∈ lowerBounds S := by
    rintro _ ⟨y, hy, rfl⟩
    exact hf hc hy.1 (show c < y from hy.2).le
  have hb : BddBelow S := ⟨_, hl⟩
  refine ⟨hn, hl, le_csInf hn (fun _ h => hl h), tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a h
    exact hm.mono fun _ hz => h.trans_le (csInf_le hb (mem_image_of_mem _ hz))
  · intro b hb'
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt hn hb'
    have he : ∀ᶠ z in 𝓝[>] c, z < y :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show c < y from hy.2))
    filter_upwards [hm, he] with z hz hzy
    exact (hf hz.1 hy.1 hzy.le).trans_lt h

abbrev IncreasingRightInfimum := @p040_l31

lemma neg_increasing (hf : AntitoneOn f I) : MonotoneOn (fun x => -f x) I :=
  fun _ hx _ hy h => neg_le_neg (hf hx hy h)

theorem theorem_3_51 (hf : MonotonicOn f I) (hc : c ∈ interior I) :
    ∃ l r, Tendsto f (𝓝[<] c) (𝓝 l) ∧ Tendsto f (𝓝[>] c) (𝓝 r) ∧
      (l ≤ f c ∧ f c ≤ r ∨ r ≤ f c ∧ f c ≤ l) := by
  have hm := interior_subset hc
  have hl : I ∈ 𝓝[<] c := mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hc)
  have hr : I ∈ 𝓝[>] c := mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hc)
  rcases hf with h | h
  · obtain ⟨_, _, h1, ht⟩ := p040_l15 h hm hl
    obtain ⟨_, _, h2, hu⟩ := p040_l31 h hm hr
    exact ⟨_, _, ht, hu, .inl ⟨h1, h2⟩⟩
  · obtain ⟨_, _, h1, ht⟩ := p040_l15 (neg_increasing h) hm hl
    obtain ⟨_, _, h2, hu⟩ := p040_l31 (neg_increasing h) hm hr
    refine ⟨-sSup ((fun x => -f x) '' (I ∩ Iio c)), -sInf ((fun x => -f x) '' (I ∩ Ioi c)),
      ?_, ?_, .inr ⟨?_, ?_⟩⟩
    · simpa only [neg_neg] using ht.neg
    · simpa only [neg_neg] using hu.neg
    · simpa only [neg_neg] using neg_le_neg h2
    · simpa only [neg_neg] using neg_le_neg h1

abbrev FiniteMonotoneSideLimits := @theorem_3_51

theorem p040_l37 {a b : ℝ} (hab : a < b) (hf : MonotonicOn f (Icc a b)) :
    (∃ l, Tendsto f (𝓝[<] b) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[>] a) (𝓝 r) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases hf with h | h
  · exact ⟨⟨_, (p040_l15 h hb (Icc_mem_nhdsLT hab)).2.2.2⟩,
      ⟨_, (p040_l31 h ha (Icc_mem_nhdsGT hab)).2.2.2⟩⟩
  · have hl := (p040_l15 (neg_increasing h) hb (Icc_mem_nhdsLT hab)).2.2.2.neg
    have hr := (p040_l31 (neg_increasing h) ha (Icc_mem_nhdsGT hab)).2.2.2.neg
    simp only [neg_neg] at hl hr
    exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩

abbrev InwardLimitsAtEndpoints := @p040_l37

theorem p040_l43 (hf : MonotoneOn f I) (hc : c ∈ interior I)
    (hl : Tendsto f (𝓝[<] c) (𝓝 l)) (hr : Tendsto f (𝓝[>] c) (𝓝 r)) :
    (∀ x ∈ I, ∀ y ∈ I, x < c → c < y → f x ≤ f c ∧ f c ≤ f y) ∧ l ≤ f c ∧ f c ≤ r := by
  have hm := interior_subset hc
  have hi := mem_interior_iff_mem_nhds.mp hc
  obtain ⟨_, _, h1, h2⟩ := p040_l15 hf hm (mem_nhdsWithin_of_mem_nhds hi)
  obtain ⟨_, _, h3, h4⟩ := p040_l31 hf hm (mem_nhdsWithin_of_mem_nhds hi)
  rw [tendsto_nhds_unique hl h2, tendsto_nhds_unique hr h4]
  exact ⟨fun _ hx _ hy hx' hy' => ⟨hf hx hm hx'.le, hf hm hy hy'.le⟩, h1, h3⟩

abbrev IncreasingValueBetweenLimits := @p040_l43

theorem p041_l03 (hf : MonotonicOn f I) (hc : c ∈ interior I)
    (hl : Tendsto f (𝓝[<] c) (𝓝 l)) (hr : Tendsto f (𝓝[>] c) (𝓝 r)) :
    ContinuousWithinAt f I c ↔ l = r := by
  rw [continuousWithinAt_iff_continuousAt (mem_interior_iff_mem_nhds.mp hc),
    continuousAt_iff_continuous_left'_right']
  constructor
  · rintro ⟨h1, h2⟩
    exact (tendsto_nhds_unique hl h1.tendsto).trans (tendsto_nhds_unique h2.tendsto hr)
  · intro heq
    subst r
    obtain ⟨_, _, h1, h2, h⟩ := theorem_3_51 hf hc
    rw [tendsto_nhds_unique h1 hl, tendsto_nhds_unique h2 hr] at h
    have he : l = f c := by rcases h with h | h <;> exact le_antisymm h.1 h.2
    rw [he] at hl hr
    exact ⟨hl, hr⟩

abbrev EqualLimitsCriterion := @p041_l03

lemma split_deleted (f : ℝ → ℝ) (hc : c ∈ interior I) (L : ℝ) :
    Tendsto f (approach I c) (𝓝 L) ↔
      Tendsto f (𝓝[<] c) (𝓝 L) ∧ Tendsto f (𝓝[>] c) (𝓝 L) := by
  have hi := mem_interior_iff_mem_nhds.mp hc
  rw [approach, ← nhdsWithinLT_sup_nhdsWithinGT, tendsto_sup,
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (t := Iio c) hi),
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (t := Ioi c) hi)]

theorem corollary_3_52 (hf : MonotonicOn f I) (hc : c ∈ interior I)
    (hd : ¬ ContinuousWithinAt f I c) : JumpWithin I f c := by
  obtain ⟨l, r, hl, hr, _⟩ := theorem_3_51 hf hc
  have hn := mt (p041_l03 hf hc hl hr).mpr hd
  refine ⟨?_, l, r, hl.mono_left (nhdsWithin_mono _ inter_subset_right),
    hr.mono_left (nhdsWithin_mono _ inter_subset_right), hn⟩
  rintro ⟨L, ht⟩
  obtain ⟨h1, h2⟩ := (split_deleted f hc L).mp ht
  exact hn ((tendsto_nhds_unique hl h1).trans (tendsto_nhds_unique h2 hr))

abbrev MonotoneInteriorJump := @corollary_3_52

theorem p041_l07 (hf : MonotonicOn f I) (hc : c ∈ interior I) :
    ¬ RemovableWithin I f c ∧ ¬ EssentialWithin I f c := by
  obtain ⟨l, r, hl, hr, _⟩ := theorem_3_51 hf hc
  constructor
  · rintro ⟨L, ht, hne⟩
    obtain ⟨h1, h2⟩ := (split_deleted f hc L).mp ht
    have h := (p041_l03 hf hc h1 h2).mpr rfl
    exact hne (tendsto_nhds_unique h1 (h.continuousAt
      (mem_interior_iff_mem_nhds.mp hc)).continuousWithinAt.tendsto)
  · rintro ⟨_, h | h⟩
    · exact h ⟨l, hl.mono_left (nhdsWithin_mono _ inter_subset_right)⟩
    · exact h ⟨r, hr.mono_left (nhdsWithin_mono _ inter_subset_right)⟩

abbrev NoOtherInteriorDiscontinuities := @p041_l07

def endSteps (x : ℝ) : ℝ := if x ≤ 0 then -1 else if x < 1 then 0 else 1

theorem p041_l08 :
    MonotoneOn endSteps (Icc 0 1) ∧ RemovableWithin (Icc 0 1) endSteps 0 ∧
    RemovableWithin (Icc 0 1) endSteps 1 := by
  have hs (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : endSteps x = 0 :=
    by simp [endSteps, hx.1.not_ge, hx.2]
  refine ⟨?_, ⟨0, ?_, by norm_num [endSteps]⟩, ⟨0, ?_, by norm_num [endSteps]⟩⟩
  · intro x hx y hy h
    unfold endSteps
    split_ifs <;> linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with x hx hu
    exact (hs x ⟨hx.1.1.lt_of_ne (Ne.symm hx.2), hu⟩).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with x hx hl
    exact (hs x ⟨hl, hx.1.2.lt_of_ne hx.2⟩).symm

abbrev RemovableAtBothEndpoints := p041_l08

theorem p041_l13 (hf : MonotonicOn f I) :
    {x ∈ I | ¬ ContinuousWithinAt f I x}.Countable :=
  hf.elim (fun h => h.countable_not_continuousWithinAt) (fun h => h.countable_not_continuousWithinAt)

abbrev CountableMonotoneDiscontinuities := @p041_l13

def staircase (x : ℝ) : ℝ := (⌊x⌋ : ℤ)

theorem p041_l14 :
    Monotone staircase ∧ {x | ¬ ContinuousAt staircase x}.Countable ∧
      {x | ¬ ContinuousAt staircase x}.Infinite := by
  have hm : Monotone staircase := fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  refine ⟨hm, hm.countable_not_continuousAt, ?_⟩
  have hi : Function.Injective (fun n : ℤ => (n : ℝ)) := Int.cast_injective
  refine (infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n, rfl⟩ h
  have ht : Tendsto staircase (𝓝[<] (n : ℝ)) (𝓝 ((n : ℝ) - 1)) := tendsto_floor_left' n
  have he := tendsto_nhds_unique ht (h.continuousWithinAt (s := Iio (n : ℝ))).tendsto
  simp only [staircase, Int.floor_intCast] at he
  linarith

abbrev CountablyInfiniteStaircaseJumps := p041_l14

theorem p041_l15 :
    ¬ {x | ¬ ContinuousAt dirichlet x}.Countable ∧ ¬ MonotonicOn dirichlet univ := by
  have he : {x | ¬ ContinuousAt dirichlet x} = univ :=
    eq_univ_of_forall (fun x => (example_3_13 x).1)
  have hn : ¬ {x | ¬ ContinuousAt dirichlet x}.Countable := by rw [he]; exact not_countable_univ
  exact ⟨hn, fun h => hn (by simpa [continuousWithinAt_univ] using p041_l13 h)⟩

abbrev UncountableDirichletDiscontinuities := p041_l15

end Hunter.AnIntroductionToRealAnalysis.Chapter03
