import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds
import Mathlib.Tactic.Choose

/-! Local bounds in §§4.5.4–4.5.5. All statements about a function on `E`
depend only on its restriction to `E`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

noncomputable section

theorem p273_l11 {E : Set ℝ} {f : ℝ → ℝ} (hc : IsClosed E)
    (hb : Bornology.IsBounded E) (hf : LocallyBoundedOn f E) : GloballyBoundedOn f E := by
  let C := {U : Set ℝ | (IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) ∧
    GloballyBoundedOn f (E ∩ U)}
  have hC : OpenIntervalCover E C := by
    refine ⟨fun _ h => h.1, ?_⟩
    intro x hx
    obtain ⟨δ, hδ, M, hM⟩ := hf x hx
    have hxU : x ∈ Ioo (x - δ) (x + δ) :=
      ⟨sub_lt_self x hδ, lt_add_of_pos_right x hδ⟩
    exact mem_sUnion.mpr ⟨Ioo (x - δ) (x + δ),
      ⟨⟨isOpen_Ioo, ordConnected_Ioo, ⟨x, hxU⟩⟩, ⟨M, hM⟩⟩, hxU⟩
  obtain ⟨D, hd, hfin, hcov⟩ := (theorem_4_33 E).mpr ⟨hc, hb⟩ C hC
  have hlocal : ∀ U ∈ D, ∃ M : ℝ, ∀ t ∈ E ∩ U, |f t| ≤ M :=
    fun _ h => (hd h).2
  choose! M hM using hlocal
  obtain ⟨B, hB⟩ := (hfin.image M).bddAbove
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨U, hu, hxU⟩ := mem_sUnion.mp (hcov hx)
  exact (hM U hu x ⟨hx, hxU⟩).trans (hB ⟨U, hu, rfl⟩)

abbrev LocalBoundsByFiniteOpenCover := @p273_l11

private theorem reciprocalAtMissingPoint {E : Set ℝ} {z : ℝ}
    (hz : z ∈ closure E) (hn : z ∉ E) :
    LocallyBoundedOn (fun t => 1 / (t - z)) E ∧
      ¬ GloballyBoundedOn (fun t => 1 / (t - z)) E := by
  have hpos : ∀ x ∈ E, 0 < |x - z| := by
    intro x hx
    exact abs_pos.mpr (sub_ne_zero.mpr (fun he => hn (he ▸ hx)))
  constructor
  · intro x hx
    have hδ := half_pos (hpos x hx)
    refine ⟨_, hδ, 1 / (|x - z| / 2), ?_⟩
    rintro t ⟨_, hl, hr⟩
    rw [abs_one_div]
    apply one_div_le_one_div_of_le hδ
    have hnear : |x - t| < |x - z| / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith [abs_sub_le x t z]
  · rintro ⟨M, hM⟩
    have hB : 0 < |M| + 1 := by positivity
    obtain ⟨x, hx, hd⟩ := Real.mem_closure_iff.mp hz _ (one_div_pos.mpr hB)
    have hlt := (lt_one_div hB (hpos x hx)).mpr hd
    have hle := hM x hx
    rw [abs_one_div] at hle
    linarith [le_abs_self M]

theorem p273_l29 :
    LocallyBoundedOn (fun t => 1 / t) (Ioc (0 : ℝ) 1) ∧
      ¬ GloballyBoundedOn (fun t => 1 / t) (Ioc (0 : ℝ) 1) ∧
      ¬ HeineBorelProperty (Ioc (0 : ℝ) 1) := by
  have hz : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have h := reciprocalAtMissingPoint hz left_notMem_Ioc
  simp only [sub_zero] at h
  exact ⟨h.1, h.2, fun hb => h.2 (p273_l11 ((theorem_4_33 _).mp hb).1
    ((theorem_4_33 _).mp hb).2 h.1)⟩

abbrev ReciprocalLocallyButNotGloballyBounded := p273_l29

theorem exercise_4_5_15_a {E : Set ℝ} (hb : ¬ Bornology.IsBounded E) :
    ∃ f : ℝ → ℝ, LocallyBoundedOn f E ∧ ¬ GloballyBoundedOn f E := by
  refine ⟨fun t => t, ?_, ?_⟩
  · intro x _
    refine ⟨1, zero_lt_one, |x| + 1, ?_⟩
    rintro t ⟨_, hl, hr⟩
    exact abs_le.mpr ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
  · rintro ⟨M, hM⟩
    exact hb ((Metric.isBounded_Icc (-M) M).subset (fun x hx => abs_le.mp (hM x hx)))

abbrev IdentityWitnessOnUnboundedSet := @exercise_4_5_15_a

theorem exercise_4_5_15_b {E : Set ℝ} (hc : ¬ IsClosed E) :
    ∃ f : ℝ → ℝ, LocallyBoundedOn f E ∧ ¬ GloballyBoundedOn f E := by
  obtain ⟨z, hz, hn⟩ := Set.not_subset.mp (mt isClosed_of_closure_subset hc)
  exact ⟨_, reciprocalAtMissingPoint hz hn⟩

abbrev ReciprocalWitnessOnNonclosedSet := @exercise_4_5_15_b

theorem exercise_4_5_15 {E : Set ℝ}
    (h : ∀ f : ℝ → ℝ, LocallyBoundedOn f E → GloballyBoundedOn f E) : IsCompact E := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · by_contra hc
    obtain ⟨f, hf, hn⟩ := exercise_4_5_15_b hc
    exact hn (h f hf)
  · by_contra hb
    obtain ⟨f, hf, hn⟩ := exercise_4_5_15_a hb
    exact hn (h f hf)

abbrev GlobalBoundsForceCompactness := @exercise_4_5_15

theorem p274_l21 (E : Set ℝ) :
    IsCompact E ↔ ∀ f : ℝ → ℝ, LocallyBoundedOn f E → GloballyBoundedOn f E := by
  exact ⟨fun hk _ hf => p273_l11 hk.isClosed hk.isBounded hf, exercise_4_5_15⟩

abbrev CompactExactlyWhenLocalBoundsGlobalize := p274_l21

abbrev p277_l15 (f : ℝ → ℝ) (a b : ℝ) :=
  {x ∈ Ioc a b | GloballyBoundedOn f (Icc a x)}

abbrev BoundedPrefixEndpoints := p277_l15

variable {a b z : ℝ} {f : ℝ → ℝ}

theorem exercise_4_5_21_a (hab : a < b) (hf : LocallyBoundedOn f (Icc a b)) :
    (BoundedPrefixEndpoints f a b).Nonempty := by
  obtain ⟨δ, hδ, M, hM⟩ := hf a (left_mem_Icc.mpr hab.le)
  obtain ⟨x, hax, hx⟩ := exists_between (lt_min hab (lt_add_of_pos_right a hδ))
  obtain ⟨hxb, hxr⟩ := lt_min_iff.mp hx
  refine ⟨x, ⟨hax, hxb.le⟩, M, ?_⟩
  rintro t ⟨hat, htx⟩
  exact hM t ⟨⟨hat, htx.trans hxb.le⟩, (sub_lt_self a hδ).trans_le hat, htx.trans_lt hxr⟩

abbrev BoundedPrefixExists := @exercise_4_5_21_a

theorem exercise_4_5_21_b (hab : a < b) (hf : LocallyBoundedOn f (Icc a b))
    (hz : IsLUB (BoundedPrefixEndpoints f a b) z) : a < z ∧ z ≤ b := by
  obtain ⟨x, hx⟩ := exercise_4_5_21_a hab hf
  exact ⟨hx.1.1.trans_le (hz.1 hx), hz.2 (fun _ hy => hy.1.2)⟩

abbrev BoundedPrefixSupremumInInterval := @exercise_4_5_21_b

private theorem joinPrefix {x y δ M : ℝ} (hx : x ∈ BoundedPrefixEndpoints f a b)
    (hy : y ∈ Ioc a b) (hl : z - δ < x) (hr : y < z + δ)
    (hM : ∀ t ∈ Icc a b ∩ Ioo (z - δ) (z + δ), |f t| ≤ M) :
    y ∈ BoundedPrefixEndpoints f a b := by
  obtain ⟨N, hN⟩ := hx.2
  refine ⟨hy, max N M, ?_⟩
  rintro t ⟨hat, hty⟩
  rcases le_or_gt t x with ht | ht
  · exact (hN t ⟨hat, ht⟩).trans (le_max_left _ _)
  · exact (hM t ⟨⟨hat, hty.trans hy.2⟩, hl.trans ht, hty.trans_lt hr⟩).trans (le_max_right _ _)

theorem exercise_4_5_21_c (hab : a < b) (hf : LocallyBoundedOn f (Icc a b))
    (hz : IsLUB (BoundedPrefixEndpoints f a b) z) : z ∈ BoundedPrefixEndpoints f a b := by
  have h := exercise_4_5_21_b hab hf hz
  obtain ⟨δ, hδ, M, hM⟩ := hf z ⟨h.1.le, h.2⟩
  obtain ⟨x, hx, hl, _⟩ := hz.exists_between (sub_lt_self z hδ)
  exact joinPrefix hx h hl (lt_add_of_pos_right z hδ) hM

abbrev BoundedPrefixReachesSupremum := @exercise_4_5_21_c

theorem exercise_4_5_21_d (hab : a < b) (hf : LocallyBoundedOn f (Icc a b))
    (hz : IsLUB (BoundedPrefixEndpoints f a b) z) : z = b := by
  have h := exercise_4_5_21_c hab hf hz
  apply h.1.2.eq_of_not_lt
  intro hzb
  obtain ⟨δ, hδ, M, hM⟩ := hf z ⟨h.1.1.le, h.1.2⟩
  obtain ⟨y, hzy, hy⟩ := exists_between (lt_min hzb (lt_add_of_pos_right z hδ))
  obtain ⟨hyb, hyr⟩ := lt_min_iff.mp hy
  have hmem := joinPrefix h (show y ∈ Ioc a b from ⟨h.1.1.trans hzy, hyb.le⟩)
    (sub_lt_self z hδ) hyr hM
  exact hzy.not_ge (hz.1 hmem)

abbrev BoundedPrefixSupremumIsRightEndpoint := @exercise_4_5_21_d

theorem exercise_4_5_21 (hab : a < b) (hf : LocallyBoundedOn f (Icc a b)) :
    GloballyBoundedOn f (Icc a b) := by
  have hb : BddAbove (BoundedPrefixEndpoints f a b) := ⟨b, fun _ hx => hx.1.2⟩
  have hz := isLUB_csSup (exercise_4_5_21_a hab hf) hb
  have h := exercise_4_5_21_c hab hf hz
  rw [exercise_4_5_21_d hab hf hz] at h
  exact h.2

abbrev LocalBoundsBySupremumOfPrefixes := @exercise_4_5_21

/-- For the set version of the sample theorem, extend by zero off `E`.
Closedness makes the extension locally bounded at the extra points. -/
theorem exercise_4_5_21_set {E : Set ℝ} (hc : IsClosed E) (hb : Bornology.IsBounded E)
    (hf : LocallyBoundedOn f E) : GloballyBoundedOn f E := by
  classical
  obtain ⟨l, hl⟩ := hb.bddBelow
  obtain ⟨u, hu⟩ := hb.bddAbove
  let g := fun t => if t ∈ E then f t else 0
  have hg : LocallyBoundedOn g (Icc l (max l u + 1)) := by
    intro x _
    by_cases hx : x ∈ E
    · obtain ⟨δ, hδ, M, hM⟩ := hf x hx
      refine ⟨δ, hδ, max M 0, fun t ht => ?_⟩
      by_cases htE : t ∈ E
      · simpa only [g, if_pos htE] using (hM t ⟨htE, ht.2⟩).trans (le_max_left M 0)
      · simpa only [g, if_neg htE, abs_zero] using le_max_right M 0
    · have hx' : x ∈ interior Eᶜ := by rw [hc.isOpen_compl.interior_eq]; exact hx
      obtain ⟨δ, hδ, h⟩ := (definition_4_1 _ _).mp hx'
      refine ⟨δ, hδ, 0, fun t ht => ?_⟩
      have hne : t ∉ E := h ht.2
      simp [g, hne]
  have hlt : l < max l u + 1 := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨M, hM⟩ := exercise_4_5_21 hlt hg
  refine ⟨M, fun t ht => ?_⟩
  have htu : t ≤ max l u + 1 := by linarith [hu ht, le_max_right l u]
  simpa only [g, if_pos ht] using hM t ⟨hl ht, htu⟩

abbrev ClosedSetLocalBoundsBySupremum := @exercise_4_5_21_set

end

end Bruckner.ElementaryRealAnalysis.Chapter04
