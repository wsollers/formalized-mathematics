import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore

/-! §5.6, Notes 118–119 and 127. A partition point between two close
arguments can be used as a bridge only when it belongs to the domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Chapter04 Set

variable {K : Set ℝ} {a b ε δ : ℝ} {f : ℝ → ℝ} {n : ℕ} {x : ℕ → ℝ}

theorem p368_l06 (hc : IsClosed K) (hf : ContinuousOn f K) (hab : a < b) (hε : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧
      ∀ i < n, ∀ s ∈ K ∩ Icc (x i) (x (i + 1)), ∀ t ∈ K ∩ Icc (x i) (x (i + 1)),
        |f s - f t| < ε / 2 := by
  let C := {J : Set ℝ | (∃ c d : ℝ, c < d ∧ J = Icc c d) ∧ J ⊆ Icc a b ∧
    ∀ s ∈ K ∩ J, ∀ t ∈ K ∩ J, |f s - f t| < ε / 2}
  have hC : CousinCover C a b := by
    refine ⟨fun _ h => ⟨h.1, h.2.1⟩, ?_⟩
    intro z _
    have hlocal : ∃ r : ℝ, 0 < r ∧ ∀ s ∈ K, |s - z| < r → |f s - f z| < ε / 4 := by
      by_cases hz : z ∈ K
      · exact (p343_l16 _ _).mp hf z hz _ (by positivity)
      obtain ⟨r, hr, hdis⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
      refine ⟨r, hr, fun s hs hd => ?_⟩
      have hball : s ∈ Metric.ball z r := by rwa [Metric.mem_ball, Real.dist_eq]
      exact (hdis hball hs).elim
    obtain ⟨r, hr, h⟩ := hlocal
    refine ⟨r, hr, ?_⟩
    rintro c d hcd hsub ⟨hcz, hzd⟩ hlen
    refine ⟨⟨c, d, hcd, rfl⟩, hsub, ?_⟩
    rintro s ⟨hs, hcs, hsd⟩ t ⟨ht, hct, htd⟩
    have hs' := h s hs (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have ht' := h t ht (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [abs_sub_comm (f t)] at ht'
    linarith [abs_sub_le (f s) (f z) (f t)]
  obtain ⟨m, y, hp, hmem⟩ := lemma_4_26 hab hC
  exact ⟨m, y, hp, fun i hi => (hmem i hi).2.2⟩

abbrev CousinPartitionWithSmallRelativeOscillation := @p368_l06

theorem p368_l27 (hp : IntervalPartition a b n x) :
    ∃ δ : ℝ, 0 < δ ∧ IsLeast ((fun i => x (i + 1) - x i) '' Iio n) δ := by
  obtain ⟨j, hj, hmin⟩ := (Finset.range n).exists_min_image
    (fun i => x (i + 1) - x i) ⟨0, Finset.mem_range.mpr hp.1⟩
  have hj' := Finset.mem_range.mp hj
  refine ⟨_, sub_pos.mpr (hp.2.2.2 j hj'), ⟨j, hj', rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact hmin i (Finset.mem_range.mpr hi)

abbrev ShortestPartitionPieceIsPositive := @p368_l27

theorem p369_l03 (hp : IntervalPartition a b n x) (hsub : K ⊆ Icc a b)
    (hsmall : ∀ i < n, ∀ s ∈ K ∩ Icc (x i) (x (i + 1)),
      ∀ t ∈ K ∩ Icc (x i) (x (i + 1)), |f s - f t| < ε / 2)
    (hε : 0 < ε) (hmin : ∀ i < n, δ ≤ x (i + 1) - x i)
    (hbridge : ∀ i < n, ∀ s ∈ K, |s - x (i + 1)| < δ → x (i + 1) ∈ K)
    {s t : ℝ} (hs : s ∈ K) (ht : t ∈ K) (hst : s ≤ t) (hd : t - s < δ) :
    |f s - f t| < ε := by
  have hmem := hsub hs
  rw [(p268_l06 hp).1] at hmem
  obtain ⟨i, hi, hl, hr⟩ := mem_iUnion₂.mp hmem
  rcases le_or_gt t (x (i + 1)) with ht' | ht'
  · exact (hsmall i hi s ⟨hs, hl, hr⟩ t ⟨ht, hl.trans hst, ht'⟩).trans (half_lt_self hε)
  have hi' : i + 1 < n := by
    apply lt_of_le_of_ne (Nat.succ_le_of_lt hi)
    intro heq
    change i + 1 = n at heq
    rw [heq, hp.2.2.1] at ht'
    exact ht'.not_ge (hsub ht).2
  have hmid := hbridge i hi s hs (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hright : t ≤ x (i + 1 + 1) := by linarith [hmin (i + 1) hi']
  have h₁ := hsmall i hi s ⟨hs, hl, hr⟩ _ ⟨hmid, (hp.2.2.2 i hi).le, le_rfl⟩
  have h₂ := hsmall (i + 1) hi' _ ⟨hmid, le_rfl, (hp.2.2.2 (i + 1) hi').le⟩
    t ⟨ht, ht'.le, hright⟩
  linarith [abs_sub_le (f s) (f (x (i + 1))) (f t)]

abbrev CloseArgumentsInSameOrAdjacentPartitionPieces := @p369_l03

private theorem partitionPairs (hp : IntervalPartition a b n x) (hsub : K ⊆ Icc a b)
    (hsmall : ∀ i < n, ∀ s ∈ K ∩ Icc (x i) (x (i + 1)),
      ∀ t ∈ K ∩ Icc (x i) (x (i + 1)), |f s - f t| < ε / 2)
    (hε : 0 < ε) (hmin : ∀ i < n, δ ≤ x (i + 1) - x i)
    (hbridge : ∀ i < n, ∀ s ∈ K, |s - x (i + 1)| < δ → x (i + 1) ∈ K) :
    ∀ s ∈ K, ∀ t ∈ K, |s - t| < δ → |f s - f t| < ε := by
  intro s hs t ht hd
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm] at hd
    exact p369_l03 hp hsub hsmall hε hmin hbridge hs ht hst ((le_abs_self _).trans_lt hd)
  rw [abs_sub_comm]
  exact p369_l03 hp hsub hsmall hε hmin hbridge ht hs hts ((le_abs_self _).trans_lt hd)

private theorem collapsedHull (hsub : K ⊆ Icc a b) (hba : b ≤ a) :
    UniformContinuousOn f K := by
  apply (definition_5_46 _ _).mpr
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro s hs t ht _
  have he : s = t := le_antisymm ((hsub hs).2.trans (hba.trans (hsub ht).1))
    ((hsub ht).2.trans (hba.trans (hsub hs).1))
  simpa only [he, sub_self, abs_zero] using hε

theorem note_5_6_2 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → ℝ) (δ : ℝ), IntervalPartition a b n x ∧ 0 < δ ∧
      IsLeast ((fun i => x (i + 1) - x i) '' Iio n) δ ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| < δ → |f s - f t| < ε := by
  obtain ⟨n, x, hp, hsmall⟩ := p368_l06 isClosed_Icc hf hab hε
  obtain ⟨δ, hδ, hmin⟩ := p368_l27 hp
  refine ⟨n, x, δ, hp, hδ, hmin, partitionPairs hp (Subset.refl _) hsmall hε
    (fun i hi => hmin.2 ⟨i, hi, rfl⟩) ?_⟩
  intro i hi _ _ _
  rw [(p268_l06 hp).1]
  exact mem_iUnion₂.mpr ⟨i, hi, (hp.2.2.2 i hi).le, le_rfl⟩

abbrev ShortestPieceWorksOnTheWholeInterval := @note_5_6_2

theorem exercise_5_6_2 (hf : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  · apply (definition_5_46 _ _).mpr
    intro ε hε
    obtain ⟨_, _, δ, _, hδ, _, h⟩ := note_5_6_2 hab hf hε
    exact ⟨δ, hδ, h⟩
  exact collapsedHull (Subset.refl _) hba

abbrev ClosedIntervalUniformContinuityByCousin := @exercise_5_6_2

/-- At a missing partition point shorten the corresponding length by a
radius of the open complement. No sufficiently close pair can straddle it. -/
theorem note_5_6_1 (hK : IsCompact K) (hf : ContinuousOn f K) : UniformContinuousOn f K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact collapsedHull (empty_subset (Icc (0 : ℝ) 0)) le_rfl
  have hsub : K ⊆ Icc (sInf K) (sSup K) :=
    fun _ hs => ⟨csInf_le hK.isBounded.bddBelow hs, le_csSup hK.isBounded.bddAbove hs⟩
  rcases lt_or_ge (sInf K) (sSup K) with hab | hba
  · apply (definition_5_46 _ _).mpr
    intro ε hε
    obtain ⟨n, x, hp, hsmall⟩ := p368_l06 hK.isClosed hf hab hε
    have hrad (i : ℕ) : ∃ r : ℝ, 0 < r ∧
        ∀ s ∈ K, |s - x (i + 1)| < r → x (i + 1) ∈ K := by
      by_cases hi : x (i + 1) ∈ K
      · exact ⟨1, zero_lt_one, fun _ _ _ => hi⟩
      obtain ⟨r, hr, hdis⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl _ hi
      refine ⟨r, hr, fun s hs hd => ?_⟩
      have hball : s ∈ Metric.ball (x (i + 1)) r := by rwa [Metric.mem_ball, Real.dist_eq]
      exact (hdis hball hs).elim
    choose r hr hgap using hrad
    obtain ⟨δ, hδ, hlen⟩ := p368_l27 hp
    obtain ⟨j, _, hj⟩ := (Finset.range n).exists_min_image r ⟨0, Finset.mem_range.mpr hp.1⟩
    refine ⟨min δ (r j), lt_min hδ (hr j), partitionPairs hp hsub hsmall hε ?_ ?_⟩
    · exact fun i hi => (min_le_left _ _).trans (hlen.2 ⟨i, hi, rfl⟩)
    · intro i hi s hs hd
      exact hgap i s hs (((lt_min_iff.mp hd).2).trans_le (hj i (Finset.mem_range.mpr hi)))
  exact collapsedHull hsub hba

abbrev CompactUniformContinuityByCousinOnHull := @note_5_6_1

theorem note_5_6_15 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧
      ∀ i < n, GloballyBoundedOn f (Icc (x i) (x (i + 1))) := by
  have hl : LocallyBoundedOn f (Icc a b) := by
    intro z hz
    obtain ⟨r, hr, h⟩ := (p343_l16 _ _).mp hf z hz 1 zero_lt_one
    refine ⟨r, hr, |f z| + 1, ?_⟩
    rintro t ⟨ht, hlt, hrt⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (h t ht (abs_lt.mpr ⟨by linarith, by linarith⟩))
    exact abs_le.mpr ⟨by linarith [neg_le_abs (f z)], by linarith [le_abs_self (f z)]⟩
  obtain ⟨n, x, hp, hmem⟩ := p269_l25 isClosed_Icc hl hab
  refine ⟨n, x, hp, fun i hi => ?_⟩
  have hb := (hmem i hi).2.2
  rwa [inter_eq_self_of_subset_right (hmem i hi).2.1] at hb

abbrev CousinPartitionIntoIntervalsOfBoundedness := @note_5_6_15

theorem exercise_5_6_15 (hf : ContinuousOn f (Icc a b)) : GloballyBoundedOn f (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  · obtain ⟨n, x, hp, h⟩ := note_5_6_15 hab hf
    have hb := p269_l26 (f := f) (E := Icc a b) (n := n) (I := fun i => Icc (x i) (x (i + 1)))
      (fun i hi => by
        obtain ⟨M, hM⟩ := h i hi
        exact ⟨M, fun t ht => hM t ht.2⟩)
    rwa [← (p268_l06 hp).1, inter_self] at hb
  refine ⟨|f a|, fun t ht => ?_⟩
  exact le_of_eq (congrArg (fun s => |f s|) (le_antisymm (ht.2.trans hba) ht.1))

abbrev ClosedIntervalBoundByCousin := @exercise_5_6_15

end Bruckner.ElementaryRealAnalysis.Chapter05
