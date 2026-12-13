import Bruckner.ElementaryRealAnalysis.Chapter04.CompactSequences
import Bruckner.ElementaryRealAnalysis.Chapter04.CousinBounds
import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityInteriorExercises
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

/-! §5.6. Pointwise and uniform radii, the finite partition bound, and the
Bolzano–Weierstrass proof. Sequence position `n` represents term `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Chapter04 Set Filter
open scoped Topology

variable {A I K : Set ℝ} {a b : ℝ} {f : ℝ → ℝ}

theorem p343_l16 (f : ℝ → ℝ) (I : Set ℝ) :
    ContinuousOn f I ↔ ∀ x₀ ∈ I, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ I, |x - x₀| < δ → |f x - f x₀| < ε := by
  rw [Metric.continuousOn_iff]
  simp only [Real.dist_eq]

abbrev PointwiseRadiusDependsOnCenter := p343_l16

theorem definition_5_46 (f : ℝ → ℝ) (A : Set ℝ) :
    UniformContinuousOn f A ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ A, ∀ y ∈ A, |x - y| < δ → |f x - f y| < ε := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [Real.dist_eq]

abbrev UniformContinuityByOneRadius := definition_5_46

theorem p343_l20 (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ I, ∀ x₀ ∈ I, |x - x₀| < δ → |f x - f x₀| < ε) : ContinuousOn f I :=
  ((definition_5_46 _ _).mpr h).continuousOn

abbrev UniformRadiusSufficesForContinuity := @p343_l20

theorem p344_l04 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IsGreatest {δ : ℝ | 0 < δ ∧ ∀ y ∈ Ioo (0 : ℝ) 1,
      |y - x| < δ → |1 / y - 1 / x| < 1} (x ^ 2 / (1 + x)) :=
  (exercise_5_4_10_corrected hx).2

abbrev ReciprocalSharpRadiusOnOpenUnitInterval := @p344_l04

theorem p344_l11 :
    Tendsto (fun x : ℝ => x ^ 2 / (1 + x)) (𝓝[>] 0) (𝓝 0) ∧
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
        |y - x| < δ → |1 / y - 1 / x| < 1 := by
  have hn : ContinuousAt (fun x : ℝ => x ^ 2) 0 := continuousAt_id.pow 2
  have hd : ContinuousAt (fun x : ℝ => 1 + x) 0 := continuousAt_const.add continuousAt_id
  have h : ContinuousAt (fun x : ℝ => x ^ 2 / (1 + x)) 0 := hn.div hd (by simp)
  have ht : Tendsto (fun x : ℝ => x ^ 2 / (1 + x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h.continuousWithinAt (s := Ioi 0)).tendsto
  refine ⟨ht, ?_⟩
  rintro ⟨δ, hδ, hu⟩
  have hI : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    exact eventually_mem_nhdsWithin
  obtain ⟨x, hx, hsmall⟩ := (hI.and (ht.eventually (gt_mem_nhds hδ))).exists
  change x ^ 2 / (1 + x) < δ at hsmall
  exact hsmall.not_ge ((p344_l04 hx).2 ⟨hδ, fun y hy => hu y hy x hx⟩)

abbrev ReciprocalUnitErrorRadiiCollapse := p344_l11

theorem example_5_45 :
    ContinuousOn (fun x : ℝ => 1 / x) (Ioo 0 1) ∧
      ¬ UniformContinuousOn (fun x : ℝ => 1 / x) (Ioo 0 1) := by
  refine ⟨continuousOn_const.div continuousOn_id (fun _ hx => hx.1.ne'), fun hu => ?_⟩
  exact p344_l11.2 ((definition_5_46 _ _).mp hu 1 zero_lt_one)

abbrev ContinuousReciprocalNotUniformOnOpenUnitInterval := example_5_45

theorem p344_l24 (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧
      ∀ i < n, x (i + 1) - x i < δ := by
  let C := {J : Set ℝ | (∃ u v : ℝ, u < v ∧ J = Icc u v) ∧ J ⊆ Icc a b ∧
    ∀ s ∈ J, ∀ t ∈ J, t - s < δ}
  have hC : CousinCover C a b := by
    refine ⟨fun _ h => ⟨h.1, h.2.1⟩, fun _ _ => ⟨δ, hδ, ?_⟩⟩
    intro u v huv hsub _ hlen
    refine ⟨⟨u, v, huv, rfl⟩, hsub, ?_⟩
    intro s hs t ht
    exact (sub_le_sub ht.2 hs.1).trans_lt hlen
  obtain ⟨n, x, hp, hm⟩ := lemma_4_26 hab hC
  refine ⟨n, x, hp, fun i hi => ?_⟩
  have hle := (hp.2.2.2 i hi).le
  exact (hm i hi).2.2 _ (left_mem_Icc.mpr hle) _ (right_mem_Icc.mpr hle)

abbrev PartitionWithPrescribedMeshBound := @p344_l24

theorem p344_l25 {δ : ℝ} (hu : ∀ x ∈ I, ∀ y ∈ I, |x - y| < δ → |f x - f y| < 1)
    (hlen : b - a < δ) :
    BddBelow (f '' (I ∩ Icc a b)) ∧ BddAbove (f '' (I ∩ Icc a b)) := by
  rcases (I ∩ Icc a b).eq_empty_or_nonempty with he | ⟨y, hy, hya, hyb⟩
  · simp [he]
  have hbound : ∀ z ∈ f '' (I ∩ Icc a b), f y - 1 ≤ z ∧ z ≤ f y + 1 := by
    rintro _ ⟨x, ⟨hx, hxa, hxb⟩, rfl⟩
    have hd : |x - y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨hl, hr⟩ := abs_lt.mp (hu x hx y hy hd)
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨f y - 1, fun _ hz => (hbound _ hz).1⟩, ⟨f y + 1, fun _ hz => (hbound _ hz).2⟩⟩

abbrev UnitOscillationBoundsEachClippedPiece := @p344_l25

/-- Only nonempty pieces enter the finite extrema. This also works for
domains with gaps or missing endpoints. -/
theorem p344_l27 {n : ℕ} {J : ℕ → Set ℝ} (hne : I.Nonempty)
    (hcover : I ⊆ ⋃ i < n, J i)
    (hb : ∀ i < n, BddBelow (f '' (I ∩ J i)) ∧ BddAbove (f '' (I ∩ J i))) :
    ∃ i < n, ∃ j < n, (I ∩ J i).Nonempty ∧ (I ∩ J j).Nonempty ∧
      ∀ t ∈ I, sInf (f '' (I ∩ J i)) ≤ f t ∧ f t ≤ sSup (f '' (I ∩ J j)) := by
  classical
  let F := (Finset.range n).filter (fun i => (I ∩ J i).Nonempty)
  have hcell (t : ℝ) (ht : t ∈ I) : ∃ i ∈ F, t ∈ J i := by
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hcover ht)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ⟨t, ht, hti⟩⟩, hti⟩
  obtain ⟨s, hs⟩ := hne
  obtain ⟨k, hk, _⟩ := hcell s hs
  have hF : F.Nonempty := ⟨k, hk⟩
  obtain ⟨i, hi, hmin⟩ := F.exists_min_image (fun l => sInf (f '' (I ∩ J l))) hF
  obtain ⟨j, hj, hmax⟩ := F.exists_max_image (fun l => sSup (f '' (I ∩ J l))) hF
  obtain ⟨hi', hni⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj', hnj⟩ := Finset.mem_filter.mp hj
  refine ⟨i, Finset.mem_range.mp hi', j, Finset.mem_range.mp hj', hni, hnj, ?_⟩
  intro t ht
  obtain ⟨l, hl, htl⟩ := hcell t ht
  have hbl := hb l (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
  have hm : f t ∈ f '' (I ∩ J l) := ⟨t, ⟨ht, htl⟩, rfl⟩
  exact ⟨(hmin l hl).trans (csInf_le hbl.1 hm), (le_csSup hbl.2 hm).trans (hmax l hl)⟩

abbrev ExtremalPieceBoundsEncloseAllValues := @p344_l27

theorem theorem_5_47 (hb : Bornology.IsBounded I) (hf : UniformContinuousOn f I) :
    GloballyBoundedOn f I := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨a, b, hab, hsub⟩ := p269_l20 hb
  obtain ⟨δ, hδ, hu⟩ := (definition_5_46 _ _).mp hf 1 zero_lt_one
  obtain ⟨n, x, hp, hlen⟩ := p344_l24 hab hδ
  let J := fun i => Icc (x i) (x (i + 1))
  have hcover : I ⊆ ⋃ i < n, J i := hsub.trans (p268_l06 hp).1.subset
  obtain ⟨i, _, j, _, _, _, h⟩ := p344_l27 hne hcover
    (fun k hk => p344_l25 hu (hlen k hk))
  let m := sInf (f '' (I ∩ J i))
  let M := sSup (f '' (I ∩ J j))
  refine ⟨max (-m) M, fun t ht => abs_le.mpr ⟨?_, (h t ht).2.trans (le_max_right _ _)⟩⟩
  have hlow : -max (-m) M ≤ m := by
    simpa only [neg_neg] using neg_le_neg (le_max_left (-m) M)
  exact hlow.trans (h t ht).1

abbrev UniformContinuityOnBoundedDomainGivesBound := @theorem_5_47

theorem p345_l04 :
    LocallyBoundedOn (fun t => 1 / t) (Ioo 0 1) ∧
      ¬ ∃ C : Set (Set ℝ), C.Finite ∧ Ioo (0 : ℝ) 1 ⊆ ⋃₀ C ∧
        ∀ J ∈ C, GloballyBoundedOn (fun t => 1 / t) (Ioo 0 1 ∩ J) := by
  refine ⟨example_4_19.1, ?_⟩
  rintro ⟨C, hfin, hcover, h⟩
  have hb : ∀ J ∈ C, ∃ M : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 ∩ J, |1 / t| ≤ M := h
  choose! M hM using hb
  obtain ⟨B, hB⟩ := (hfin.image M).bddAbove
  refine example_4_19.2.1 ⟨B, fun t ht => ?_⟩
  obtain ⟨J, hJ, htJ⟩ := mem_sUnion.mp (hcover ht)
  exact (hM J hJ t ⟨ht, htJ⟩).trans (hB ⟨J, hJ, rfl⟩)

abbrev ReciprocalLocalBoundsAdmitNoFiniteCover := p345_l04

theorem p345_l22 (hf : ¬ UniformContinuousOn f A) :
    ∃ (x y : ℕ → ℝ) (c : ℝ), 0 < c ∧ (∀ n, x n ∈ A) ∧ (∀ n, y n ∈ A) ∧
      Tendsto (fun n => x n - y n) atTop (𝓝 0) ∧ ∀ n, c < |f (x n) - f (y n)| := by
  rw [definition_5_46] at hf
  push Not at hf
  obtain ⟨ε, hε, h⟩ := hf
  have hp (n : ℕ) : ∃ x ∈ A, ∃ y ∈ A,
      |x - y| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |f x - f y| := h _ (by positivity)
  choose x hx y hy hd hsep using hp
  refine ⟨x, y, ε / 2, half_pos hε, hx, hy, ?_,
    fun n => (half_lt_self hε).trans_le (hsep n)⟩
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hl : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [neg_zero] using ht.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl ht
    (fun n => (abs_lt.mp (hd n)).1.le) (fun n => (abs_lt.mp (hd n)).2.le)

abbrev NonuniformityProducesClosePairsWithSeparatedImages := @p345_l22

theorem p345_l26 (hK : IsCompact K) (hf : ContinuousOn f K)
    {x y : ℕ → ℝ} {c : ℝ} (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K)
    (hd : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (hsep : ∀ n, c < |f (x n) - f (y n)|) :
    ∃ z ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) ∧
      Tendsto (y ∘ φ) atTop (𝓝 z) ∧ c ≤ |f z - f z| := by
  have hs := (theorem_4_21 K).mp ⟨hK.isClosed, hK.isBounded⟩
  obtain ⟨z, hz, φ, hφ, htx⟩ := @hs x hx
  have hty : Tendsto (y ∘ φ) atTop (𝓝 z) := by
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
      htx.sub (hd.comp hφ.tendsto_atTop)
  have hfx : Tendsto (fun n => f (x (φ n))) atTop (𝓝 (f z)) :=
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨htx, Eventually.of_forall (fun n => hx (φ n))⟩)
  have hfy : Tendsto (fun n => f (y (φ n))) atTop (𝓝 (f z)) :=
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hty, Eventually.of_forall (fun n => hy (φ n))⟩)
  exact ⟨z, hz, φ, hφ, htx, hty, ge_of_tendsto' (hfx.sub hfy).abs
    (fun n => (hsep (φ n)).le)⟩

abbrev CommonSubsequenceLimitCollapsesImageSeparation := @p345_l26

theorem exercise_5_6_1 (hK : IsCompact K) (hf : ContinuousOn f K) :
    UniformContinuousOn f K := by
  by_contra h
  obtain ⟨x, y, c, hc, hx, hy, hd, hsep⟩ := p345_l22 h
  obtain ⟨z, _, _, _, _, _, hle⟩ := p345_l26 hK hf hx hy hd hsep
  rw [sub_self, abs_zero] at hle
  exact hc.not_ge hle

abbrev CompactUniformContinuityByBolzanoWeierstrass := @exercise_5_6_1

theorem theorem_5_48 (hf : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) :=
  exercise_5_6_1 isCompact_Icc hf

abbrev ClosedIntervalUniformContinuityBySubsequences := @theorem_5_48

theorem theorem_5_49 (hf : ContinuousOn f (Icc a b)) : GloballyBoundedOn f (Icc a b) :=
  theorem_5_47 (Metric.isBounded_Icc a b) (theorem_5_48 hf)

abbrev ClosedIntervalBoundByUniformContinuity := @theorem_5_49

end Bruckner.ElementaryRealAnalysis.Chapter05
