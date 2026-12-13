import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Bruckner.ElementaryRealAnalysis.Chapter05.UniformExercisesUnions
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-! §5.6. Open-cover arguments, the failed compactness converse and
the direct subsequence proof of boundedness. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Chapter04 Filter Set
open scoped Topology

variable {a b ε : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

/-- Halve each local radius before selecting the subcover. The original
radius then leaves room for a second point near the first. -/
theorem note_5_6_13 (hE : HeineBorelProperty E) (hf : ContinuousOn f E) (hε : 0 < ε) :
    ∃ D : Set (Set ℝ), D.Finite ∧ E ⊆ ⋃₀ D ∧
      ∀ U ∈ D, ∃ z ∈ E, ∃ r : ℝ, 0 < r ∧ U = Ioo (z - r) (z + r) ∧
        ∀ t ∈ E, |t - z| < r + r → |f t - f z| < ε := by
  let C := {U : Set ℝ | ∃ z ∈ E, ∃ r : ℝ, 0 < r ∧ U = Ioo (z - r) (z + r) ∧
    ∀ t ∈ E, |t - z| < r + r → |f t - f z| < ε}
  have hC : OpenIntervalCover E C := by
    constructor
    · rintro _ ⟨z, _, r, hr, rfl, _⟩
      exact ⟨isOpen_Ioo, ordConnected_Ioo, z, sub_lt_self z hr, lt_add_of_pos_right z hr⟩
    intro z hz
    obtain ⟨δ, hδ, h⟩ := (p343_l16 _ _).mp hf z hz ε hε
    have hr := half_pos hδ
    refine mem_sUnion.mpr ⟨Ioo (z - δ / 2) (z + δ / 2), ⟨z, hz, δ / 2, hr, rfl, ?_⟩,
      sub_lt_self z hr, lt_add_of_pos_right z hr⟩
    rwa [add_halves]
  obtain ⟨D, hsub, hfin, hcover⟩ := hE C hC
  exact ⟨D, hfin, hcover, fun _ hU => hsub hU⟩

abbrev FiniteSubcoverOfHalfRadiusIntervals := @note_5_6_13

theorem exercise_5_6_13 (hf : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) := by
  apply (definition_5_46 _ _).mpr
  intro ε hε
  rcases (Icc a b).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · exact ⟨1, zero_lt_one, by simp [he]⟩
  have hE := (theorem_4_33 _).mpr ⟨isClosed_Icc, Metric.isBounded_Icc a b⟩
  obtain ⟨D, hfin, hcover, h⟩ := note_5_6_13 hE hf (half_pos hε)
  choose! z hz r hr hU hctrl using h
  obtain ⟨U, huD, _⟩ := mem_sUnion.mp (hcover hu)
  obtain ⟨V, hvD, hmin⟩ := Set.exists_min_image D r hfin ⟨U, huD⟩
  refine ⟨r V, hr V hvD, ?_⟩
  intro s hs t ht hd
  obtain ⟨W, hwD, hsw⟩ := mem_sUnion.mp (hcover hs)
  rw [hU W hwD] at hsw
  have hs' : |s - z W| < r W := abs_lt.mpr ⟨by linarith [hsw.1], by linarith [hsw.2]⟩
  have ht' : |t - z W| < r W + r W := by
    rw [abs_sub_comm] at hd
    exact (abs_sub_le t s (z W)).trans_lt (add_lt_add (hd.trans_le (hmin W hwD)) hs')
  have h₁ := hctrl W hwD s hs (hs'.trans (lt_add_of_pos_right _ (hr W hwD)))
  have h₂ := hctrl W hwD t ht ht'
  rw [abs_sub_comm (f t)] at h₂
  linarith [abs_sub_le (f s) (f (z W)) (f t)]

abbrev ClosedIntervalUniformContinuityByHeineBorel := @exercise_5_6_13

theorem exercise_5_6_14_forward (hE : IsCompact E) (hf : ContinuousOn f E) :
    UniformContinuousOn f E :=
  hE.uniformContinuousOn_of_continuous hf

abbrev CompactDomainForcesUniformContinuity := @exercise_5_6_14_forward

/-- The counting points are not compact, yet the single radius one
works for every map and every positive error. -/
theorem exercise_5_6_14_counterexample :
    (∀ f : ℝ → ℝ, ContinuousOn f CountingPoints → UniformContinuousOn f CountingPoints) ∧
      ¬ IsCompact CountingPoints := by
  refine ⟨?_, fun hk => example_4_31.2.2 ((p274_l10 _).2.2.mp hk)⟩
  intro f _
  apply (note_5_6_5_unbounded.2.2 f).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, Nat.cast_succ n⟩

abbrev CountingPointsRefuteUniformContinuityConverse := exercise_5_6_14_counterexample

/-- With boundedness imposed, any missing closure point would make
its reciprocal-distance function continuous but unbounded. -/
theorem exercise_5_6_14_corrected (hb : Bornology.IsBounded E) :
    IsCompact E ↔ ∀ f : ℝ → ℝ, ContinuousOn f E → UniformContinuousOn f E := by
  refine ⟨fun hk _ hf => exercise_5_6_14_forward hk hf, ?_⟩
  intro h
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_of_closure_subset ?_, hb⟩
  intro z hz
  by_contra hn
  have hne (x : ℝ) (hx : x ∈ E) : x - z ≠ 0 :=
    sub_ne_zero.mpr (fun he => hn (he ▸ hx))
  have hc : ContinuousOn (fun x : ℝ => 1 / (x - z)) E :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne
  obtain ⟨M, hM⟩ := theorem_5_47 hb (h _ hc)
  have hp : 0 < |M| + 1 := by positivity
  obtain ⟨x, hx, hd⟩ := Real.mem_closure_iff.mp hz _ (one_div_pos.mpr hp)
  have hlarge := (lt_one_div hp (abs_pos.mpr (hne x hx))).mpr hd
  have hle : |1 / (x - z)| ≤ M := hM x hx
  rw [abs_one_div] at hle
  linarith [le_abs_self M]

abbrev BoundedDomainCompactIffContinuousMapsUniform := @exercise_5_6_14_corrected

theorem note_5_6_16 (h : ¬ GloballyBoundedOn f (Icc a b)) :
    ∃ (x : ℕ → ℝ) (z : ℝ) (φ : ℕ → ℕ), (∀ n, x n ∈ Icc a b ∧
      (n : ℝ) + 1 < |f (x n)|) ∧ z ∈ Icc a b ∧ StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) := by
  obtain ⟨x, hx⟩ := p264_l27 h
  have hs := (theorem_4_21 _).mp ⟨isClosed_Icc, Metric.isBounded_Icc a b⟩
  obtain ⟨z, hz, φ, hφ, ht⟩ := @hs x (fun n => (hx n).1)
  exact ⟨x, z, φ, hx, hz, hφ, ht⟩

abbrev LargeValuesAlongConvergentArgumentSubsequence := @note_5_6_16

theorem exercise_5_6_16 (hf : ContinuousOn f (Icc a b)) : GloballyBoundedOn f (Icc a b) := by
  by_contra h
  obtain ⟨x, z, φ, hx, hz, hφ, ht⟩ := note_5_6_16 h
  have hlim : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f z)) :=
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun k => (hx (φ k)).1⟩)
  have hnear : ∀ᶠ k in atTop, |f (x (φ k))| < |f z| + 1 :=
    hlim.abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  have hlarge : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨k, hk, hk'⟩ := (hnear.and (hlarge.eventually_gt_atTop |f z|)).exists
  linarith [(hx (φ k)).2]

abbrev ClosedIntervalBoundByBolzanoWeierstrass := @exercise_5_6_16

theorem note_5_6_17 (hf : ContinuousOn f (Icc a b)) :
    ∃ D : Set (Set ℝ), D.Finite ∧ Icc a b ⊆ ⋃₀ D ∧
      ∀ U ∈ D, IsOpen U ∧ U.OrdConnected ∧
        ∃ z ∈ Icc a b ∩ U, ∀ t ∈ Icc a b ∩ U, |f t - f z| < 1 := by
  have hE := (theorem_4_33 _).mpr ⟨isClosed_Icc, Metric.isBounded_Icc a b⟩
  obtain ⟨D, hfin, hcover, h⟩ := note_5_6_13 hE hf zero_lt_one
  refine ⟨D, hfin, hcover, fun U hU => ?_⟩
  obtain ⟨z, hz, r, hr, rfl, hctrl⟩ := h U hU
  refine ⟨isOpen_Ioo, ordConnected_Ioo, z,
    ⟨hz, sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩, ?_⟩
  rintro t ⟨ht, hl, hr'⟩
  exact hctrl t ht (abs_lt.mpr ⟨by linarith, by linarith⟩)

abbrev FiniteOpenIntervalCoverWithUnitError := @note_5_6_17

theorem exercise_5_6_17 (hf : ContinuousOn f (Icc a b)) : GloballyBoundedOn f (Icc a b) := by
  obtain ⟨D, hfin, hcover, h⟩ := note_5_6_17 hf
  have hlocal : ∀ U ∈ D, ∃ z ∈ Icc a b ∩ U, ∀ t ∈ Icc a b ∩ U, |f t - f z| < 1 :=
    fun U hU => (h U hU).2.2
  choose! z hz hctrl using hlocal
  obtain ⟨M, hM⟩ := (hfin.image (fun U => |f (z U)| + 1)).bddAbove
  refine ⟨M, fun t ht => ?_⟩
  obtain ⟨U, hU, htU⟩ := mem_sUnion.mp (hcover ht)
  obtain ⟨hl, hr⟩ := abs_lt.mp (hctrl U hU t ⟨ht, htU⟩)
  have hle : |f t| ≤ |f (z U)| + 1 :=
    abs_le.mpr ⟨by linarith [neg_le_abs (f (z U))], by linarith [le_abs_self (f (z U))]⟩
  exact hle.trans (hM ⟨U, hU, rfl⟩)

abbrev ClosedIntervalBoundByHeineBorel := @exercise_5_6_17

end Bruckner.ElementaryRealAnalysis.Chapter05
