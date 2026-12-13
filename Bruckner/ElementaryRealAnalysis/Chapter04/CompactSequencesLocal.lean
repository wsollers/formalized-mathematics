import Bruckner.ElementaryRealAnalysis.Chapter04.CompactSequences

/-! Exercises 4.5.9–10. The first local comparison is anchored at the
specified point; it does not assume monotonicity on a neighborhood. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

noncomputable section

abbrev p275_l27 (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo (z - δ) z, ∀ y ∈ Ioo z (z + δ), f x < f z ∧ f z < f y

abbrev LocallyIncreasingAt := p275_l27

theorem note_4_5_9 {f : ℝ → ℝ} {z : ℝ} (h : LocallyIncreasingAt f z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c d : ℝ, c < d → z ∈ Icc c d → d - c < δ → f c < f d := by
  obtain ⟨δ, hδ, hf⟩ := h
  refine ⟨δ, hδ, ?_⟩
  rintro c d hcd ⟨hcz, hzd⟩ hlen
  rcases hcz.eq_or_lt with heq | hl
  · subst c
    exact (hf (z - δ / 2) ⟨by linarith, by linarith⟩ d ⟨hcd, by linarith⟩).2
  rcases hzd.eq_or_lt with heq | hr
  · subst d
    exact (hf c ⟨by linarith, hl⟩ (z + δ / 2) ⟨by linarith, by linarith⟩).1
  obtain ⟨hleft, hright⟩ := hf c ⟨by linarith, hl⟩ d ⟨hr, by linarith⟩
  exact hleft.trans hright

abbrev ShortIntervalsThroughPointHaveIncreasingEndpoints := @note_4_5_9

theorem exercise_4_5_9 {f : ℝ → ℝ} (hf : ∀ z, LocallyIncreasingAt f z) : StrictMono f := by
  intro x y hxy
  by_contra hbad
  let P := fun c d : ℝ => c < d ∧ ¬ f c < f d
  have hsplit (c d : ℝ) (_ : c ≤ d) (h : P c d) :
      P c ((c + d) / 2) ∨ P ((c + d) / 2) d := by
    by_cases hl : f c < f ((c + d) / 2)
    · exact Or.inr ⟨by linarith [h.1], fun hr => h.2 (hl.trans hr)⟩
    · exact Or.inl ⟨by linarith [h.1], hl⟩
  obtain ⟨u, v, _, _, hd, hp⟩ := p267_l13 (P := P) hxy.le ⟨hxy, hbad⟩ hsplit
  have ht : Tendsto (fun n => v n - u n) atTop (𝓝 0) := by
    simp only [(fun n => (hp n).2)]
    exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).const_div_atTop _
  have hne (n : ℕ) : ((Set.univ : Set ℝ) ∩ Icc (u n) (v n)).Nonempty :=
    ⟨u n, mem_univ _, le_rfl, (hp n).1.1.le⟩
  obtain ⟨z, hz⟩ := p267_l21 (u := u) (v := v) isClosed_univ hd hne ht
  have hz' : z ∈ ⋂ n, (Set.univ : Set ℝ) ∩ Icc (u n) (v n) := by
    rw [hz]
    exact mem_singleton z
  obtain ⟨δ, hδ, hsmall⟩ := note_4_5_9 (hf z)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact (hp n).1.2 (hsmall _ _ (hp n).1.1 (mem_iInter.mp hz' n).2 hn)

abbrev PointwiseLocalIncreaseImpliesStrictIncrease := @exercise_4_5_9

abbrev p275_l34 (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∀ e ∈ E, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ E ∩ Ioo (e - ε) (e + ε), ε < f x

abbrev PositiveLowerBoundWithMatchingRadius := p275_l34

theorem exercise_4_5_10 {E : Set ℝ} {f : ℝ → ℝ} (hE : IsCompact E)
    (hf : PositiveLowerBoundWithMatchingRadius f E) :
    ∃ c : ℝ, 0 < c ∧ ∀ e ∈ E, c < f e := by
  by_contra! h
  have hsmall (n : ℕ) : ∃ e ∈ E, f e ≤ 1 / ((n : ℝ) + 1) :=
    h _ (by positivity)
  choose u hu hle using hsmall
  obtain ⟨z, hz, φ, hφ, ht⟩ := hE.isSeqCompact hu
  obtain ⟨ε, hε, hpos⟩ := hf z hz
  have hnear : ∀ᶠ n in atTop, u (φ n) ∈ Ioo (z - ε) (z + ε) :=
    ht.eventually (Ioo_mem_nhds (sub_lt_self z hε) (lt_add_of_pos_right z hε))
  have hzero : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n, hn, hn'⟩ := (hnear.and (hzero.eventually (gt_mem_nhds hε))).exists
  exact (hpos _ ⟨hu (φ n), hn⟩).not_ge ((hle (φ n)).trans hn'.le)

abbrev CompactnessGivesUniformStrictPositiveLowerBound := @exercise_4_5_10

theorem exercise_4_5_10_not_closed :
    let E := Ioo (0 : ℝ) 1
    let f : ℝ → ℝ := fun x => x
    Bornology.IsBounded E ∧ ¬ IsClosed E ∧ PositiveLowerBoundWithMatchingRadius f E ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ e ∈ E, c < f e := by
  intro E f
  refine ⟨Metric.isBounded_Ioo _ _, fun hc => zero_lt_one.not_ge (isClosed_Ioo_iff.mp hc),
    ?_, ?_⟩
  · intro e he
    refine ⟨e / 2, half_pos he.1, fun x hx => ?_⟩
    change e / 2 < x
    linarith [hx.2.1]
  · rintro ⟨c, hc, h⟩
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hc zero_lt_one)
    exact (lt_min_iff.mp hx').1.not_ge (h x ⟨hx, (lt_min_iff.mp hx').2⟩).le

abbrev IdentityOnOpenUnitIntervalHasNoUniformPositiveFloor := exercise_4_5_10_not_closed

theorem exercise_4_5_10_unbounded :
    let E := Ici (0 : ℝ)
    let f : ℝ → ℝ := fun x => 1 / (x + 1)
    IsClosed E ∧ ¬ Bornology.IsBounded E ∧ PositiveLowerBoundWithMatchingRadius f E ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ e ∈ E, c < f e := by
  intro E f
  refine ⟨isClosed_Ici, fun hb => not_bddAbove_Ici 0 hb.bddAbove, ?_, ?_⟩
  · intro e he
    have he' : 0 ≤ e := he
    let ε := min 1 (1 / (e + 2))
    refine ⟨ε, lt_min zero_lt_one (by positivity), fun x hx => ?_⟩
    have hx' : 0 ≤ x := hx.1
    have hε : ε ≤ 1 := min_le_left _ _
    exact lt_of_le_of_lt (min_le_right _ _)
      (one_div_lt_one_div_of_lt (show 0 < x + 1 by positivity)
        (show x + 1 < e + 2 by linarith [hx.2.2]))
  · rintro ⟨c, hc, h⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
    exact hn.not_ge (h n (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)).le

abbrev ReciprocalOnClosedRayHasNoUniformPositiveFloor := exercise_4_5_10_unbounded

end

end Bruckner.ElementaryRealAnalysis.Chapter04
