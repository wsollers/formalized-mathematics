import Bruckner.ElementaryRealAnalysis.Chapter05.LimitComposition

/-! §5.4.2. At an interior point the extension off the domain is immaterial.
The deleted limit does not test the value at the center; continuity does. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

theorem p331_l16 {E : Set ℝ} {x : ℝ} (hx : x ∈ interior E) :
    (∃ c : ℝ, 0 < c ∧ Ioo (x - c) (x + c) ⊆ E) ∧
    ∀ f : ℝ → ℝ, ContinuousWithinAt f E x ↔ ContinuousAt f x := by
  exact ⟨(Chapter04.definition_4_1 E x).mp hx,
    fun _ => continuousWithinAt_iff_continuousAt (mem_interior_iff_mem_nhds.mp hx)⟩

abbrev InteriorDomainAllowsOrdinaryContinuity := @p331_l16

abbrev definition_5_29 := p315_l18
abbrev ContinuityAtAnInteriorPoint := definition_5_29

theorem p332_l04 (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' U ⊆ V := by
  rw [continuousAt_def]
  constructor
  · exact fun h V hV => ⟨f ⁻¹' V, h V hV, image_preimage_subset f V⟩
  · intro h V hV
    obtain ⟨U, hU, hUV⟩ := h V hV
    exact mem_of_superset hU (image_subset_iff.mp hUV)

abbrev ContinuityByImagesOfNeighborhoods := p332_l04

theorem p332_l05 (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε := by
  simpa only [Real.dist_eq] using (Metric.continuousAt_iff (f := f) (a := x))

abbrev ContinuityByAbsoluteError := p332_l05

/-- Only a deleted neighborhood is assumed to be in the domain. An arbitrary
extension at a missing point must not count as a value there. -/
theorem p332_l12 {E : Set ℝ} {x : ℝ} (hE : E ∈ 𝓝[≠] x) (f : ℝ → ℝ) :
    ¬ (x ∈ E ∧ ContinuousWithinAt f E x) ↔
      x ∉ E ∨ (¬ ∃ L : ℝ, Tendsto f (𝓝[≠] x) (𝓝 L)) ∨
      (x ∈ E ∧ ∃ L : ℝ, Tendsto f (𝓝[≠] x) (𝓝 L) ∧ f x ≠ L) := by
  have test (hx : x ∈ E) :
      ContinuousWithinAt f E x ↔ Tendsto f (𝓝[≠] x) (𝓝 (f x)) := by
    have h : E ∈ 𝓝 x := by
      simpa only [insert_eq_of_mem hx] using insert_mem_nhds_iff.mpr hE
    exact (continuousWithinAt_iff_continuousAt h).trans (definition_5_29 f x)
  constructor
  · intro h
    by_cases hx : x ∈ E
    · right
      by_cases hl : ∃ L : ℝ, Tendsto f (𝓝[≠] x) (𝓝 L)
      · obtain ⟨L, ht⟩ := hl
        refine Or.inr ⟨hx, L, ht, ?_⟩
        intro he
        exact h ⟨hx, (test hx).mpr (he.symm ▸ ht)⟩
      · exact Or.inl hl
    · exact Or.inl hx
  · rintro h ⟨hx, hc⟩
    have ht := (test hx).mp hc
    rcases h with h | h | ⟨_, L, hl, hne⟩
    · exact h hx
    · exact h ⟨_, ht⟩
    · exact hne (tendsto_nhds_unique ht hl)

abbrev ThreeObstructionsToPointContinuity := @p332_l12

/-- Figure 5.6: the target interval is reversed by reciprocation. -/
theorem p332_l27 {x A B : ℝ} (hx : 0 < x) (hA : 0 < A) (h : 1 / x ∈ Ioo A B) :
    x ∈ Ioo (1 / B) (1 / A) ∧ Ioo (1 / B) (1 / A) ⊆ Ioi 0 ∧
      (fun y : ℝ => 1 / y) '' Ioo (1 / B) (1 / A) ⊆ Ioo A B := by
  have hB := hA.trans (h.1.trans h.2)
  have pos : Ioo (1 / B) (1 / A) ⊆ Ioi 0 :=
    fun _ hy => (one_div_pos.mpr hB).trans hy.1
  refine ⟨⟨(one_div_lt hx hB).mp h.2, (lt_one_div hA hx).mp h.1⟩, pos, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy₀ : 0 < y := pos hy
  exact ⟨(lt_one_div hA hy₀).mpr hy.2, (one_div_lt hy₀ hB).mpr hy.1⟩

abbrev ReciprocalIntervalNeighborhood := @p332_l27

theorem example_5_30 {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun y : ℝ => 1 / y) x := by
  apply (p332_l04 _ _).mpr
  intro V hV
  obtain ⟨A, B, h, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hp : 0 < 1 / x := one_div_pos.mpr hx
  let a := max A ((1 / x) / 2)
  have ha : 0 < a := (half_pos hp).trans_le (le_max_right _ _)
  have hav : 1 / x ∈ Ioo a B := ⟨max_lt h.1 (half_lt_self hp), h.2⟩
  obtain ⟨hu, _, him⟩ := p332_l27 hx ha hav
  refine ⟨_, Ioo_mem_nhds hu.1 hu.2, him.trans ?_⟩
  exact fun _ hy => hsub ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩

abbrev PositiveReciprocalByNeighborhoods := @example_5_30

theorem p333_l26 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ε : ℝ) :
    |1 / y - 1 / x| = |y - x| / |y * x| ∧
    (|1 / y - 1 / x| < ε ↔ |y - x| < ε * y * x) := by
  have he : |1 / y - 1 / x| = |y - x| / |y * x| := by
    rw [div_sub_div _ _ hy.ne' hx.ne', one_mul, mul_one, abs_div, abs_sub_comm x y]
  refine ⟨he, ?_⟩
  rw [he, abs_of_pos (mul_pos hy hx), div_lt_iff₀ (mul_pos hy hx), mul_assoc]

abbrev PositiveReciprocalErrorTest := @p333_l26

/-- What fails without a restriction on `y` is a positive lower bound for
the right side of (3), not the existence of a radius in the implication. -/
theorem p333_l30_corrected {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 0 < y → δ ≤ ε * y * x := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨y, hy, hs⟩ := exists_between (div_pos hδ (mul_pos hε hx))
  have ht := (lt_div_iff₀ (mul_pos hε hx)).mp hs
  exact ht.not_ge (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h y hy)

abbrev ReciprocalErrorThresholdHasNoPositiveLowerBound := @p333_l30_corrected

theorem p334_l05 {x y ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (hy : |y - x| < x / 2) :
    x / 2 < y ∧ x ^ 2 / 2 * ε < ε * y * x := by
  have h : x / 2 < y := by linarith [(abs_lt.mp hy).1]
  refine ⟨h, ?_⟩
  calc
    x ^ 2 / 2 * ε = ε * (x / 2) * x := by ring
    _ < ε * y * x := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hε) hx

abbrev ReciprocalDenominatorAwayFromZero := @p334_l05

theorem p334_l17 {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    0 < min (x / 2) (x ^ 2 / 2 * ε) ∧
    ∀ y : ℝ, |y - x| < min (x / 2) (x ^ 2 / 2 * ε) →
      0 < y ∧ |y - x| < ε * y * x := by
  refine ⟨lt_min (half_pos hx) (mul_pos (half_pos (pow_pos hx 2)) hε), ?_⟩
  intro y hy
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
  obtain ⟨h₃, h₄⟩ := p334_l05 hx hε h₁
  exact ⟨(half_pos hx).trans h₃, h₂.trans h₄⟩

abbrev ReciprocalHalfMinimumRadius := @p334_l17

theorem p333_l30_obstruction {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 0 < y → |y - x| < δ → |y - x| < ε * y * x := by
  obtain ⟨hδ, h⟩ := p334_l17 hx hε
  exact ⟨_, hδ, fun y _ hy => (h y hy).2⟩

abbrev ReciprocalThresholdImplicationDoesHaveARadius := @p333_l30_obstruction

theorem example_5_31 {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun y : ℝ => 1 / y) x := by
  apply (p332_l05 _ _).mpr
  intro ε hε
  obtain ⟨hδ, h⟩ := p334_l17 hx hε
  refine ⟨_, hδ, ?_⟩
  intro y hy
  obtain ⟨hp, hlt⟩ := h y hy
  exact (p333_l26 hx hp ε).2.mpr hlt

abbrev PositiveReciprocalByAbsoluteError := @example_5_31

end Bruckner.ElementaryRealAnalysis.Chapter05
