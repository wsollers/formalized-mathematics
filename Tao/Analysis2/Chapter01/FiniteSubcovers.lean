import Tao.Analysis2.Chapter01.DiscreteCompactness

/-! §1.5, PDF 34–35. The compact covering theorem. The supremum of
admissible radii and their common infimum may be infinite. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Set Topology
open scoped Classical ENNReal

variable {X ι : Type*} {d : X → X → ℝ} {Y : Set X}

def coverRadius (d : X → X → ℝ) (V : ι → Set X) (x : X) :=
  sSup {a : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ a = ENNReal.ofReal r ∧ ∃ i, OpenBall d x r ⊆ V i}

def commonRadius (d : X → X → ℝ) (V : ι → Set X) (Y : Set X) :=
  ⨅ x : Y, coverRadius d V x.val

theorem p034_l29 (hd : MetricLaws d) (V : ι → Set X)
    (ho : ∀ i, OpenIn d (V i)) (hc : Y ⊆ ⋃ i, V i) (x : Y) :
    0 < coverRadius d V x.val := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
  obtain ⟨r, hr, hb⟩ := (proposition_1_2_15_a hd _).2.mp (ho i) _ hi
  exact (ENNReal.ofReal_pos.mpr hr).trans_le (le_sSup ⟨r, hr, rfl, i, hb⟩)

abbrev PositiveLocalRadius := @p034_l29

/-- Tao's first case. Small local radii contradict the positive ball
around a subsequential limit, by the triangle inequality. -/
theorem p034_l38 (hd : MetricLaws d) (hY : CompactSubset d Y) (V : ι → Set X)
    (ho : ∀ i, OpenIn d (V i)) (hc : Y ⊆ ⋃ i, V i) :
    commonRadius d V Y ≠ 0 := by
  intro he
  have hex : ∀ n : ℕ, ∃ y : Y, coverRadius d V y.val < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    apply iInf_lt_iff.mp
    change commonRadius d V Y < _
    rw [he]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  choose u hu using hex
  obtain ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩ := hY u
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
  obtain ⟨ε, hε, hb⟩ := (proposition_1_2_15_a hd _).2.mp (ho i) _ hi
  obtain ⟨N, _, hN⟩ := hx _ (half_pos hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (half_pos hε)))
  let k := max N M
  have hin : OpenBall d (v k).val (ε / 2) ⊆ V i := by
    intro y hy
    apply hb
    exact (hd.triangle _ (v k).val _).trans_lt
      ((add_lt_add_of_lt_of_le hy (hN k (le_max_left ..))).trans_eq (add_halves ε))
  have hl : ENNReal.ofReal (ε / 2) ≤ coverRadius d V (v k).val :=
    le_sSup ⟨ε / 2, half_pos hε, rfl, i, hin⟩
  rw [hv] at hl
  have hsmall := hM (φ k) ((le_max_right _ _).trans (hφ.id_le k))
  exact (hu (φ k)).not_ge ((ENNReal.ofReal_le_ofReal hsmall.le).trans hl)

abbrev CommonRadiusNonzero := @p034_l38

theorem p035_l08 (V : ι → Set X) (hr : commonRadius d V Y ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ y : Y, ∃ i, OpenBall d y.val δ ⊆ V i) ∧
      (commonRadius d V Y = ⊤ → δ = 1) ∧
      (commonRadius d V Y ≠ ⊤ → δ = (commonRadius d V Y).toReal / 2) := by
  have hex : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < commonRadius d V Y ∧
      (commonRadius d V Y = ⊤ → δ = 1) ∧
      (commonRadius d V Y ≠ ⊤ → δ = (commonRadius d V Y).toReal / 2) := by
    by_cases ht : commonRadius d V Y = ⊤
    · exact ⟨1, one_pos, by rw [ht]; exact ENNReal.ofReal_lt_top, fun _ => rfl, fun h => (h ht).elim⟩
    have hp := ENNReal.toReal_pos hr ht
    exact ⟨_, half_pos hp, (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hp).le ht).mpr
      (half_lt_self hp), fun h => (ht h).elim, fun _ => rfl⟩
  obtain ⟨δ, hδ, hlt, ht, hf⟩ := hex
  refine ⟨δ, hδ, fun y => ?_, ht, hf⟩
  have hl : ENNReal.ofReal δ < coverRadius d V y.val := hlt.trans_le (iInf_le _ y)
  obtain ⟨a, ⟨r, hr, rfl, i, hi⟩, ha⟩ := lt_sSup_iff.mp hl
  have hδr := (ENNReal.ofReal_lt_ofReal_iff hr).mp ha
  exact ⟨i, fun _ h => hi (lt_trans h hδr)⟩

abbrev PositiveCommonBallSize := @p035_l08

def nextOutside (next : Finset X → X) (n : ℕ) : X :=
  next (Finset.univ.image fun i : Fin n => nextOutside next i.val)
termination_by n
decreasing_by exact i.isLt

/-- Failure of a finite cover by balls produces a sequence of mutually
separated points, impossible in a sequentially compact space. -/
theorem p035_l11 (hd : MetricLaws d) (hc : CompactIn d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset X, ∀ x : X, ∃ y ∈ F, d x y < δ := by
  by_contra! h
  choose next hn using h
  let u := nextOutside next
  have hsep : ∀ i j, i < j → δ ≤ d (u j) (u i) := by
    intro i j hij
    unfold u
    rw [nextOutside]
    exact hn _ _ (Finset.mem_image.mpr ⟨⟨i, hij⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩ := hc u
  obtain ⟨N, hN⟩ := lemma_1_4_7 hd hx δ hδ
  have hlt := hN (N+1) (Nat.le_succ _) N le_rfl
  rw [hv, hv] at hlt
  exact (hsep _ _ (hφ (Nat.lt_succ_self N))).not_gt hlt

abbrev FiniteBallCover := @p035_l11

theorem theorem_1_5_8 (hd : MetricLaws d) (hY : CompactSubset d Y) (V : ι → Set X)
    (ho : ∀ i, OpenIn d (V i)) (hc : Y ⊆ ⋃ i, V i) :
    ∃ F : Finset ι, Y ⊆ ⋃ i ∈ F, V i := by
  obtain ⟨δ, hδ, hball, _, _⟩ := p035_l08 V (p034_l38 hd hY V ho hc)
  choose a ha using hball
  obtain ⟨F, hF⟩ := p035_l11 (example_1_1_5 hd Y) hY hδ
  refine ⟨F.image a, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hF ⟨x, hx⟩
  exact mem_iUnion₂.mpr ⟨a y, Finset.mem_image_of_mem a hy, ha y hxy⟩

abbrev CompactFiniteSubcover := @theorem_1_5_8

end
end Tao.Analysis2.Chapter01
