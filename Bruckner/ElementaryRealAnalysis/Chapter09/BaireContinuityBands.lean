import Bruckner.ElementaryRealAnalysis.Chapter06.BorelLimits
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! §9.8, pp. 588–589. The second category argument uses narrow intervals
in the **range**. The closed pieces are formed in the actual source space,
so they need not be closed subsets of an ambient real line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter06
open scoped Topology ENNReal

variable {X : Type*} [TopologicalSpace X] {G : ℕ → X → ℝ} {g : X → ℝ}

-- Exercise 6.6.7 with a general source space. The strict margin in Note 158
-- lets us take weak inequalities on the tail, hence closed intersections.
private theorem strictSuperlevel (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) (a : ℝ) :
    IsFσ {x | a < g x} := by
  have he : {x | a < g x} =
      ⋃ m : ℕ, ⋃ r : ℕ, ⋂ n ≥ r, {x | a + 1 / ((m : ℝ) + 1) ≤ G n x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, _, r, hr⟩ := note_158_corrected (hlim x) (show a < g x from hx)
      exact mem_iUnion₂.mpr ⟨m, r, mem_iInter₂.mpr fun n hn => (hr n hn).le⟩
    · intro hx
      obtain ⟨m, r, hr⟩ := mem_iUnion₂.mp hx
      have ht : ∀ᶠ n in atTop, a + 1 / ((m : ℝ) + 1) ≤ G n x :=
        eventually_atTop.mpr ⟨r, mem_iInter₂.mp hr⟩
      have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
      exact (lt_add_of_pos_right a hp).trans_le (ge_of_tendsto (hlim x) ht)
  rw [he]
  exact IsFσ.iUnion fun _ => IsFσ.iUnion fun _ => IsFσ.of_isClosed
    (isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le continuous_const (hG n))

theorem p610_l42_levels (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) (a : ℝ) :
    IsFσ {x | a < g x} ∧ IsFσ {x | g x < a} := by
  refine ⟨strictSuperlevel hG hlim a, ?_⟩
  simpa only [neg_lt_neg_iff] using
    strictSuperlevel (G := fun n x => -G n x) (g := fun x => -g x)
      (fun n => (hG n).neg) (fun x => (hlim x).neg) (-a)

abbrev StrictLevelSetsOfContinuousPointwiseLimit := @p610_l42_levels

/-- Rational centers index a countable cover, with room to spare in each width. -/
theorem p610_l09 (g : X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℚ → ℝ, (∀ q, a q < b q ∧ b q - a q < ε) ∧
      (⋃ q, g ⁻¹' Ioo (a q) (b q)) = univ := by
  refine ⟨fun q => (q : ℝ) - ε / 4, fun q => (q : ℝ) + ε / 4, ?_, ?_⟩
  · intro q
    constructor <;> linarith only [hε]
  · apply eq_univ_of_forall
    intro x
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show g x - ε / 4 < g x by linarith only [hε])
    refine mem_iUnion.mpr ⟨q, ?_⟩
    change (q : ℝ) - ε / 4 < g x ∧ g x < (q : ℝ) + ε / 4
    exact ⟨by linarith only [h₂, hε], by linarith only [h₁]⟩

abbrev NarrowRangeBandsCoverDomain := @p610_l09

theorem p610_l18 (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) (a b : ℝ) :
    g ⁻¹' Ioo a b = {x | g x < b} ∩ {x | a < g x} ∧ IsFσ (g ⁻¹' Ioo a b) := by
  have he : g ⁻¹' Ioo a b = {x | g x < b} ∩ {x | a < g x} := by
    ext x
    exact and_comm
  refine ⟨he, ?_⟩
  rw [he]
  exact IsFσ.inter (p610_l42_levels hG hlim b).2 (p610_l42_levels hG hlim a).1

abbrev OpenBandPreimageIsFSigma := @p610_l18

theorem p610_l22 (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) (a b : ℚ → ℝ)
    (hcover : (⋃ q, g ⁻¹' Ioo (a q) (b q)) = univ) :
    ∃ C : ℚ → ℕ → Set X, (∀ q j, IsClosed (C q j)) ∧
      (∀ q, g ⁻¹' Ioo (a q) (b q) = ⋃ j, C q j) ∧
      (⋃ i : ℚ × ℕ, C i.1 i.2) = univ := by
  choose C hC he using fun q =>
    (definition_6_18_iff _).mp (p610_l18 hG hlim (a q) (b q)).2
  refine ⟨C, hC, he, eq_univ_of_forall fun x => ?_⟩
  have hx : x ∈ ⋃ q, g ⁻¹' Ioo (a q) (b q) := by rw [hcover]; exact mem_univ x
  obtain ⟨q, hq⟩ := mem_iUnion.mp hx
  rw [he q] at hq
  obtain ⟨j, hj⟩ := mem_iUnion.mp hq
  exact mem_iUnion.mpr ⟨(q, j), hj⟩

abbrev ClosedPiecesOfTheRangeBandCover := @p610_l22

/-- Every nonempty open `H` meets the interior of a closed piece. Intersect
there with `H` to get the required `K`, without assuming `H` is closed. -/
theorem p610_l35 [BaireSpace X] (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    {H : Set X} (ho : IsOpen H) (hne : H.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, K ⊆ H ∧ IsOpen K ∧ K.Nonempty ∧
      Metric.ediam (g '' K) < ENNReal.ofReal ε := by
  obtain ⟨a, b, hw, hcover⟩ := p610_l09 g hε
  obtain ⟨C, hC, he, hU⟩ := p610_l22 hG hlim a b hcover
  have hd := dense_iUnion_interior_of_closed (f := fun i : ℚ × ℕ => C i.1 i.2)
    (fun i => hC i.1 i.2) hU
  obtain ⟨x, hx, hm⟩ := hd.inter_open_nonempty H ho hne
  obtain ⟨⟨q, j⟩, hj⟩ := mem_iUnion.mp hm
  let K := H ∩ interior (C q j)
  have hband : g '' K ⊆ Ioo (a q) (b q) := by
    apply image_subset_iff.mpr
    rw [he q]
    intro y hy
    exact mem_iUnion.mpr ⟨j, interior_subset hy.2⟩
  refine ⟨K, inter_subset_left, ho.inter isOpen_interior, ⟨x, hx, hj⟩,
    (Metric.ediam_mono hband).trans_lt ?_⟩
  rw [Real.ediam_Ioo]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (hw q).2

abbrev EveryOpenPieceContainsASmallDiameterPiece := @p610_l35

end Bruckner.ElementaryRealAnalysis.Chapter09
