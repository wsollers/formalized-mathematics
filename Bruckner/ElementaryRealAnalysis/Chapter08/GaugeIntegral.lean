import Bruckner.ElementaryRealAnalysis.Chapter08.TaggedSums
import Mathlib.Tactic.Choose

/-! §8.9. The gauge is evaluated at the chosen tag, and controls the
whole width of the cell, including when the tag is a shared endpoint. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04

abbrev p554_l29 (n : ℕ) (x t : ℕ → ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ i < n, x (i + 1) - x i < δ (t i)

abbrev GaugeFine := p554_l29

def definition_8_30 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ → ℝ, (∀ z ∈ Icc a b, 0 < δ z) ∧
    ∀ (n : ℕ) (x t : ℕ → ℝ), IntervalPartition a b n x →
      GaugeFine n x t δ → TagsOn n x t → |TaggedSum f n x t - I| < ε

abbrev HasGaugeIntegral := definition_8_30

variable {a b I J : ℝ} {f δ : ℝ → ℝ}

theorem p554_l35 (hab : a < b) (hδ : ∀ z ∈ Icc a b, 0 < δ z) :
    ∃ (n : ℕ) (x t : ℕ → ℝ), IntervalPartition a b n x ∧ GaugeFine n x t δ ∧ TagsOn n x t := by
  let C := {S : Set ℝ | ∃ c d : ℝ, c < d ∧ S = Icc c d ∧ S ⊆ Icc a b ∧
    ∃ z ∈ S, d - c < δ z}
  have hc : CousinCover C a b := by
    constructor
    · rintro S ⟨c, d, hcd, he, hs, _⟩
      exact ⟨⟨c, d, hcd, he⟩, hs⟩
    · intro z hz
      exact ⟨δ z, hδ z hz, fun c d hcd hs hmem hlen => ⟨c, d, hcd, rfl, hs, z, hmem, hlen⟩⟩
  obtain ⟨n, x, hp, hcells⟩ := lemma_4_26 hab hc
  have ht (i : ℕ) (hi : i < n) :
      ∃ z ∈ Icc (x i) (x (i + 1)), x (i + 1) - x i < δ z := by
    obtain ⟨c, d, _, he, _, z, hz, hw⟩ := hcells i hi
    obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff (hp.2.2.2 i hi).le).mp he
    exact ⟨z, hz, hw⟩
  choose! t htag hw using ht
  exact ⟨n, x, t, hp, hw, htag⟩

abbrev EveryPositiveGaugeAdmitsTaggedPartitions := @p554_l35

theorem p554_l31 (hI : HasGaugeIntegral f a b I) (hJ : HasGaugeIntegral f a b J) : I = J := by
  by_contra hne
  have hε := half_pos (dist_pos.mpr hne)
  obtain ⟨δ, hδ, h⟩ := hI.2 _ hε
  obtain ⟨γ, hγ, k⟩ := hJ.2 _ hε
  obtain ⟨n, x, t, hp, hw, ht⟩ := p554_l35 (δ := fun z => min (δ z) (γ z)) hI.1
    (fun z hz => lt_min (hδ z hz) (hγ z hz))
  have hi := h n x t hp (fun i hi => (lt_min_iff.mp (hw i hi)).1) ht
  have hj := k n x t hp (fun i hi => (lt_min_iff.mp (hw i hi)).2) ht
  have htri := dist_triangle I (TaggedSum f n x t) J
  rw [dist_comm I (TaggedSum f n x t), Real.dist_eq (TaggedSum f n x t) I,
    Real.dist_eq (TaggedSum f n x t) J] at htri
  linarith

abbrev GaugeIntegralValueIsUnique := @p554_l31

theorem p554_l33 (hi : HasRiemannIntegral f a b I) : HasGaugeIntegral f a b I := by
  refine ⟨hi.1, fun ε hε => ?_⟩
  obtain ⟨r, hr, h⟩ := hi.2 ε hε
  exact ⟨fun _ => r, fun _ _ => hr, fun n x t hp hw ht => h n x t hp hw ht⟩

abbrev OrdinaryIntegralUsesAConstantGauge := @p554_l33

end Bruckner.ElementaryRealAnalysis.Chapter08
