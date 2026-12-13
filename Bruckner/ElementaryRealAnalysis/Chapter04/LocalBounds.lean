import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Choose

/-! §4.5. Only values at points of the domain enter either bound. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

abbrev p262_l04 (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∀ x ∈ E, ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, ∀ t ∈ E ∩ Ioo (x - δ) (x + δ), |f t| ≤ M

abbrev LocallyBoundedOn := p262_l04

abbrev p262_l11 (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ∈ E, |f t| ≤ M

abbrev GloballyBoundedOn := p262_l11

theorem example_4_19 :
    LocallyBoundedOn (fun t => 1 / t) (Ioo 0 1) ∧
    ¬ GloballyBoundedOn (fun t => 1 / t) (Ioo 0 1) ∧
    (0 : ℝ) ∈ derivedSet (Ioo 0 1) \ Ioo 0 1 := by
  refine ⟨?_, ?_, by rw [example_4_6_1 zero_lt_one]; simp⟩
  · intro x hx
    have hx₀ := hx.1
    refine ⟨x / 2, half_pos hx₀, 2 / x, ?_⟩
    rintro t ⟨ht, hl, _⟩
    rw [abs_of_pos (one_div_pos.mpr ht.1), div_le_div_iff₀ ht.1 hx₀]
    linarith
  · rintro ⟨M, hM⟩
    have h : 1 < |M| + 2 := by linarith [abs_nonneg M]
    have hpos : 0 < |M| + 2 := zero_lt_one.trans h
    have ht : 1 / (|M| + 2) < 1 := (div_lt_iff₀ hpos).mpr (by simpa using h)
    have hb := hM _ ⟨one_div_pos.mpr hpos, ht⟩
    dsimp only at hb
    rw [one_div_one_div, abs_of_pos hpos] at hb
    linarith [le_abs_self M]

abbrev ReciprocalLocalBoundsFailAtMissingEndpoint := example_4_19

theorem example_4_20 :
    LocallyBoundedOn (fun t => t) (Ici 0) ∧
    ¬ GloballyBoundedOn (fun t => t) (Ici 0) ∧ IsClosed (Ici (0 : ℝ)) := by
  refine ⟨?_, ?_, isClosed_Ici⟩
  · intro x _
    refine ⟨1, zero_lt_one, x + 1, ?_⟩
    rintro t ⟨ht, _, hr⟩
    rw [abs_of_nonneg (mem_Ici.mp ht)]
    exact hr.le
  · rintro ⟨M, hM⟩
    have h : 0 < |M| + 1 := by positivity
    have hb := hM (|M| + 1) h.le
    rw [abs_of_pos h] at hb
    linarith [le_abs_self M]

abbrev IdentityLocalBoundsFailOnClosedRay := example_4_20

theorem p263_l15 {f : ℝ → ℝ} {E : Set ℝ} (hc : IsClosed E)
    (hb : Bornology.IsBounded E) (hf : LocallyBoundedOn f E) : GloballyBoundedOn f E := by
  have hK := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩
  choose δ hδ M hM using hf
  obtain ⟨S, hS⟩ := hK.elim_nhds_subcover'
    (fun x hx => Ioo (x - δ x hx) (x + δ x hx))
    (fun x hx => isOpen_Ioo.mem_nhds
      ⟨sub_lt_self _ (hδ x hx), lt_add_of_pos_right _ (hδ x hx)⟩)
  obtain ⟨B, hB⟩ := (S.finite_toSet.image (fun x : E => M x x.property)).bddAbove
  refine ⟨B, fun t ht => ?_⟩
  obtain ⟨x, hx, hxt⟩ := mem_iUnion₂.mp (hS ht)
  exact (hM x x.property t ⟨ht, hxt⟩).trans (hB ⟨x, hx, rfl⟩)

abbrev LocalBoundsOnClosedBoundedSet := @p263_l15

end Bruckner.ElementaryRealAnalysis.Chapter04
