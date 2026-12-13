import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! §11.6.1. Maps are extended arbitrarily off their domain. The normed
target includes both `Rn m` and the scalar targets in Examples 11.31–32.
Index `k : ℕ` represents term `k + 1` of a book sequence. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set
open scoped Topology

variable {n : ℕ} {E : Set (Rn n)} {x : Rn n}
variable {Y : Type*} [NormedAddCommGroup Y] {f g : Rn n → Y} {y z : Y}

theorem definition_11_29 (_hx : AccPt x (Filter.principal E)) (f : Rn n → Y) (y : Y) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 y) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ w ∈ E, 0 < ‖w - x‖ → ‖w - x‖ < δ → ‖f w - y‖ < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_sdiff, mem_singleton_iff, dist_eq_norm, norm_pos_iff, sub_ne_zero, and_imp]

abbrev EuclideanLimitByPuncturedNormBounds := @definition_11_29

theorem p690_l21 {D : Set (Rn n)} (hD : E \ {x} = D \ {x})
    (h : EqOn f g (E \ {x})) (y : Y) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 y) ↔ Tendsto g (𝓝[D \ {x}] x) (𝓝 y) := by
  rw [← hD]
  exact tendsto_congr' h.eventuallyEq_nhdsWithin

abbrev CenterMembershipAndValueDoNotAffectLimits := @p690_l21

theorem p690_l22 (f : Rn n → Y) (E : Set (Rn n)) (x : Rn n) (y : Y) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 y) ↔
      ∀ V ∈ 𝓝 y, ∃ U ∈ 𝓝 x, f '' ((U ∩ E) \ {x}) ⊆ V := by
  simp only [tendsto_def, mem_nhdsWithin_iff_exists_mem_nhds_inter, image_subset_iff,
    sdiff_eq, inter_assoc]

abbrev EuclideanLimitByDeletedNeighborhoodImages := @p690_l22

/-- One common tolerance works against the proposed limit at all scales. -/
theorem p691_l15 (hx : AccPt x (Filter.principal E))
    (h : ¬ Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ u : ℕ → Rn n, (∀ k, u k ∈ E) ∧
      (∀ k, 0 < ‖u k - x‖) ∧ (∀ k, ‖u k - x‖ < 1 / ((k : ℝ) + 1)) ∧
      (∀ k, ε ≤ ‖f (u k) - y‖) ∧ Tendsto u atTop (𝓝 x) ∧
      ¬ Tendsto (fun k => f (u k)) atTop (𝓝 y) := by
  rw [definition_11_29 hx] at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  have pick (k : ℕ) := h (1 / ((k : ℝ) + 1)) (by positivity)
  choose u hu hp hb hbad using pick
  refine ⟨ε, hε, u, hu, hp, hb, hbad, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact (ht.eventually (gt_mem_nhds hδ)).mono fun k hk => by
      rw [dist_eq_norm]
      exact (hb k).trans hk
  · intro ht
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
    rw [dist_eq_norm] at hk
    exact (hbad k).not_gt hk

abbrev FailedLimitHasUniformlySeparatedSequence := @p691_l15

theorem lemma_11_30 (hx : AccPt x (Filter.principal E)) (f : Rn n → Y) (y : Y) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 y) ↔
      ∀ u : ℕ → Rn n, (∀ k, u k ∈ E) → (∀ k, u k ≠ x) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun k => f (u k)) atTop (𝓝 y) := by
  constructor
  · intro h u hE hne hu
    exact h.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu, Eventually.of_forall fun k => ⟨hE k, hne k⟩⟩)
  · intro hs
    by_contra h
    obtain ⟨_, _, u, hE, hp, _, _, hu, hbad⟩ := p691_l15 hx h
    exact hbad (hs u hE (fun k => sub_ne_zero.mp (norm_pos_iff.mp (hp k))) hu)

abbrev EuclideanLimitByAllDeletedDomainSequences := @lemma_11_30

theorem p692_l12 (hx : AccPt x (Filter.principal E))
    (hy : Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) (hz : Tendsto f (𝓝[E \ {x}] x) (𝓝 z)) :
    y = z := by
  haveI := accPt_principal_iff_nhdsWithin.mp hx
  exact tendsto_nhds_unique hy hz

abbrev EuclideanFunctionLimitIsUnique := @p692_l12

abbrev exercise_11_6_2 := @p692_l12

abbrev ProveUniquenessAtEuclideanAccumulationPoints := @exercise_11_6_2

theorem exercise_11_6_3 (hx : AccPt x (Filter.principal E))
    (h : Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 0 < M ∧ ∀ w ∈ Metric.ball x ε ∩ E, ‖f w‖ < M := by
  obtain ⟨ε, hε, hb⟩ := (definition_11_29 hx f y).mp h 1 zero_lt_one
  refine ⟨ε, hε, ‖f x‖ + ‖y‖ + 1, by positivity, ?_⟩
  rintro w ⟨hw, hE⟩
  by_cases h0 : w = x
  · subst w
    linarith [norm_nonneg y]
  · rw [Metric.mem_ball, dist_eq_norm] at hw
    have ht := hb w hE (norm_pos_iff.mpr (sub_ne_zero.mpr h0)) hw
    have htri := norm_add_le (f w - y) y
    rw [sub_add_cancel] at htri
    linarith [norm_nonneg (f x)]

abbrev EuclideanLimitBoundsMapIncludingCenter := @exercise_11_6_3

end Bruckner.ElementaryRealAnalysis.Chapter11
