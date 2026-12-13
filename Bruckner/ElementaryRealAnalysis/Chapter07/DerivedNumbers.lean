import Bruckner.ElementaryRealAnalysis.Chapter05.AsymmetricLimits
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremes
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Bruckner.ElementaryRealAnalysis.Chapter07.Dini
import Mathlib.Topology.Order.IntermediateValue

/-! §7.8, Exercise 7.8.3 (PDF 465). Derived numbers include both infinities.
The two sides need not give the same interval, even for a continuous function. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

def exercise_7_8_3_definition (f : ℝ → ℝ) (x : ℝ) (d : EReal) : Prop :=
  ∃ u : ℕ → ℝ, (∀ n, u n ≠ x) ∧ Tendsto u atTop (𝓝 x) ∧
    Tendsto (fun n => (slope f x (u n) : EReal)) atTop (𝓝 d)

abbrev IsDerivedNumber := exercise_7_8_3_definition

theorem exercise_7_8_3_cluster (f : ℝ → ℝ) (x : ℝ) (d : EReal) :
    IsDerivedNumber f x d ↔
      MapClusterPt d (𝓝[≠] x) (fun y => (slope f x y : EReal)) := by
  simpa only [IsDerivedNumber, exercise_7_8_3_definition, ← compl_eq_univ_sdiff,
    mem_compl_iff, mem_singleton_iff] using
    (Chapter05.exercise_5_10_11_definition univ (slope f x) x d).symm

abbrev DerivedNumberIffSlopeClusterPoint := exercise_7_8_3_cluster

theorem exercise_7_8_3_sides (f : ℝ → ℝ) (x : ℝ) (d : EReal) :
    IsDerivedNumber f x d ↔
      MapClusterPt d (𝓝[>] x) (fun y => (slope f x y : EReal)) ∨
      MapClusterPt d (𝓝[<] x) (fun y => (slope f x y : EReal)) := by
  simp only [exercise_7_8_3_cluster, ← nhdsGT_sup_nhdsLT, mapClusterPt_def, map_sup, clusterPt_sup]

abbrev DerivedNumberIffUnilateralSlopeClusterPoint := exercise_7_8_3_sides

theorem exercise_7_8_3_extremes (f : ℝ → ℝ) (x : ℝ) :
    IsDerivedNumber f x (LowerRightDini f x) ∧ IsDerivedNumber f x (UpperRightDini f x) ∧
      IsDerivedNumber f x (LowerLeftDini f x) ∧ IsDerivedNumber f x (UpperLeftDini f x) := by
  obtain ⟨hr, hR, hl, hL⟩ := p462_l12 f x
  simp only [exercise_7_8_3_sides]
  exact ⟨.inl hr.1, .inl hR.1, .inr hl.1, .inr hL.1⟩

abbrev DiniDerivativesAreExtremeUnilateralDerivedNumbers := exercise_7_8_3_extremes

/-- The derivative in part (b) is the extended derivative of Definition 7.1. -/
theorem exercise_7_8_3_b (f : ℝ → ℝ) (x : ℝ) :
    (∃ d : EReal, HasExtendedDerivativeWithin f d univ x) ↔
      ∀ a b, IsDerivedNumber f x a → IsDerivedNumber f x b → a = b := by
  let F := fun y => (slope f x y : EReal)
  unfold HasExtendedDerivativeWithin definition_7_1
  rw [← compl_eq_univ_sdiff]
  simp only [exercise_7_8_3_cluster]
  constructor
  · rintro ⟨d, _, _, hd⟩ a b ha hb
    have unique (c : EReal) (hc : MapClusterPt c (𝓝[≠] x) F) : c = d :=
      le_antisymm (hc.le_limsup.trans hd.limsup_eq.le)
        (hd.liminf_eq.ge.trans hc.liminf_le)
    exact (unique a ha).trans (unique b hb).symm
  · intro h
    have he : liminf F (𝓝[≠] x) = limsup F (𝓝[≠] x) :=
      h _ _ MapClusterPt.liminf MapClusterPt.limsup
    exact ⟨_, mem_univ _, inferInstance, tendsto_of_liminf_eq_limsup he rfl⟩

abbrev ExtendedDerivativeIffAllDerivedNumbersCoincide := exercise_7_8_3_b

namespace DerivedNumbers

/-- The closure of each basic one-sided image contains both extreme
limits. Connectedness fills in the interval before intersecting over the basis. -/
private theorem side_interval {l : Filter ℝ} [l.NeBot] {P : ℝ → Prop} {U : ℝ → Set ℝ}
    (h : l.HasBasis P U) (F : ℝ → EReal)
    (hc : ∀ i, P i → IsPreconnected (U i) ∧ ContinuousOn F (U i)) (d : EReal) :
    MapClusterPt d l F ↔ d ∈ Icc (liminf F l) (limsup F l) := by
  refine ⟨fun hd => ⟨hd.liminf_le, hd.le_limsup⟩, fun hd => ?_⟩
  have hl : MapClusterPt (liminf F l) l F := MapClusterPt.liminf
  have hu : MapClusterPt (limsup F l) l F := MapClusterPt.limsup
  have hb := h.map F
  rw [mapClusterPt_def, hb.clusterPt_iff_forall_mem_closure]
  intro i hi
  obtain ⟨hU, hF⟩ := hc i hi
  exact (hU.image F hF).closure.Icc_subset
    (hb.clusterPt_iff_forall_mem_closure.mp hl.clusterPt i hi)
    (hb.clusterPt_iff_forall_mem_closure.mp hu.clusterPt i hi) hd

private theorem continuous_slopes {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} {U : Set ℝ}
    (hU : ∀ y ∈ U, y ≠ x) :
    ContinuousOn (fun y => (slope f x y : EReal)) U := by
  simp only [slope_def_field]
  exact continuous_coe_real_ereal.comp_continuousOn'
    ((hf.continuousOn.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      (fun y hy => sub_ne_zero.mpr (hU y hy)))

end DerivedNumbers

open DerivedNumbers

theorem exercise_7_8_3_c {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    {d | IsDerivedNumber f x d} =
      Icc (LowerRightDini f x) (UpperRightDini f x) ∪
        Icc (LowerLeftDini f x) (UpperLeftDini f x) := by
  let F := fun y => (slope f x y : EReal)
  ext d
  rw [mem_setOf_eq, exercise_7_8_3_sides, mem_union]
  exact or_congr
    (side_interval (nhdsGT_basis x) F (fun _ _ =>
      ⟨isPreconnected_Ioo, continuous_slopes hf (fun _ hy => hy.1.ne')⟩) d)
    (side_interval (nhdsLT_basis x) F (fun _ _ =>
      ⟨isPreconnected_Ioo, continuous_slopes hf (fun _ hy => hy.2.ne)⟩) d)

abbrev ContinuousFunctionDerivedNumbersAreTwoClosedIntervals := @exercise_7_8_3_c

end Bruckner.ElementaryRealAnalysis.Chapter07
