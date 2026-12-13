import Bruckner.ElementaryRealAnalysis.Chapter05.CountableDiscontinuities
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionSteps
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Mathlib.Analysis.Normed.Group.Bounded

/-! §8.6.4. Use domain-relative discontinuities throughout. The second
group of proofs applies the fine-mesh criterion directly to the estimates
on exceptional and regular cells, not the Riemann–Lebesgue equivalence. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter Chapter04 Chapter06 MeasureTheory
open Chapter05 (IsRealStepOn MonotonicOn)
open scoped Topology

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem p543_l05 (hf : IsRealStepOn (Icc a b) f) :
    (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
    {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Finite := by
  obtain ⟨M, hM⟩ := hf.1.isBounded.exists_norm_le
  obtain ⟨hfin, hc⟩ := Chapter05.p321_l32 hf
  refine ⟨⟨M, fun x hx => by simpa only [Real.norm_eq_abs] using
    hM (f x) (mem_image_of_mem f hx)⟩, hfin.subset ?_⟩
  rintro x ⟨hx, hd⟩
  refine mem_iUnion₂.mpr ⟨f x, mem_image_of_mem f hx,
    (mem_frontier_iff_notMem_interior (show x ∈ {y ∈ Icc a b | f y = f x} from ⟨hx, rfl⟩)).mpr ?_⟩
  intro hi
  apply hd
  apply (hc x hx).mpr
  exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi))
    (fun _ h => h.2)

abbrev StepFunctionsAreBoundedWithFiniteDiscontinuities := @p543_l05

theorem corollary_8_18 (hab : a < b) (hf : IsRealStepOn (Icc a b) f) :
    RiemannIntegrable f a b :=
  (theorem_8_17 hab).mpr ⟨(p543_l05 hf).1, example_6_31 (p543_l05 hf).2⟩

abbrev RealStepFunctionsAreRiemannIntegrable := @corollary_8_18

theorem corollary_8_19 (hab : a < b) (hb : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M)
    (hc : {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Countable) :
    RiemannIntegrable f a b :=
  (theorem_8_17 hab).mpr ⟨hb, example_6_32 hc⟩

abbrev BoundedCountableDiscontinuitiesGiveRiemannIntegrability := @corollary_8_19

theorem p543_l15 (hf : MonotonicOn f (Icc a b)) :
    (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
    {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Countable := by
  refine ⟨⟨max |f a| |f b|, ?_⟩, Chapter05.p362_l08 hf⟩
  intro x hx
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hb := right_mem_Icc.mpr (hx.1.trans hx.2)
  have h₁ := abs_le.mp (le_max_left |f a| |f b|)
  have h₂ := abs_le.mp (le_max_right |f a| |f b|)
  rcases hf with h | h
  · exact abs_le.mpr ⟨h₁.1.trans (h ha hx hx.1), (h hx hb hx.2).trans h₂.2⟩
  · exact abs_le.mpr ⟨h₂.1.trans (h hx hb hx.2), (h ha hx hx.1).trans h₁.2⟩

abbrev MonotoneIntervalBoundsAndCountableDiscontinuities := @p543_l15

theorem corollary_8_20 (hab : a < b) (hf : MonotonicOn f (Icc a b)) :
    RiemannIntegrable f a b :=
  corollary_8_19 hab (p543_l15 hf).1 (p543_l15 hf).2

abbrev MonotoneRealFunctionsAreRiemannIntegrable := @corollary_8_20

theorem exercise_8_6_7_subset (f : ℝ → ℝ) (D : Set ℝ) :
    {x ∈ D | ¬ ContinuousWithinAt (fun y => |f y|) D x} ⊆
      {x ∈ D | ¬ ContinuousWithinAt f D x} :=
  fun _ hx => ⟨hx.1, fun h => hx.2 h.abs⟩

abbrev AbsoluteValueIntroducesNoNewDiscontinuities := exercise_8_6_7_subset

theorem corollary_8_21 (hf : RiemannIntegrable f a b) :
    RiemannIntegrable (fun x => |f x|) a b := by
  obtain ⟨I, hI⟩ := hf
  obtain ⟨⟨M, hM⟩, hn⟩ := (theorem_8_17 hI.1).mp ⟨I, hI⟩
  apply (theorem_8_17 hI.1).mpr
  exact ⟨⟨M, fun x hx => by simpa only [abs_abs] using hM x hx⟩,
    (definition_6_30_iff _).mpr (measure_mono_null (exercise_8_6_7_subset f _)
      ((definition_6_30_iff _).mp hn))⟩

abbrev RiemannIntegrableAbsoluteValue := @corollary_8_21

theorem exercise_8_6_2 (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b) :
    RiemannIntegrable (fun x => f x * g x) a b := by
  obtain ⟨I, hI⟩ := hf
  obtain ⟨⟨M, hM⟩, hnf⟩ := (theorem_8_17 hI.1).mp ⟨I, hI⟩
  obtain ⟨⟨N, hN⟩, hng⟩ := (theorem_8_17 hI.1).mp hg
  have hM₀ := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr hI.1.le))
  refine (theorem_8_17 hI.1).mpr ⟨⟨M * N, fun x hx => ?_⟩, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hM x hx) (hN x hx) (abs_nonneg _) hM₀
  · refine (definition_6_30_iff _).mpr (measure_mono_null ?_ (measure_union_null
      ((definition_6_30_iff _).mp hnf) ((definition_6_30_iff _).mp hng)))
    rintro x ⟨hx, hd⟩
    by_cases hc : ContinuousWithinAt f (Icc a b) x
    · exact Or.inr ⟨hx, fun h => hd (hc.mul h)⟩
    exact Or.inl ⟨hx, hc⟩

abbrev ProductsPreserveRiemannIntegrability := @exercise_8_6_2

theorem note_235 {η : ℝ} (h : ∀ x ∈ Icc a b,
    OscillationWithin f (Icc a b) x < ENNReal.ofReal η) :
    ∃ δ > 0, ∀ c ∈ Icc a b, ∀ d ∈ Icc a b, c ≤ d → d - c < δ →
      OscillationOn f (Icc c d) < ENNReal.ofReal η := by
  have he : RiemannExceptionalSet f a b η ⊆ ∅ := fun x hx => ((h x hx.1).not_ge hx.2).elim
  obtain ⟨δ, hδ, hsmall⟩ := p541_l26 isOpen_empty he
  refine ⟨δ, hδ, fun c hc d hd hcd hlen => (hsmall c hc d hd hlen ?_).2⟩
  exact fun hs => (show c ∉ (∅ : Set ℝ) from notMem_empty _) (hs (left_mem_Icc.mpr hcd))

abbrev PointOscillationBoundsGiveUniformCellControl := @note_235

theorem exercise_8_6_6 (hab : a < b) {η : ℝ} (h : ∀ x ∈ Icc a b,
    OscillationWithin f (Icc a b) x < ENNReal.ofReal η) :
    ∃ (n : ℕ) (p : ℕ → ℝ), IntervalPartition a b n p ∧
      ∀ i < n, OscillationOn f (Icc (p i) (p (i + 1))) < ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hsmall⟩ := note_235 h
  obtain ⟨n, p, hp, hm⟩ := Chapter05.p344_l24 hab hδ
  refine ⟨n, p, hp, fun i hi => ?_⟩
  exact hsmall _ (cellSubset hp hi (leftTags hp i hi))
    _ (cellSubset hp hi (rightTags hp i hi)) (hp.2.2.2 i hi).le (hm i hi)

abbrev PartitionWithEveryCellBelowOscillationThreshold := @exercise_8_6_6

theorem exercise_8_6_9 (hab : a < b) (hb : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M)
    (hc : {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Countable) :
    RiemannIntegrable f a b :=
  (theorem_8_15 hab).mpr fun _ hε => bounded_ae_fine hab hb (example_6_32 hc) hε

abbrev CountableDiscontinuitiesByFineMeshCriterion := @exercise_8_6_9

theorem exercise_8_6_8 (hab : a < b) (hf : IsRealStepOn (Icc a b) f) :
    RiemannIntegrable f a b :=
  exercise_8_6_9 hab (p543_l05 hf).1 (p543_l05 hf).2.countable

abbrev StepFunctionsByFineMeshCriterion := @exercise_8_6_8

theorem exercise_8_6_10 (hab : a < b) (hf : MonotonicOn f (Icc a b)) :
    RiemannIntegrable f a b :=
  exercise_8_6_9 hab (p543_l15 hf).1 (p543_l15 hf).2

abbrev MonotoneFunctionsByFineMeshCriterion := @exercise_8_6_10

end Bruckner.ElementaryRealAnalysis.Chapter08
