import Bruckner.ElementaryRealAnalysis.Chapter11.CompactInverse
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Exercise 11.9.6. The distance set has a real infimum for nonempty `E`.
Mathlib extends the distance function for `E = ∅` by the constant zero. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set

variable {n : ℕ} {E : Set (Rn n)}

theorem exercise_11_9_6_definition_corrected (hne : E.Nonempty) (x : Rn n) :
    IsGLB ((fun y => ‖x - y‖) '' E) (Metric.infDist x E) ∧
      Metric.infDist x E = sInf ((fun y => ‖x - y‖) '' E) := by
  have h : IsGLB ((fun y => ‖x - y‖) '' E) (Metric.infDist x E) := by
    simpa only [dist_eq_norm] using Metric.isGLB_infDist (x := x) hne
  exact ⟨h, (h.csInf_eq (hne.image _)).symm⟩

abbrev DistanceAsTheInfimumOfEuclideanNorms := @exercise_11_9_6_definition_corrected

theorem exercise_11_9_6_empty (x : Rn n) :
    IsCompact (∅ : Set (Rn n)) ∧ Metric.infDist x ∅ = 0 ∧
      (¬ ∃ r, IsGLB ((fun y => ‖x - y‖) '' (∅ : Set (Rn n))) r) ∧
      (¬ ∃ y ∈ (∅ : Set (Rn n)), ‖x - y‖ = Metric.infDist x ∅) := by
  refine ⟨isCompact_empty, Metric.infDist_empty, ?_, fun ⟨_, hy, _⟩ => hy⟩
  rintro ⟨r, hr⟩
  rw [image_empty, isGLB_empty_iff] at hr
  exact not_isTop r hr

abbrev NoRealDistanceInfimumOrNearestPointForTheEmptySet := @exercise_11_9_6_empty

theorem exercise_11_9_6_a_corrected (hE : IsCompact E) (hne : E.Nonempty) (x : Rn n) :
    IsLeast ((fun y => ‖x - y‖) '' E) (Metric.infDist x E) := by
  obtain ⟨y, hy, he⟩ := hE.exists_infDist_eq_dist hne x
  exact ⟨⟨y, hy, (dist_eq_norm x y).symm.trans he.symm⟩,
    (exercise_11_9_6_definition_corrected hne x).1.1⟩

abbrev NearestPointInANonemptyCompactSet := @exercise_11_9_6_a_corrected

theorem exercise_11_9_6_b (E : Set (Rn n)) :
    Continuous (fun x => Metric.infDist x E) ∧
      Continuous (fun x : Rn n => sInf ((fun y => ‖x - y‖) '' E)) := by
  have h : (fun x : Rn n => sInf ((fun y => ‖x - y‖) '' E)) =
      fun x => Metric.infDist x E := by
    funext x
    rcases E.eq_empty_or_nonempty with he | hne
    · simp only [he, image_empty, Real.sInf_empty, Metric.infDist_empty]
    · exact (exercise_11_9_6_definition_corrected hne x).2.symm
  rw [h]
  exact ⟨Metric.continuous_infDist_pt E, Metric.continuous_infDist_pt E⟩

abbrev DistanceToASetIsContinuous := @exercise_11_9_6_b

theorem exercise_11_9_6_c_closed (hc : IsClosed E) (hu : ¬ Bornology.IsBounded E) :
    E.Nonempty ∧ (∀ x, IsLeast ((fun y => ‖x - y‖) '' E) (Metric.infDist x E)) ∧
      Continuous (fun x => Metric.infDist x E) := by
  have hne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with he | hne
    · rw [he] at hu
      exact (hu isCompact_empty.isBounded).elim
    · exact hne
  refine ⟨hne, fun x => ?_, (exercise_11_9_6_b E).1⟩
  obtain ⟨y, hy, he⟩ := hc.exists_infDist_eq_dist hne x
  exact ⟨⟨y, hy, (dist_eq_norm x y).symm.trans he.symm⟩,
    (exercise_11_9_6_definition_corrected hne x).1.1⟩

abbrev ClosedUnboundedSetsStillHaveContinuousAttainedDistance := @exercise_11_9_6_c_closed

theorem exercise_11_9_6_c_bounded (_hb : Bornology.IsBounded E) (hc : ¬ IsClosed E) :
    Continuous (fun x => Metric.infDist x E) ∧
      ∃ x ∈ closure E, x ∉ E ∧ Metric.infDist x E = 0 ∧
        ¬ ∃ r, IsLeast ((fun y => ‖x - y‖) '' E) r := by
  obtain ⟨x, hx, hnot⟩ := Set.not_subset.mp (mt closure_subset_iff_isClosed.mp hc)
  have hne := closure_nonempty_iff.mp (show (closure E).Nonempty from ⟨x, hx⟩)
  have hz := (Metric.mem_closure_iff_infDist_zero hne).mp hx
  refine ⟨(exercise_11_9_6_b E).1, x, hx, hnot, hz, ?_⟩
  rintro ⟨r, hr⟩
  have he := hr.isGLB.unique (exercise_11_9_6_definition_corrected hne x).1
  obtain ⟨y, hy, hxy⟩ := hr.1
  have h : x = y := sub_eq_zero.mp (norm_eq_zero.mp (hxy.trans (he.trans hz)))
  exact hnot (h.symm ▸ hy)

abbrev NonclosedBoundedSetsLoseMinimaButNotContinuity := @exercise_11_9_6_c_bounded

theorem exercise_11_9_6_c_counterexample :
    ∃ (E : Set (Rn 1)) (x : Rn 1), Bornology.IsBounded E ∧ ¬ IsClosed E ∧
      x ∈ closure E ∧ x ∉ E ∧ Metric.infDist x E = 0 ∧
      (¬ ∃ r, IsLeast ((fun y => ‖x - y‖) '' E) r) ∧
      Continuous (fun z => Metric.infDist z E) := by
  obtain ⟨E, _, hb, hn, _⟩ := exercise_11_9_4_counterexample
  have hc : ¬ IsClosed E := fun h => hn ((theorem_11_44 E).mpr ⟨h, hb⟩)
  obtain ⟨hcont, x, hx, hnot, hz, hmin⟩ := exercise_11_9_6_c_bounded hb hc
  exact ⟨E, x, hb, hc, hx, hnot, hz, hmin, hcont⟩

abbrev HalfOpenParameterIntervalHasUnattainedDistance := exercise_11_9_6_c_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter11
