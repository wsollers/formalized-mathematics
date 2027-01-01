import Wilansky.TopologyForAnalysis.Chapter09.Cauchy
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology Metric
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] {pieces : ℕ → Set X}

theorem theorem_9_3_1 [CompleteSpace X] (closed : ∀ n, IsClosed (pieces n))
    (inhabited : ∀ n, (pieces n).Nonempty) (nested : Antitone pieces)
    (shrink : Tendsto (fun n => ediam (pieces n)) atTop (𝓝 0)) :
    (⋂ n, pieces n).Nonempty := by
  choose point member using inhabited
  have small : CauchySeq point := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨start, bound⟩ := (shrink.eventually (gt_mem_nhds positive)).exists
    exact ⟨start, fun i hi j hj => lt_of_le_of_lt
      (edist_le_ediam_of_mem (nested hi (member i)) (nested hj (member j))) bound⟩
  obtain ⟨x, limit⟩ := cauchySeq_tendsto_of_complete small
  exact ⟨x, mem_iInter.mpr fun n => (closed n).mem_of_tendsto limit
    (eventually_atTop.mpr ⟨n, fun i hi => nested hi (member i)⟩)⟩
abbrev ShrinkingClosedIntersection := @theorem_9_3_1

theorem problem_9_3_1 (shrink : Tendsto (fun n => ediam (pieces n)) atTop (𝓝 0)) :
    ediam (⋂ n, pieces n) = 0 :=
  le_antisymm (ge_of_tendsto shrink (Eventually.of_forall fun n =>
    ediam_mono (iInter_subset pieces n))) bot_le
abbrev ShrinkingIntersectionZeroDiameter := @problem_9_3_1

theorem problem_9_3_101_compact (closed : ∀ n, IsClosed (pieces n))
    (inhabited : ∀ n, (pieces n).Nonempty) (nested : Antitone pieces)
    {k : ℕ} (compact : IsCompact (pieces k)) : (⋂ n, pieces n).Nonempty := by
  obtain ⟨point, belongs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => pieces (k+n)) (fun n => nested (by omega)) (fun n => inhabited _)
    (by simpa using compact) (fun n => closed _)
  exact ⟨point, mem_iInter.mpr fun n => nested (Nat.le_add_left n k)
    (mem_iInter.mp belongs n)⟩
abbrev OneCompactMemberSuffices := @problem_9_3_101_compact

theorem problem_9_3_101_diameter :
    ∃ F : ℕ → Set ℝ, Antitone F ∧ (∀ n, IsClosed (F n) ∧ (F n).Nonempty) ∧
      ⋂ n, F n = ∅ := by
  refine ⟨fun n => Ici (n:ℝ), fun _ _ order => Ici_subset_Ici.mpr (by exact_mod_cast order),
    fun _ => ⟨isClosed_Ici, nonempty_Ici⟩, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x member
  obtain ⟨n, beyond⟩ := exists_nat_gt x
  exact beyond.not_ge (mem_iInter.mp member n)
abbrev ClosedRaysEscapeToInfinity := problem_9_3_101_diameter

theorem problem_9_3_101_closed :
    ∃ F : ℕ → Set ℝ, Antitone F ∧ (∀ n, (F n).Nonempty) ∧
      Tendsto (fun n => ediam (F n)) atTop (𝓝 0) ∧ ⋂ n, F n = ∅ := by
  let radius (n : ℕ) := 1 / ((n : ℝ) + 1)
  have vanishes : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => Ioo 0 (radius n), ?_, fun n => nonempty_Ioo.mpr (by unfold radius; positivity),
    ?_, eq_empty_iff_forall_notMem.mpr ?_⟩
  · intro i j order
    exact Ioo_subset_Ioo le_rfl (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right order 1))
  · have bound (n : ℕ) : ediam (Ioo 0 (radius n)) ≤ ENNReal.ofReal (radius n) := by
      apply ediam_le_of_forall_dist_le
      rintro x ⟨xl, xu⟩ y ⟨yl, yu⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto _).comp vanishes)
      (fun _ => bot_le) bound
  · intro x member
    have positive := (mem_iInter.mp member 0).1
    obtain ⟨n, below⟩ := (vanishes.eventually (gt_mem_nhds positive)).exists
    exact below.not_ge (mem_iInter.mp member n).2.le
abbrev OpenShrinkingIntervalsMissEndpoint := problem_9_3_101_closed

theorem problem_9_3_102 (intersection : ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) →
    (∀ n, (F n).Nonempty) → Antitone F →
    Tendsto (fun n => ediam (F n)) atTop (𝓝 0) → (⋂ n, F n).Nonempty) :
    CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro terms small
  let tail (n : ℕ) := closure (terms '' Ici n)
  have member (n : ℕ) : terms n ∈ tail n := subset_closure ⟨n, self_mem_Ici, rfl⟩
  have nested : Antitone tail := fun _ _ order => closure_mono (image_mono (Ici_subset_Ici.mpr order))
  have shrink : Tendsto (fun n => ediam (tail n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun lower negative => (not_lt_of_ge bot_le negative).elim, ?_⟩
    intro ε positive
    obtain ⟨δ, pos, below⟩ := exists_between positive
    obtain ⟨start, close⟩ := EMetric.cauchySeq_iff.mp small δ pos
    apply eventually_atTop.mpr
    refine ⟨start, fun n after => lt_of_le_of_lt ?_ below⟩
    unfold tail
    rw [ediam_closure]
    apply ediam_le
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact (close i (after.trans hi) j (after.trans hj)).le
  obtain ⟨point, common⟩ := intersection tail (fun _ => isClosed_closure)
    (fun n => ⟨_, member n⟩) nested shrink
  refine ⟨point, EMetric.tendsto_nhds.mpr fun ε positive => ?_⟩
  filter_upwards [shrink.eventually (gt_mem_nhds positive)] with n bound
  exact lt_of_le_of_lt (edist_le_ediam_of_mem (member n) (mem_iInter.mp common n)) bound
abbrev CantorCriterionImpliesComplete := @problem_9_3_102

abbrev p198_l43 := BaireSpace
abbrev DenseOpenIntersectionProperty := p198_l43

theorem theorem_9_3_2 [CompleteSpace X] : BaireSpace X := inferInstance
abbrev CompleteSemimetricBaire := @theorem_9_3_2

theorem theorem_9_3_6 {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    [LocallyCompactSpace Y] : BaireSpace Y := inferInstance
abbrev LocallyCompactRegularBaire := @theorem_9_3_6

theorem problem_9_3_4 [LocallyCompactSpace X] : BaireSpace X := theorem_9_3_6
abbrev LocallyCompactSemimetricBaire := @problem_9_3_4

theorem problem_9_3_2 :
    let carrier := ({0} : Set ℝ) ∪ Icc 1 2
    let G (n : ℕ) := carrier \ {x | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ x = 2 - 1 / (k:ℝ)}
    ∀ n, (G n ∩ {0} = {0}) ∧
      ∀ D : Set ℝ, D.Nonempty → D ⊆ G n ∩ {0} → D = {0} := by
  intro carrier G n
  have origin : (0:ℝ) ∈ G n := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro ⟨k, positive, _, equation⟩
    have bound : 1 / (k:ℝ) ≤ 1 := by
      exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (show (1:ℝ) ≤ k by exact_mod_cast positive)).trans (by norm_num)
    linarith
  refine ⟨inter_eq_self_of_subset_right (singleton_subset_iff.mpr origin), ?_⟩
  rintro D ⟨x, member⟩ inside
  exact Subset.antisymm (inside.trans inter_subset_right)
    (singleton_subset_iff.mpr ((show x = 0 from (inside member).2) ▸ member))
abbrev IsolatedOriginForcesEveryDisc := problem_9_3_2

theorem problem_9_3_5_counterexample :
    ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n) ∧ (G n).Nonempty) ∧
      (∀ᶠ n in atTop, Dense (G n)) ∧ ⋂ n, G n = ∅ := by
  let G : ℕ → Set ℝ := fun n => if n = 0 then Iio 0 else if n = 1 then Ioi 0 else univ
  refine ⟨G, fun n => ?_, eventually_atTop.mpr ⟨2, fun n large => ?_⟩,
    eq_empty_iff_forall_notMem.mpr ?_⟩
  · unfold G
    split_ifs
    · exact ⟨isOpen_Iio, nonempty_Iio⟩
    · exact ⟨isOpen_Ioi, nonempty_Ioi⟩
    · exact ⟨isOpen_univ, univ_nonempty⟩
  · simpa [G, show n ≠ 0 by omega, show n ≠ 1 by omega] using (dense_univ : Dense (univ : Set ℝ))
  · intro x common
    have left : x < 0 := by simpa [G] using mem_iInter.mp common 0
    have right : 0 < x := by simpa [G] using mem_iInter.mp common 1
    exact left.not_ge right.le
abbrev EventuallyDenseDoesNotRepairDisjointPrefix := problem_9_3_5_counterexample

-- The sets before the dense ones have a common point because of Errata Wilansky-057.
theorem problem_9_3_5_corrected {Y : Type*} [TopologicalSpace Y] [BaireSpace Y]
    {G : ℕ → Set Y} (opened : ∀ n, IsOpen (G n)) {N : ℕ}
    (tail : ∀ n ≥ N, Dense (G n)) (initial : (⋂ n ∈ Finset.range N, G n).Nonempty) :
    (⋂ n, G n).Nonempty := by
  have common : Dense (⋂ k : ℕ, G (N + k)) := dense_iInter_of_isOpen_nat
    (fun k => opened (N+k)) (fun k => tail _ (Nat.le_add_right N k))
  obtain ⟨x, early, late⟩ := dense_iff_inter_open.mp common _
    (isOpen_biInter_finset fun n _ => opened n) initial
  refine ⟨x, mem_iInter.mpr fun n => ?_⟩
  rcases lt_or_ge n N with before | after
  · exact mem_iInter₂.mp early n (Finset.mem_range.mpr before)
  · simpa only [Nat.add_sub_of_le after] using mem_iInter.mp late (n-N)
abbrev CommonOpenPrefixAndDenseTailIntersect := @problem_9_3_5_corrected

end Wilansky.TopologyForAnalysis.Chapter09
