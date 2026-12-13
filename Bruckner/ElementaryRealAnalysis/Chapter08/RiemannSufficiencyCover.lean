import Bruckner.ElementaryRealAnalysis.Chapter06.NullCovers
import Bruckner.ElementaryRealAnalysis.Chapter06.OscillationCore
import Bruckner.ElementaryRealAnalysis.Chapter08.TaggedSums
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! §8.6.3, PDF 541–542. A Lebesgue number for the exceptional cover
and the small-oscillation neighborhoods works for *every* fine partition.
We test closed cells, but count lengths by their disjoint interiors. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04 MeasureTheory
open Chapter06 (IsNullSet OscillationOn OscillationWithin)
open scoped ENNReal

noncomputable section

abbrev p541_l19 (f : ℝ → ℝ) (a b η : ℝ) : Set ℝ :=
  Icc a b ∩ {z | ENNReal.ofReal η ≤ OscillationWithin f (Icc a b) z}

abbrev RiemannExceptionalSet := p541_l19

variable {a b η ρ : ℝ} {f : ℝ → ℝ}

theorem p541_l22 (hη : 0 < η)
    (hn : IsNullSet {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}) :
    IsClosed (RiemannExceptionalSet f a b η) ∧
      RiemannExceptionalSet f a b η ⊆ {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z} ∧
      IsNullSet (RiemannExceptionalSet f a b η) := by
  have hs : RiemannExceptionalSet f a b η ⊆
      {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z} := by
    rintro z ⟨hz, hosc⟩
    exact ⟨hz, fun hc => (ENNReal.ofReal_pos.mpr hη).not_ge
      (le_trans hosc (Chapter06.p400_l20 hc).le)⟩
  exact ⟨(Chapter06.theorem_6_27_relative f isClosed_Icc (ENNReal.ofReal η)).2.2, hs,
    (Chapter06.definition_6_30_iff _).mpr
      (measure_mono_null hs ((Chapter06.definition_6_30_iff _).mp hn))⟩

abbrev LargeOscillationFormsAClosedNullSubset := @p541_l22

private theorem distinctChoices {ι : Type} (C : ι → Set ℝ) (hC : ∀ i, (C i).Infinite)
    (S : Set ι) (hS : S.Finite) :
    ∃ w : ι → ℝ, InjOn w S ∧ ∀ i ∈ S, w i ∈ C i := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i S hi hS ih =>
    obtain ⟨w, hw, hm⟩ := ih
    obtain ⟨z, hz, hn⟩ := (hC i).exists_notMem_finite (hS.image w)
    let v (j : ι) := if j = i then z else w j
    have hvi : v i = z := if_pos rfl
    have hv (j : ι) (hj : j ∈ S) : v j = w j :=
      if_neg (show j ≠ i from fun e => hi (e ▸ hj))
    refine ⟨v, (injOn_insert hi).mpr ⟨?_, ?_⟩, ?_⟩
    · intro j hj k hk he
      rw [hv j hj, hv k hk] at he
      exact hw hj hk he
    · rintro ⟨j, hj, he⟩
      exact hn ⟨j, hj, (hv j hj).symm.trans (he.trans hvi)⟩
    · intro j hj
      rcases mem_insert_iff.mp hj with rfl | hj
      · rwa [hvi]
      · rw [hv j hj]
        exact hm j hj

/-- Reserve two thirds of the budget so that each endpoint can be pushed
out by less than one original width, avoiding all earlier endpoints. -/
theorem p541_l23 {E : Set ℝ} (hE : IsCompact E) (hn : IsNullSet E) (hρ : 0 < ρ) :
    ∃ (N : ℕ) (u v : Fin N → ℝ), (∀ i, u i < v i) ∧
      E ⊆ (⋃ i, Ioo (u i) (v i)) ∧ (∑ i, (v i - u i)) < ρ ∧
      Function.Injective u ∧ Function.Injective v ∧ Disjoint (range u) (range v) := by
  obtain ⟨N, l, r, hlr, hcov, hlen⟩ :=
    Chapter06.smallFiniteCovers_of_compact hE hn (ρ / 3) (by positivity)
  let C : Fin N ⊕ Fin N → Set ℝ := Sum.elim
    (fun i => Ioo (l i - (r i - l i)) (l i)) (fun i => Ioo (r i) (r i + (r i - l i)))
  have hC : ∀ i, (C i).Infinite := by
    rintro (i | i)
    · exact Ioo_infinite (sub_lt_self _ (sub_pos.mpr (hlr i)))
    · exact Ioo_infinite (lt_add_of_pos_right _ (sub_pos.mpr (hlr i)))
  obtain ⟨w, hinj, hw⟩ := distinctChoices C hC univ finite_univ
  have hw' := injOn_univ.mp hinj
  let u (i : Fin N) := w (Sum.inl i)
  let v (i : Fin N) := w (Sum.inr i)
  have hu (i) : u i ∈ Ioo (l i - (r i - l i)) (l i) := hw (Sum.inl i) (mem_univ _)
  have hv (i) : v i ∈ Ioo (r i) (r i + (r i - l i)) := hw (Sum.inr i) (mem_univ _)
  refine ⟨N, u, v, fun i => (hu i).2.trans ((hlr i).trans (hv i).1),
    hcov.trans (iUnion_mono fun i => Ioo_subset_Ioo (hu i).2.le (hv i).1.le), ?_,
    fun _ _ he => Sum.inl.inj (hw' he), fun _ _ he => Sum.inr.inj (hw' he), ?_⟩
  · calc
      (∑ i, (v i - u i)) ≤ ∑ i, 3 * (r i - l i) :=
        Finset.sum_le_sum fun i _ => by linarith [(hu i).1, (hv i).2]
      _ < ρ := by rw [← Finset.mul_sum]; linarith
  · apply disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    have h : (Sum.inr j : Fin N ⊕ Fin N) = Sum.inl i := hw' he
    cases h

abbrev ShortFiniteCoverWithDistinctEndpoints := @p541_l23

theorem p541_l26 {U : Set ℝ} (ho : IsOpen U) (hc : RiemannExceptionalSet f a b η ⊆ U) :
    ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, v - u < δ → ¬ Icc u v ⊆ U →
      Disjoint (Icc u v) (RiemannExceptionalSet f a b η) ∧
      OscillationOn f (Icc u v) < ENNReal.ofReal η := by
  let E := RiemannExceptionalSet f a b η
  have hE : IsClosed E := (Chapter06.theorem_6_27_relative f isClosed_Icc (ENNReal.ofReal η)).2.2
  let C := {V : Set ℝ | IsOpen V ∧ (V ⊆ U ∨
    (Disjoint V E ∧ OscillationOn f (Icc a b ∩ V) < ENNReal.ofReal η))}
  have hcov : Icc a b ⊆ ⋃₀ C := by
    intro z hz
    by_cases he : z ∈ E
    · exact mem_sUnion.mpr ⟨U, ⟨ho, Or.inl (Subset.refl _)⟩, hc he⟩
    have hlt : OscillationWithin f (Icc a b) z < ENNReal.ofReal η :=
      lt_of_not_ge (fun h => he ⟨hz, h⟩)
    obtain ⟨r, hr, hsmall⟩ := Chapter06.OscillationBounds.interval_lt_iff.mp hlt
    refine mem_sUnion.mpr ⟨Ioo (z - r) (z + r) ∩ Eᶜ,
      ⟨isOpen_Ioo.inter hE.isOpen_compl, Or.inr ⟨?_, ?_⟩⟩,
      Chapter06.OscillationBounds.center_mem z hr, he⟩
    · exact disjoint_left.mpr fun _ h h' => h.2 h'
    · exact (Metric.ediam_mono (image_mono (inter_subset_inter_right (Icc a b)
        inter_subset_left))).trans_lt hsmall
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric_sUnion (c := C) isCompact_Icc
    (fun _ hV => hV.1) hcov
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv hlen hnot
  obtain ⟨V, hV, hs⟩ := h u hu
  have hsub : Icc u v ⊆ V := by
    intro z hz
    apply hs
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact (sub_le_sub hz.2 le_rfl).trans_lt hlen
  rcases hV.2 with hU | ⟨hd, hsmall⟩
  · exact (hnot (hsub.trans hU)).elim
  · exact ⟨hd.mono_left hsub, (Metric.ediam_mono
      (image_mono (subset_inter (Icc_subset_Icc hu.1 hv.2) hsub))).trans_lt hsmall⟩

abbrev UniformControlOfCellsOutsideExceptionalCover := @p541_l26

theorem widthsInOpenCover {n : ℕ} {x : ℕ → ℝ} {S : Finset ℕ} {U : Set ℝ}
    (hp : IntervalPartition a b n x) (hS : S ⊆ Finset.range n)
    (hs : ∀ i ∈ S, Icc (x i) (x (i + 1)) ⊆ U) :
    ENNReal.ofReal (∑ i ∈ S, (x (i + 1) - x i)) ≤ volume U := by
  let F (i : ℕ) := Ioo (x i) (x (i + 1))
  have hi {i : ℕ} (h : i ∈ S) : i < n := Finset.mem_range.mp (hS h)
  have hd : (↑S : Set ℕ).PairwiseDisjoint F := by
    intro i hiS j hjS hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (p268_l06 hp).2 i j h (hi hjS)
    · exact ((p268_l06 hp).2 j i h (hi hiS)).symm
  have hsub : (⋃ i ∈ S, F i) ⊆ U := by
    intro z hz
    obtain ⟨i, hiS, hzi⟩ := mem_iUnion₂.mp hz
    exact hs i hiS (Ioo_subset_Icc_self hzi)
  calc
    _ = ∑ i ∈ S, volume (F i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i h => sub_nonneg.mpr (hp.2.2.2 i (hi h)).le)]
      simp only [F, Real.volume_Ioo]
    _ = volume (⋃ i ∈ S, F i) :=
      (measure_biUnion_finset hd (fun _ _ => measurableSet_Ioo)).symm
    _ ≤ volume U := measure_mono hsub

theorem p541_l29 (hη : 0 < η) (hρ : 0 < ρ)
    (hn : IsNullSet {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}) :
    ∃ δ > 0, ∀ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x → MeshBelow n x δ →
      ∃ S : Finset ℕ, S ⊆ Finset.range n ∧
        RiemannExceptionalSet f a b η ⊆ (⋃ i ∈ S, Icc (x i) (x (i + 1))) ∧
        (∑ i ∈ S, (x (i + 1) - x i)) < ρ ∧
        ∀ i < n, i ∉ S → Disjoint (Icc (x i) (x (i + 1))) (RiemannExceptionalSet f a b η) ∧
          OscillationOn f (Icc (x i) (x (i + 1))) < ENNReal.ofReal η := by
  classical
  obtain ⟨hcl, _, hnull⟩ := p541_l22 hη hn
  have hcomp := isCompact_Icc.of_isClosed_subset hcl
    (show RiemannExceptionalSet f a b η ⊆ Icc a b from inter_subset_left)
  obtain ⟨N, u, v, huv, hcov, hlen, _⟩ := p541_l23 hcomp hnull hρ
  let U := ⋃ i, Ioo (u i) (v i)
  have hvol : volume U < ENNReal.ofReal ρ := by
    calc
      volume U ≤ ∑ i, volume (Ioo (u i) (v i)) := measure_iUnion_fintype_le volume _
      _ = ENNReal.ofReal (∑ i, (v i - u i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (huv i).le)]
        simp only [Real.volume_Ioo]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hlen
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  obtain ⟨δ, hδ, h⟩ := p541_l26 ho hcov
  refine ⟨δ, hδ, ?_⟩
  intro n x hp hm
  let S := (Finset.range n).filter fun i => Icc (x i) (x (i + 1)) ⊆ U
  have hS : S ⊆ Finset.range n := Finset.filter_subset _ _
  have hgood (i : ℕ) (hi : i < n) (hiS : i ∉ S) :=
    h _ (cellSubset hp hi (leftTags hp i hi)) _ (cellSubset hp hi (rightTags hp i hi))
      (hm i hi) (fun hsub => hiS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hsub⟩))
  refine ⟨S, hS, ?_, ?_, hgood⟩
  · intro z hz
    have hz' : z ∈ Icc a b := hz.1
    rw [(p268_l06 hp).1] at hz'
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz'
    have hiS : i ∈ S := by
      by_contra hnot
      exact disjoint_left.mp (hgood i hi hnot).1 hzi hz
    exact mem_iUnion₂.mpr ⟨i, hiS, hzi⟩
  · have hlen' := widthsInOpenCover (U := U) hp hS
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp (hlen'.trans_lt hvol)

abbrev FinePartitionsSplitIntoShortExceptionalAndSmallOscillationCells := @p541_l29

end

end Bruckner.ElementaryRealAnalysis.Chapter08
