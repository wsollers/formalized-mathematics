import Tao.Analysis2.Chapter02.TopologicalSets

/-! Exercises 2.5.12–13 and 2.5.16. Compactness from open covers (PDF 52). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology
open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X}

theorem topCompactClosed (hh : Hausdorff X) (hc : TopologicallyCompact K) :
    TopologicallyClosed K := by
  apply (exercise_2_5_10_open _).mpr
  intro x hx
  have hex (y : K) : ∃ V W, OpenNeighborhood x V ∧
      OpenNeighborhood y.val W ∧ V ∩ W = ∅ :=
    hh x y.val (fun h => hx (h.symm ▸ y.property))
  choose V W hv hw hd using hex
  have hcover : K ⊆ ⋃ y, W y := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(hw ⟨y,hy⟩).2⟩
  obtain ⟨F,hF⟩ := ((topCompactBridge _).mp hc).elim_finite_subcover W (fun y => (hw y).1) hcover
  refine ⟨⋂ y ∈ F, V y, ⟨isOpen_biInter_finset (fun y _ => (hv y).1),
    mem_iInter₂.mpr (fun y _ => (hv y).2)⟩, ?_⟩
  intro z hz hzk
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hF hzk)
  exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr (hd y)) (mem_iInter₂.mp hz y hy) hm

theorem exercise_2_5_12 (hh : Hausdorff X) (A : ℕ → Set X)
    (hc : ∀ n, TopologicallyCompact (A n)) (hn : ∀ n, (A n).Nonempty)
    (ha : Antitone A) : (⋂ n, A n).Nonempty := by
  by_contra hempty
  have hcover : A 0 ⊆ ⋃ n, (A n)ᶜ := by
    intro x _
    by_contra hx
    exact hempty ⟨x, mem_iInter.mpr fun i => by_contra fun h => hx (mem_iUnion.mpr ⟨i,h⟩)⟩
  obtain ⟨F,hF⟩ := ((topCompactBridge _).mp (hc 0)).elim_finite_subcover _
    (fun n => topCompactClosed hh (hc n)) hcover
  obtain ⟨x,hx⟩ := hn (F.sup id)
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hF (ha (Nat.zero_le _) hx))
  exact hm (ha (Finset.le_sup (f := id) hi) hx)

abbrev HausdorffNestedIntersection := @exercise_2_5_12

theorem exercise_2_5_13_a (hh : Hausdorff X) (hc : TopologicallyCompact K)
    {E : Set X} (he : E ⊆ K) : TopologicallyCompact E ↔ TopologicallyClosed E := by
  refine ⟨topCompactClosed hh, fun ho => (topCompactBridge _).mpr ?_⟩
  apply isCompact_iff_finite_subcover.mpr
  intro ι V hv hcover
  rcases E.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨∅, empty_subset _⟩
  obtain ⟨i,_⟩ := mem_iUnion.mp (hcover hx)
  let W := fun i => V i ∪ Eᶜ
  have hw : K ⊆ ⋃ i, W i := by
    intro y _
    by_cases hy : y ∈ E
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hy)
      exact mem_iUnion.mpr ⟨j,Or.inl hj⟩
    · exact mem_iUnion.mpr ⟨i,Or.inr hy⟩
  obtain ⟨F,hF⟩ := ((topCompactBridge _).mp hc).elim_finite_subcover W
    (fun i => (hv i).union ho) hw
  refine ⟨F, fun y hy => ?_⟩
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hF (he hy))
  exact mem_iUnion₂.mpr ⟨j,hj,h.resolve_right (fun h' => h' hy)⟩

abbrev HausdorffCompactSubsetCriterion := @exercise_2_5_13_a

theorem exercise_2_5_13_b {ι : Type*} [Finite ι] (A : ι → Set X)
    (h : ∀ i, TopologicallyCompact (A i)) : TopologicallyCompact (⋃ i, A i) := by
  letI := Fintype.ofFinite ι
  apply (topCompactBridge _).mpr
  apply isCompact_iff_finite_subcover.mpr
  intro J V ho hcover
  choose F hF using fun i => ((topCompactBridge _).mp (h i)).elim_finite_subcover V ho
    ((subset_iUnion A i).trans hcover)
  refine ⟨Finset.univ.biUnion F, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp (hF i hi)
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩,hm⟩

abbrev TopologicalFiniteUnionCompact := @exercise_2_5_13_b

theorem exercise_2_5_13_c (hf : K.Finite) : TopologicallyCompact K := by
  letI := hf.fintype
  apply (topCompactBridge _).mpr
  apply isCompact_iff_finite_subcover.mpr
  intro ι V _ hcover
  choose i hi using fun x : K => mem_iUnion.mp (hcover x.property)
  exact ⟨Finset.univ.image i, fun x hx => mem_iUnion₂.mpr ⟨i ⟨x,hx⟩,
    Finset.mem_image_of_mem i (Finset.mem_univ _),hi ⟨x,hx⟩⟩⟩

abbrev TopologicalFiniteSetCompact := @exercise_2_5_13_c

theorem exercise_2_5_16_image {f : X → Y} (hf : TopologicallyContinuous f)
    (hc : TopologicallyCompact K) : TopologicallyCompact (f '' K) := by
  apply (topCompactBridge _).mpr
  apply isCompact_iff_finite_subcover.mpr
  intro ι V ho hcover
  have he : K ⊆ ⋃ i, f ⁻¹' V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (mem_image_of_mem _ hx))
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨F,hF⟩ := ((topCompactBridge _).mp hc).elim_finite_subcover _
    (fun i => (p050_l16 f).mp hf _ (ho i)) he
  refine ⟨F, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hF hx)
  exact mem_iUnion₂.mpr ⟨i,hi,hm⟩

abbrev TopologicalCompactImage := @exercise_2_5_16_image
abbrev p050_l24 := @exercise_2_5_16_image
abbrev CompactImageWithoutMetric := @p050_l24

theorem compactRealBound {S : Set ℝ} (hc : TopologicallyCompact S) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, |x| ≤ M := by
  let V := fun r : ℝ => Ioo (-r) r
  have ho : S ⊆ ⋃ r, V r := fun x _ => mem_iUnion.mpr ⟨|x| + 1,abs_lt.mp (lt_add_one _)⟩
  obtain ⟨F,hF⟩ := ((topCompactBridge _).mp hc).elim_finite_subcover V (fun _ => isOpen_Ioo) ho
  obtain ⟨M,hM⟩ := F.finite_toSet.bddAbove
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx => ?_⟩
  obtain ⟨r,hr,ht⟩ := mem_iUnion₂.mp (hF hx)
  exact (abs_lt.mpr ht).le.trans ((hM hr).trans (le_max_right ..))

theorem compactRealMaximum {S : Set ℝ} (hc : TopologicallyCompact S) (hn : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, y ≤ x := by
  obtain ⟨M,_,hb⟩ := compactRealBound hc
  have hu : BddAbove S := ⟨M, fun y hy => (le_abs_self _).trans (hb y hy)⟩
  have hclosed := topCompactClosed (exercise_2_5_4_metric ℝ) hc
  refine ⟨sSup S, (exercise_2_5_10_closed _).mp hclosed ?_, fun _ hy => le_csSup hu hy⟩
  intro V hv
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.1.mem_nhds hv.2)
  obtain ⟨x,hx,hax⟩ := exists_lt_of_lt_csSup hn hab.1
  exact ⟨x, hs ⟨hax,(le_csSup hu hx).trans_lt hab.2⟩, hx⟩

theorem exercise_2_5_16_extrema {f : X → ℝ} (hf : TopologicallyContinuous f)
    (hc : TopologicallyCompact K) :
    (∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, |f x| ≤ M) ∧ (K.Nonempty →
      (∃ x ∈ K, ∀ y ∈ K, f y ≤ f x) ∧ ∃ x ∈ K, ∀ y ∈ K, f x ≤ f y) := by
  have hi : TopologicallyCompact (f '' K) := exercise_2_5_16_image hf hc
  obtain ⟨M,hM,hb⟩ := compactRealBound hi
  refine ⟨⟨M,hM,fun x hx => hb _ (mem_image_of_mem _ hx)⟩, fun hn => ?_⟩
  have hg := (topContinuousBridge (fun x => -f x)).mpr ((topContinuousBridge _).mp hf).neg
  obtain ⟨_,⟨a,ha,rfl⟩,hmax⟩ := compactRealMaximum hi (hn.image f)
  obtain ⟨_,⟨b,hb,rfl⟩,hmin⟩ := compactRealMaximum (exercise_2_5_16_image hg hc) (hn.image _)
  exact ⟨⟨a,ha,fun y hy => hmax _ (mem_image_of_mem _ hy)⟩,
    b,hb,fun y hy => neg_le_neg_iff.mp (hmin _ (mem_image_of_mem _ hy))⟩

abbrev TopologicalExtremumPrinciple := @exercise_2_5_16_extrema
abbrev p050_l25 := @exercise_2_5_16_extrema
abbrev ExtremaWithoutMetric := @p050_l25

end

end Tao.Analysis2.Chapter02
