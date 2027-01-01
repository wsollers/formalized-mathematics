import Copson.MetricSpaces.Chapter06.Products
import Copson.MetricSpaces.Chapter02.Subsets

noncomputable section
open Set Metric Topology TopologicalSpace
namespace Copson.MetricSpaces.Chapter06
open Chapter01 Chapter02

theorem exercise_6_1 : SeparableSpace ℝ ∧ ¬ CompactSpace ℝ :=
  ⟨inferInstance, p086_l15⟩
abbrev SeparableNoncompactExample := exercise_6_1

theorem exercise_6_2 : CompleteSpace ℝ ∧ ¬ CompactSpace ℝ :=
  ⟨Chapter04.p061_l19, p086_l15⟩
abbrev CompleteNoncompactExample := exercise_6_2

abbrev exercise_6_3_metric := Chapter02.p029_l30
abbrev ExtendedPlaneDistanceFormulas := exercise_6_3_metric

theorem exercise_6_3 :
    letI : MetricSpace ExtendedPlane := metricOfLaws Chapter02.p029_l34
    CompactSpace ExtendedPlane := by
  letI : MetricSpace ExtendedPlane := metricOfLaws Chapter02.p029_l34
  have preserves : Isometry spherePoint := isometry_iff_dist_eq.mpr fun _ _ => rfl
  apply isCompact_univ_iff.mp
  apply preserves.isEmbedding.isInducing.isCompact_iff.mpr
  rw [image_univ, Chapter01.p006_l10]
  simpa only [sphere, dist_zero_right] using
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
abbrev ChordalExtendedPlaneCompact := exercise_6_3

universe u
variable {X : Type u} [MetricSpace X] {A B : Set X}

theorem exercise_6_4_i (first : IsCompact A) (second : IsCompact B) : IsCompact (A ∪ B) :=
  first.union second
abbrev CompactUnion := @exercise_6_4_i

theorem exercise_6_4_ii (first : IsCompact A) (second : IsCompact B) : IsCompact (A ∩ B) :=
  first.inter_right second.isClosed
abbrev CompactIntersection := @exercise_6_4_ii

private lemma minimizeSetDistance (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty)
    (compact : IsCompact B) : ∃ b ∈ B, SetDistance A B = infDist b A := by
  obtain ⟨b, member, least⟩ :=
    compact.exists_isMinOn inhabitedB (continuous_infDist_pt (s := A)).continuousOn
  have infimum := Chapter02.p027_l29_corrected inhabitedA inhabitedB
  refine ⟨b, member, le_antisymm ((le_infDist inhabitedA).mpr ?_) (infimum.2 ?_)⟩
  · intro a inA
    rw [dist_comm]
    exact infimum.1 ⟨a, inA, b, member, rfl⟩
  · rintro _ ⟨a, inA, y, inB, rfl⟩
    rw [dist_comm]
    exact (least inB).trans (infDist_le_dist_of_mem inA)

theorem exercise_6_5 (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty)
    (compact : IsCompact B) : SetDistance A B = 0 ↔ (closure A ∩ B).Nonempty := by
  obtain ⟨b, inB, same⟩ := minimizeSetDistance inhabitedA inhabitedB compact
  constructor
  · intro zero
    exact ⟨b, (mem_closure_iff_infDist_zero inhabitedA).mpr (same.symm.trans zero), inB⟩
  · rintro ⟨y, adherent, member⟩
    have infimum := Chapter02.p027_l29_corrected inhabitedA inhabitedB
    have upper : SetDistance A B ≤ infDist y A := by
      apply (le_infDist inhabitedA).mpr
      intro a inA
      rw [dist_comm]
      exact infimum.1 ⟨a, inA, y, member, rfl⟩
    exact le_antisymm (upper.trans_eq (infDist_zero_of_mem_closure adherent))
      (infimum.2 (Chapter02.p027_l26 _ _))
abbrev ZeroSetDistanceIffClosureMeetsCompact := @exercise_6_5

theorem exercise_6_6 (compact : IsCompact A) (inhabited : A.Nonempty) {b : X}
    (_outside : b ∈ Aᶜ) : ∃ a ∈ A, dist a b = SetDistance A {b} := by
  obtain ⟨a, member, minimum⟩ := compact.exists_infDist_eq_dist inhabited b
  exact ⟨a, member, by rw [Chapter02.p028_l02, Chapter02.p028_l08, minimum, dist_comm]⟩
abbrev NearestCompactPoint := @exercise_6_6

theorem exercise_6_7 (compact : IsCompact A) (inhabited : A.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ A, dist x y = (Diameter A).toReal ∧ edist x y = Diameter A := by
  obtain ⟨⟨x, y⟩, ⟨left, right⟩, maximal⟩ :=
    (compact.prod compact).exists_isMaxOn (inhabited.prod inhabited) continuous_dist.continuousOn
  have greatest : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ dist x y :=
    fun a inA b inB => maximal (show (a, b) ∈ A ×ˢ A from ⟨inA, inB⟩)
  refine ⟨x, left, y, right, le_antisymm (dist_le_diam_of_mem compact.isBounded left right)
    (diam_le_of_forall_dist_le_of_nonempty inhabited greatest), ?_⟩
  exact le_antisymm (edist_le_ediam_of_mem left right) (ediam_le fun a inA b inB => by
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (greatest a inA b inB))
abbrev CompactDiameterAttained := @exercise_6_7

theorem exercise_6_8_i (first : IsCompact A) (second : IsCompact B)
    (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty) (apart : Disjoint A B) :
    0 < SetDistance A B := by
  have lower := (Chapter02.p027_l29_corrected inhabitedA inhabitedB).2 (Chapter02.p027_l26 _ _)
  refine lt_of_le_of_ne lower fun zero => ?_
  obtain ⟨x, inClosure, inB⟩ := (exercise_6_5 inhabitedA inhabitedB second).mp zero.symm
  rw [first.isClosed.closure_eq] at inClosure
  exact disjoint_left.mp apart inClosure inB
abbrev DisjointCompactsPositiveDistance := @exercise_6_8_i

-- `⊆` instead of `⊂` because of Errata Copson-003.
theorem exercise_6_8_ii_corrected (first : IsCompact A) (second : IsCompact B)
    (apart : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  normal_separation first.isClosed second.isClosed apart
abbrev DisjointOpenNeighborhoods := @exercise_6_8_ii_corrected

theorem exercise_6_8_ii_strict (first : IsCompact A) (second : IsCompact B)
    (apart : Disjoint A B) :
    (∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊂ U ∧ B ⊂ V ∧ Disjoint U V) ↔
      ∃ x ∉ A ∪ B, ∃ y ∉ A ∪ B, x ≠ y := by
  constructor
  · rintro ⟨U, V, _, _, left, right, separate⟩
    obtain ⟨x, inU, outsideA⟩ := not_subset.mp left.2
    obtain ⟨y, inV, outsideB⟩ := not_subset.mp right.2
    have disjoint := disjoint_left.mp separate
    exact ⟨x, fun inUnion => disjoint inU (right.1 (Or.resolve_left inUnion outsideA)),
      y, fun inUnion => disjoint (left.1 (Or.resolve_right inUnion outsideB)) inV,
      fun same => disjoint (same ▸ inU) inV⟩
  · rintro ⟨x, outsideX, y, outsideY, different⟩
    have enlarged : Disjoint (insert x A) (insert y B) := by
      apply disjoint_left.mpr
      rintro point (rfl | insideA) (same | insideB)
      · exact different same
      · exact outsideX (Or.inr insideB)
      · exact outsideY (Or.inl (same ▸ insideA))
      · exact disjoint_left.mp apart insideA insideB
    obtain ⟨U, V, openedU, openedV, left, right, separated⟩ :=
      exercise_6_8_ii_corrected (first.insert x) (second.insert y) enlarged
    exact ⟨U, V, openedU, openedV, ⟨(subset_insert _ _).trans left,
      fun reverse => outsideX (Or.inl (reverse (left (mem_insert _ _))))⟩,
      ⟨(subset_insert _ _).trans right,
        fun reverse => outsideY (Or.inr (reverse (right (mem_insert _ _))))⟩, separated⟩
abbrev StrictNeighborhoodsIffTwoSparePoints := @exercise_6_8_ii_strict

abbrev TwoIntervals := (Icc (0 : ℝ) 1 ∪ Icc 2 3 : Set ℝ)

theorem exercise_6_8_ii_counterexample :
    ∃ A B : Set TwoIntervals, A.Infinite ∧ B.Infinite ∧ IsCompact A ∧ IsCompact B ∧
      Disjoint A B ∧ ¬ ∃ U V : Set TwoIntervals,
        IsOpen U ∧ IsOpen V ∧ A ⊂ U ∧ B ⊂ V ∧ Disjoint U V := by
  letI : CompactSpace TwoIntervals := isCompact_iff_compactSpace.mp
    (isCompact_Icc.union isCompact_Icc)
  let A : Set TwoIntervals := Subtype.val ⁻¹' Icc (0 : ℝ) 1
  let B : Set TwoIntervals := Subtype.val ⁻¹' Icc (2 : ℝ) 3
  have first : IsCompact A := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  have second : IsCompact B := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  have apart : Disjoint A B := disjoint_left.mpr fun _ left right =>
    (by norm_num : ¬ (2 : ℝ) ≤ 1) (right.1.trans left.2)
  refine ⟨A, B, ?_, ?_, first, second, apart, ?_⟩
  · intro finite
    exact (Icc_infinite (by norm_num : (0 : ℝ) < 1)) ((finite.image Subtype.val).subset
      fun x member => ⟨⟨x, Or.inl member⟩, member, rfl⟩)
  · intro finite
    exact (Icc_infinite (by norm_num : (2 : ℝ) < 3)) ((finite.image Subtype.val).subset
      fun x member => ⟨⟨x, Or.inr member⟩, member, rfl⟩)
  · intro strict
    obtain ⟨x, outside, _⟩ := (exercise_6_8_ii_strict first second apart).mp strict
    exact outside x.property
abbrev CompactPartitionPreventsStrictEnlargement := exercise_6_8_ii_counterexample

theorem exercise_6_9 : CompactSpace X ↔ ∀ (I : Type u) [Infinite I] (family : I → Set X),
    (∀ i, IsClosed (family i)) → (⋂ i, family i) = ∅ →
      ∃ selected : Finset I, (⋂ i ∈ selected, family i) = ∅ := by
  rw [p084_l18]
  constructor
  · intro intersection I infinite family closed empty
    by_contra! never
    exact (intersection I family closed never).ne_empty empty
  · intro finiteWitness I infinite family closed finite
    by_contra none
    obtain ⟨selected, empty⟩ := finiteWitness I family closed (not_nonempty_iff_eq_empty.mp none)
    exact (finite selected).ne_empty empty
abbrev EmptyIntersectionHasFiniteWitness := @exercise_6_9

theorem exercise_6_10 {ι : Type*} [Infinite ι] {family : ι → Set X}
    (closed : ∀ i, IsClosed (family i)) (finite : FiniteIntersectionProperty family)
    (index : ι) (compact : IsCompact (family index)) : (⋂ i, family i).Nonempty := by
  classical
  refine (compact.inter_iInter_nonempty family closed ?_).mono inter_subset_right
  intro selected
  obtain ⟨x, member⟩ := finite (insert index selected)
  exact ⟨x, mem_iInter₂.mp member index (Finset.mem_insert_self _ _),
    mem_iInter₂.mpr fun i inside => mem_iInter₂.mp member i (Finset.mem_insert_of_mem inside)⟩
abbrev OneCompactMemberSuffices := @exercise_6_10

theorem exercise_6_11 [SeparableSpace X] {ι : Type*} [Infinite ι] {family : ι → Set X}
    (cover : OpenCover family) : ∃ selected : Set ι, selected.Countable ∧
      univ ⊆ ⋃ i ∈ selected, family i :=
  isLindelof_univ.elim_countable_subcover family cover.1 cover.2
abbrev CountableSubcoverInSeparableSpace := @exercise_6_11

theorem exercise_6_12 [SeparableSpace X] (select : ∀ family : ℕ → Set X, OpenCover family →
    ∃ chosen : Finset ℕ, univ ⊆ ⋃ i ∈ chosen, family i) : CompactSpace X := by
  have countablyCompact : IsCountablyCompact (univ : Set X) :=
    isCountablyCompact_iff_countable_open_cover.mpr fun family opened covers =>
      select family ⟨opened, covers⟩
  exact isCompact_univ_iff.mp (isLindelof_univ.isCompact countablyCompact)
abbrev CountableCoverTestForSeparableSpaces := @exercise_6_12

end Copson.MetricSpaces.Chapter06
