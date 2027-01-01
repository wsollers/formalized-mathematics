import Copson.MetricSpaces.Chapter05.Separation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

open Set
namespace Copson.MetricSpaces.Chapter05

variable {X : Type*} [MetricSpace X] {A B C : Set X}

def s063_l27 (A : Set X) : Prop :=
  ∃ B C : Set X, B.Nonempty ∧ C.Nonempty ∧ A = B ∪ C ∧ Separated B C
abbrev DisconnectedBySeparation (A : Set X) := s063_l27 A

theorem s063_l29 {D : Set X} (cover : A = B ∪ C ∪ D)
    (parts : B.Nonempty ∧ C.Nonempty ∧ D.Nonempty)
    (apart : Separated B C ∧ Separated B D ∧ Separated C D) :
    DisconnectedBySeparation A :=
  ⟨B, C ∪ D, parts.1, parts.2.1.mono subset_union_left,
   cover.trans (union_assoc B C D), separated_union_right apart.1 apart.2.1⟩
abbrev ThreeSeparatedPartsDisconnect := @s063_l29

theorem p069_l02 (X : Type*) [MetricSpace X] :
    ¬ IsPreconnected (univ : Set X) ↔
      ∃ B C : Set X, IsClopen B ∧ IsClopen C ∧ B.Nonempty ∧ C.Nonempty ∧
        Disjoint B C ∧ univ = B ∪ C :=
  isClopen_univ.not_isPreconnected_iff
abbrev DisconnectedSpaceClopenPartition := p069_l02

theorem p069_l07 (X : Type*) [MetricSpace X] :
    PreconnectedSpace X ↔ ∀ B : Set X, IsClopen B → B.Nonempty → B = univ := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · exact fun trivialClopens B clopen inhabited =>
      (trivialClopens B clopen).resolve_left inhabited.ne_empty
  · intro full B clopen
    exact B.eq_empty_or_nonempty.imp_right (full B clopen)
abbrev NonemptyClopensExhaustSpace := p069_l07

theorem p069_l11 (clopen : IsClopen B) : IsClopen Bᶜ ∧ Separated B Bᶜ ∧ B ∪ Bᶜ = univ :=
  ⟨clopen.compl, (p068_l30 clopen.isOpen clopen.compl.isOpen).mpr disjoint_compl_right,
   union_compl_self B⟩
abbrev ClopenAndComplementSeparated := @p069_l11

theorem p069_l18 (A : Set X) :
    IsPreconnected A ↔ ∀ D : Set A, IsClopen D → D.Nonempty → D = univ :=
  isPreconnected_iff_preconnectedSpace.trans (p069_l07 A)
abbrev RelativeClopenCriterion := @p069_l18

theorem p069_l21 (A : Set X) : ¬ IsPreconnected A ↔ DisconnectedBySeparation A := by
  constructor
  · intro disconnected
    rw [isPreconnected_closed_iff] at disconnected
    simp only [not_forall, Classical.not_imp] at disconnected
    obtain ⟨F, G, closedF, closedG, cover, meetsF, meetsG, noOverlap⟩ := disconnected
    refine ⟨A ∩ F, A ∩ G, meetsF, meetsG, by rw [← inter_union_distrib_left,
      inter_eq_self_of_subset_left cover], ?_, ?_⟩
    · exact disjoint_left.mpr fun x left right =>
        noOverlap ⟨x, left.1, left.2, closure_minimal inter_subset_right closedG right⟩
    · exact disjoint_left.mpr fun x left right =>
        noOverlap ⟨x, right.1, closure_minimal inter_subset_right closedF left, right.2⟩
  · rintro ⟨B, C, ⟨b, insideB⟩, ⟨c, insideC⟩, rfl, apart⟩ connected
    obtain ⟨U, V, openU, openV, left, right, disjoint⟩ := separated_iff_neighborhoods.mp apart
    obtain ⟨x, _, inU, inV⟩ := connected U V openU openV (union_subset_union left right)
      ⟨b, Or.inl insideB, left insideB⟩ ⟨c, Or.inr insideC, right insideC⟩
    exact disjoint_left.mp disjoint inU inV
abbrev DisconnectedIffSeparatedSplit := @p069_l21

theorem s063_l32 (A : Set X) : IsPreconnected A ↔ ¬ DisconnectedBySeparation A := by
  rw [← p069_l21, not_not]
abbrev ConnectedIffNoSeparatedSplit := @s063_l32

theorem p069_l23 (cover : A = B ∪ C) (apart : Separated B C) :
    A ∩ closure B = B ∧ A ∩ closure C = C := by
  subst A
  rw [union_inter_distrib_right, union_inter_distrib_right, apart.2.symm.inter_eq,
    apart.1.inter_eq, union_empty, empty_union]
  exact ⟨inter_eq_left.mpr subset_closure, inter_eq_left.mpr subset_closure⟩
abbrev RelativeClosuresOfSeparatedParts := @p069_l23

theorem p069_l24 (cover : A = B ∪ C) (apart : Separated B C) :
    IsClopen ((Subtype.val : A → X) ⁻¹' B) ∧ IsClopen ((Subtype.val : A → X) ⁻¹' C) := by
  have neighborhoods := (separated_iff_neighborhoods.mp apart).preimage
    (continuous_subtype_val : Continuous (Subtype.val : A → X))
  have full : (Subtype.val : A → X) ⁻¹' B ∪ (Subtype.val : A → X) ⁻¹' C = univ := by
    rw [← preimage_union, ← cover]
    exact eq_univ_of_forall fun x => x.property
  have split := separated_iff_neighborhoods.mpr neighborhoods
  obtain ⟨openB, openC⟩ := s063_l09 (by rw [full]; exact isOpen_univ) split
  obtain ⟨closedB, closedC⟩ := s063_l19 (by rw [full]; exact isClosed_univ) split
  exact ⟨⟨closedB, openB⟩, ⟨closedC, openC⟩⟩
abbrev RelativeClopenParts := @p069_l24

theorem p069_l32 (A : Set X) :
    ¬ IsPreconnected A ↔
      ∃ U V, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∪ V ∧
        (A ∩ U).Nonempty ∧ (A ∩ V).Nonempty := by
  constructor
  · intro disconnected
    obtain ⟨B, C, ⟨b, left⟩, ⟨c, right⟩, rfl, apart⟩ := (p069_l21 A).mp disconnected
    obtain ⟨U, V, openU, openV, first, second, disjoint⟩ := separated_iff_neighborhoods.mp apart
    exact ⟨U, V, openU, openV, disjoint, union_subset_union first second,
      ⟨b, Or.inl left, first left⟩, ⟨c, Or.inr right, second right⟩⟩
  · rintro ⟨U, V, openU, openV, disjoint, cover, meetsU, meetsV⟩ connected
    obtain ⟨x, _, left, right⟩ := connected U V openU openV cover meetsU meetsV
    exact disjoint_left.mp disjoint left right
abbrev AmbientDisjointOpenCover := @p069_l32

def hasDisjointClosedCover (A : Set X) : Prop :=
  ∃ F G, IsClosed F ∧ IsClosed G ∧ Disjoint F G ∧ A ⊆ F ∪ G ∧
    (A ∩ F).Nonempty ∧ (A ∩ G).Nonempty

theorem p069_l36_one_way (cover : hasDisjointClosedCover A) : ¬ IsPreconnected A := by
  obtain ⟨F, G, closedF, closedG, disjoint, covers, meetsF, meetsG⟩ := cover
  intro connected
  obtain ⟨x, _, left, right⟩ :=
    isPreconnected_closed_iff.mp connected F G closedF closedG covers meetsF meetsG
  exact disjoint_left.mp disjoint left right
abbrev DisjointClosedCoverDisconnects := @p069_l36_one_way

theorem p069_l36_counterexample :
    let rays := Iio (0 : ℝ) ∪ Ioi 0
    ¬ IsPreconnected rays ∧ ¬ hasDisjointClosedCover rays := by
  dsimp only
  refine ⟨(p069_l21 _).mpr ⟨_, _, nonempty_Iio, nonempty_Ioi, rfl, p068_l18.1⟩, ?_⟩
  rintro ⟨F, G, closedF, closedG, disjoint, cover, ⟨a, _, left⟩, ⟨b, _, right⟩⟩
  have full : (univ : Set ℝ) ⊆ F ∪ G := by
    have expanded := closure_minimal cover (closedF.union closedG)
    rw [closure_union, closure_Iio, closure_Ioi] at expanded
    exact fun x _ => expanded (le_total x 0)
  exact p069_l36_one_way
    ⟨F, G, closedF, closedG, disjoint, full, ⟨a, trivial, left⟩, ⟨b, trivial, right⟩⟩
    isPreconnected_univ
abbrev PuncturedLineHasNoDisjointClosedCover := p069_l36_counterexample

-- `closed` added because of Errata Copson-020.
theorem p069_l36_corrected (closed : IsClosed A) :
    ¬ IsPreconnected A ↔ hasDisjointClosedCover A := by
  refine ⟨fun disconnected => ?_, p069_l36_one_way⟩
  obtain ⟨B, C, ⟨b, left⟩, ⟨c, right⟩, rfl, apart⟩ := (p069_l21 A).mp disconnected
  obtain ⟨closedB, closedC⟩ := s063_l19 closed apart
  exact ⟨B, C, closedB, closedC, p068_l06 apart, subset_rfl,
    ⟨b, Or.inl left, left⟩, ⟨c, Or.inr right, right⟩⟩
abbrev DisjointClosedCoverForClosedSets := @p069_l36_corrected

end Copson.MetricSpaces.Chapter05
