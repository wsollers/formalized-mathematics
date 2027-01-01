import OSearcoid.MetricSpaces.Chapter03.Closure

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set

variable {X : Type*} [MetricSpace X] {A B S : Set X}

theorem theorem_3_7_1_i (included : A ⊆ B) : closure A ⊆ closure B := closure_mono included
abbrev ClosurePreservesInclusion := @theorem_3_7_1_i

theorem theorem_3_7_1_ii (included : A ⊆ B) : interior A ⊆ interior B := interior_mono included
abbrev InteriorPreservesInclusion := @theorem_3_7_1_ii

theorem p066_l41 (S : Set X) :
    IsLeast {A : Set X | S ⊆ A ∧ Boundary A ⊆ A} (closure S) ∧
    IsGreatest {A : Set X | A ⊆ S ∧ Disjoint (Boundary A) A} (interior S) :=
  ⟨⟨⟨subset_closure, isClosed_closure.frontier_subset⟩,
      fun _ valid => closure_minimal valid.1 (frontier_subset_iff_isClosed.mp valid.2)⟩,
    ⟨⟨interior_subset, disjoint_frontier_iff_isOpen.mpr isOpen_interior⟩,
      fun _ valid => interior_maximal valid.1 (disjoint_frontier_iff_isOpen.mp valid.2)⟩⟩
abbrev LeastBoundaryContainingAndGreatestBoundaryAvoiding := @p066_l41

theorem theorem_3_7_2_i (S : Set X) : Boundary (closure S) ⊆ closure S :=
  isClosed_closure.frontier_subset
abbrev ClosureContainsOwnBoundary := @theorem_3_7_2_i

theorem theorem_3_7_2_ii (S : Set X) : Boundary (interior S) ∩ interior S = ∅ := by
  rw [inter_comm]; exact isOpen_interior.inter_frontier_eq
abbrev InteriorAvoidsOwnBoundary := @theorem_3_7_2_ii

theorem theorem_3_7_2_iii (S : Set X) : closure (closure S) = closure S := closure_closure
abbrev ClosureIdempotent := @theorem_3_7_2_iii

theorem theorem_3_7_2_iv (S : Set X) : interior (interior S) = interior S := interior_interior
abbrev InteriorIdempotent := @theorem_3_7_2_iv

theorem corollary_3_7_3_i (lower : S ⊆ A) (upper : A ⊆ closure S) : closure A = closure S :=
  Subset.antisymm (closure_minimal upper isClosed_closure) (closure_mono lower)
abbrev AddingBoundaryPreservesClosure := @corollary_3_7_3_i

theorem corollary_3_7_3_ii (lower : interior S ⊆ A) (upper : A ⊆ S) : interior A = interior S :=
  Subset.antisymm (interior_mono upper) (interior_maximal lower isOpen_interior)
abbrev RemovingBoundaryPreservesInterior := @corollary_3_7_3_ii

theorem p067_l34 (A : Set ℝ) : interior rationalLine ⊆ A ∧ A ⊆ closure rationalLine := by
  rw [example_3_6_3.2.2.1, example_3_6_3.1]
  exact ⟨empty_subset _, subset_univ _⟩
abbrev EveryRealSetBetweenRationalExtremes := p067_l34

-- `first` and `second` ask for nondegenerate intervals because of Errata OSearcoid-005.
theorem p067_l35 {A : Set ℝ} {a b c d : ℝ} (first : a < b) (second : c < d)
    (inSet : Ioo a b ⊆ A) (inComplement : Ioo c d ⊆ Aᶜ) :
    interior A ≠ ∅ ∧ closure A ≠ univ := by
  have filled := (nonempty_Ioo.mpr first).mono (interior_maximal inSet isOpen_Ioo)
  have omitted := (nonempty_Ioo.mpr second).mono (interior_maximal inComplement isOpen_Ioo)
  rw [interior_compl] at omitted
  exact ⟨filled.ne_empty, fun full => by simp [full] at omitted⟩
abbrev IntervalsOnBothSidesForceBothChanges := @p067_l35

theorem p067_l35_counterexample :
    Icc (0:ℝ) 0 ⊆ rationalLine ∧ (∃ t : ℝ, Icc t t ⊆ rationalLineᶜ) ∧
    interior rationalLine = ∅ ∧ closure rationalLine = univ := by
  obtain ⟨x, irrational⟩ := dense_irrational.nonempty
  exact ⟨by rw [Icc_self, singleton_subset_iff]; exact ⟨0, by simp⟩,
    ⟨x, by rw [Icc_self, singleton_subset_iff]; exact irrational⟩,
    example_3_6_3.2.2.1, example_3_6_3.1⟩
abbrev SingletonIntervalsDoNotForceChange := p067_l35_counterexample

theorem question_3_7_4 :
    ∃ A : Set ℝ, interior rationalLine ⊆ A ∧ A ⊆ closure rationalLine ∧
      closure A ≠ closure rationalLine ∧ interior A ≠ interior rationalLine := by
  have changed := p067_l35 (A := Ioo 0 1) zero_lt_one (show (2:ℝ) < 3 by norm_num)
    (Subset.refl _) (by intro x; simp only [mem_compl_iff, mem_Ioo]; grind)
  exact ⟨_, (p067_l34 (Ioo 0 1)).1, (p067_l34 _).2,
    by rw [example_3_6_3.1]; exact changed.2, by rw [example_3_6_3.2.2.1]; exact changed.1⟩
abbrev NeitherOperationFixedByWiderSandwich := question_3_7_4

variable {family : Set (Set X)}

theorem theorem_3_8_1_i (_inhabited : family.Nonempty) :
    closure (⋂₀ family) ⊆ ⋂ A ∈ family, closure A :=
  subset_iInter₂ fun _ belongs => closure_mono (sInter_subset_of_mem belongs)
abbrev ClosureOfIntersectionBound := @theorem_3_8_1_i

theorem theorem_3_8_1_ii (_inhabited : family.Nonempty) :
    (⋃ A ∈ family, closure A) ⊆ closure (⋃₀ family) ∧
    (family.Finite → (⋃ A ∈ family, closure A) = closure (⋃₀ family)) :=
  ⟨iUnion₂_subset fun _ belongs => closure_mono (subset_sUnion_of_mem belongs),
    fun finite => finite.closure_sUnion.symm⟩
abbrev UnionOfClosuresBoundAndFiniteEquality := @theorem_3_8_1_ii

theorem theorem_3_8_1_iii (_inhabited : family.Nonempty) :
    (⋃ A ∈ family, interior A) ⊆ interior (⋃₀ family) :=
  iUnion₂_subset fun _ belongs => interior_mono (subset_sUnion_of_mem belongs)
abbrev UnionOfInteriorsBound := @theorem_3_8_1_iii

theorem theorem_3_8_1_iv (_inhabited : family.Nonempty) :
    interior (⋂₀ family) ⊆ (⋂ A ∈ family, interior A) ∧
    (family.Finite → interior (⋂₀ family) = ⋂ A ∈ family, interior A) :=
  ⟨interior_sInter_subset family, fun finite => finite.interior_sInter⟩
abbrev InteriorOfIntersectionBoundAndFiniteEquality := @theorem_3_8_1_iv

theorem example_3_8_2_ii :
    (0 : ℝ) ∈ closure (⋃₀ rightIntervals) ∧ ∀ A ∈ rightIntervals, (0 : ℝ) ∉ closure A := by
  refine ⟨frontier_subset_closure example_3_5_2_union.1, ?_⟩
  rintro _ ⟨r, radius, rfl⟩
  rw [closure_Ioo radius.2.ne]
  exact fun inside => radius.1.not_ge inside.1
abbrev EndpointAbsentFromEveryClosure := example_3_8_2_ii

theorem example_3_8_2_iv :
    let family := symmetricIntervals (Ioo 0 1)
    ⋂₀ family = {0} ∧ interior (⋂₀ family) = ∅ ∧ ∀ A ∈ family, (0:ℝ) ∈ interior A := by
  intro family
  have intersection : ⋂₀ family = {0} :=
    intersectSymmetric (fun _ member => member.1) (Subset.refl _)
  refine ⟨intersection, by rw [intersection, interior_singleton], ?_⟩
  rintro _ ⟨r, radius, rfl⟩
  rw [isOpen_Ioo.interior_eq]
  exact ⟨neg_lt_zero.mpr radius.1, radius.1⟩
abbrev CommonInteriorPointLostAtIntersection := example_3_8_2_iv

theorem example_3_8_2_i :
    let I := Ioo (0:ℝ) 1
    let J := Icc (1:ℝ) 2
    closure (I ∩ J) = ∅ ∧ closure I ∩ closure J = {1} ∧
    closure (I ∩ J) ⊂ closure I ∩ closure J := by
  intro I J
  have empty : I ∩ J = ∅ := by
    ext x; simp only [I, J, mem_inter_iff, mem_Ioo, mem_Icc, notMem_empty]; grind
  have endpoint : closure I ∩ closure J = {1} := by
    unfold I J
    rw [closure_Ioo zero_ne_one, isClosed_Icc.closure_eq]
    ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]; grind
  rw [empty, closure_empty, endpoint]
  simp
abbrev DisjointIntervalsShareClosureEndpoint := example_3_8_2_i

theorem example_3_8_2_iii :
    let I := Ioo (0:ℝ) 1
    let J := Icc (1:ℝ) 2
    interior I ∪ interior J = Ioo 0 2 \ {1} ∧ interior (I ∪ J) = Ioo 0 2 ∧
      interior I ∪ interior J ⊂ interior (I ∪ J) := by
  intro I J
  have union : I ∪ J = Ioc 0 2 := by
    ext x; simp only [I, J, mem_union, mem_Ioo, mem_Icc, mem_Ioc]; grind
  have punctured : interior I ∪ interior J = Ioo 0 2 \ {1} := by
    unfold I J
    rw [isOpen_Ioo.interior_eq, interior_Icc]
    ext x; simp only [mem_union, mem_Ioo, mem_sdiff, mem_singleton_iff]; grind
  rw [punctured, union, interior_Ioc]
  exact ⟨rfl, rfl, sdiff_subset, fun reverse => (reverse (show (1:ℝ) ∈ Ioo 0 2 by norm_num)).2 rfl⟩
abbrev JoiningIntervalsFillsInteriorPuncture := example_3_8_2_iii

end OSearcoid.MetricSpaces.Chapter03
