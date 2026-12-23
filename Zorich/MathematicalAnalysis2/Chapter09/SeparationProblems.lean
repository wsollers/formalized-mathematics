import Zorich.MathematicalAnalysis2.Chapter09.GermWeight
import Zorich.MathematicalAnalysis2.Chapter09.TopologicalLimits
import Zorich.MathematicalAnalysis2.Chapter09.RelativeAndProduct

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set TopologicalSpace

variable {X : Type*}

-- PDF 31:26. The dual axioms interchange arbitrary unions with
-- arbitrary intersections, and finite intersections with finite unions.
structure closedAxioms (closed : Set (Set X)) : Prop where
  empty : ∅ ∈ closed
  whole : univ ∈ closed
  intersections : ∀ A ⊆ closed, ⋂₀ A ∈ closed
  unions : ∀ A ⊆ closed, A.Finite → ⋃₀ A ∈ closed

theorem exercise_9_2_5_a (τ : Set (Set X)) :
    definition_9_2_1 τ ↔ closedAxioms {F | Fᶜ ∈ τ} := by
  have complements {A : Set (Set X)} (sub : A ⊆ {F | Fᶜ ∈ τ}) : compl '' A ⊆ τ :=
    by rintro _ ⟨G,member,rfl⟩; exact sub member
  have dual {A : Set (Set X)} (sub : A ⊆ τ) : compl '' A ⊆ {F | Fᶜ ∈ τ} := by
    rintro _ ⟨G,member,rfl⟩
    simpa using sub member
  constructor
  · intro ax
    refine ⟨by simpa using ax.whole, by simpa using ax.empty, ?_, ?_⟩
    · intro A sub
      change (⋂₀ A)ᶜ ∈ τ
      rw [compl_sInter]
      exact ax.unions _ (complements sub)
    · intro A sub finite
      change (⋃₀ A)ᶜ ∈ τ
      rw [compl_sUnion]
      exact ax.intersections _ (complements sub) (finite.image _)
  · intro ax
    refine ⟨by simpa using ax.whole, by simpa using ax.empty, ?_, ?_⟩
    · intro A sub
      rw [sUnion_eq_compl_sInter_compl]
      exact ax.intersections _ (dual sub)
    · intro A sub finite
      rw [sInter_eq_compl_sUnion_compl]
      exact ax.unions _ (dual sub) (finite.image _)

variable [TopologicalSpace X]

-- PDF 31:27. Even without separation the book's limit-point union
-- is idempotent. A neighborhood meeting E finitely cannot contain
-- any limit point of E, so it still meets the enlarged set finitely.
theorem exercise_9_2_5_b (E : Set X) :
    p030_l06_closure (p030_l06_closure E) = p030_l06_closure E := by
  apply union_eq_left.mpr
  intro x added
  right
  intro U around
  by_contra finite
  have small : (E ∩ U).Finite := not_infinite.mp finite
  apply added U around
  apply small.subset
  rintro y ⟨member,inside⟩
  rcases member with original | limit
  · exact ⟨original,inside⟩
  · exact False.elim (limit U ⟨around.1,inside⟩ small)

-- PDF 31:28. Each of the two interiors is open.
theorem exercise_9_2_5_c (E : Set X) : IsClosed (frontier E) := by
  rw [frontier_eq_inter_compl_interior]
  exact isOpen_interior.isClosed_compl.inter isOpen_interior.isClosed_compl

theorem exercise_9_2_5_d {F G : Set X} (closed : IsClosed F) (opened : IsOpen G) :
    IsOpen (G \ F) := opened.inter closed.isOpen_compl

-- PDF 31:32–33. Express relative openness by the inclusion preimage.
theorem exercise_9_2_5_e {Y E : Set X} (contained : E ⊆ Y) (opened : IsOpen E) :
    ∃ U ∈ p030_l13 Y, Subtype.val '' U = E := by
  refine ⟨Subtype.val ⁻¹' E, ⟨E,opened,rfl⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨y, member, rfl⟩
    exact member
  · exact fun member => ⟨⟨x,contained member⟩,member,rfl⟩

-- PDF 31:34–37. A Hausdorff separation in particular gives an
-- open neighborhood containing the first point and omitting the second.
theorem p031_l34 (X : Type*) [TopologicalSpace X] :
    T1Space X ↔ ∀ x : X, IsClosed ({x} : Set X) :=
  ⟨fun ax => ax.t1, fun closed => ⟨closed⟩⟩

theorem exercise_9_2_6_a (X : Type*) [TopologicalSpace X] [T2Space X] : T1Space X := by
  apply t1Space_iff_exists_open.mpr
  intro x y different
  obtain ⟨U,V,first,second,separate⟩ := (definition_9_2_6 X).mp inferInstance x y different
  exact ⟨U, first.1, first.2, fun inside => disjoint_left.mp separate inside second.2⟩

-- PDF 31:38. Distinct base points can be separated downstairs.
-- Over the same point a section contains only its one selected germ.
theorem exercise_9_2_6_b : T1Space p028_l30 ∧ ¬ T2Space p028_l30 := by
  refine ⟨t1Space_iff_exists_open.mpr ?_, exercise_9_2_4_a⟩
  intro x y different
  obtain ⟨a,f,rfl⟩ := representsGerm x
  obtain ⟨b,g,rfl⟩ := representsGerm y
  by_cases same : a = b
  · subst b
    obtain ⟨basic,inside⟩ := globalSection
      (show definition_9_2_5 a univ from ⟨isOpen_univ, mem_univ _⟩) f
    refine ⟨_,p028_l38.isOpen basic,inside,?_⟩
    intro belongs
    exact different ((p028_l31 _ _ _ _).mpr ⟨rfl,(inSection.mp belongs).2.symm⟩)
  · obtain ⟨basic,inside⟩ := globalSection
      (show definition_9_2_5 a {b}ᶜ from ⟨isClosed_singleton.isOpen_compl,same⟩) f
    exact ⟨_,p028_l38.isOpen basic,inside,fun belongs => (inSection.mp belongs).1 rfl⟩

theorem exercise_9_2_6_c : ¬ @T1Space Bool ⊤ := by
  intro separation
  exact p029_l17 true (@IsClosed.isOpen_compl Bool ⊤ _ (separation.t1 true))

-- PDF 31:40. The proof for Hausdorff spaces only used that a finite
-- set can be deleted from an open set while preserving openness.
theorem exercise_9_2_6_d [T1Space X] (F : Set X) :
    IsClosed F ↔ ∀ x, p030_l06_limit F x → x ∈ F := by
  constructor
  · intro closed x limit
    by_contra outside
    have infinite := limit Fᶜ ⟨closed.isOpen_compl,outside⟩
    rw [inter_compl_self] at infinite
    exact infinite finite_empty
  · intro contains
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x outside
    exact clearNeighborhood outside fun limit => outside (contains x limit)

-- PDF 32:3–4. Use the minimum-base construction supplied at PDF 29.
theorem exercise_9_2_7_a (X : Type*) [TopologicalSpace X] :
    ∃ D : Set X, Dense D ∧ Cardinal.mk D ≤ definition_9_2_4 X := p029_l26 X

abbrev ClosedSetAxioms := @exercise_9_2_5_a
abbrev LimitClosureIdempotent := @exercise_9_2_5_b
abbrev ClosedTopologicalBoundary := @exercise_9_2_5_c
abbrev OpenMinusClosed := @exercise_9_2_5_d
abbrev AmbientOpenIsRelative := @exercise_9_2_5_e
abbrev SingletonSeparation := @p031_l34
abbrev HausdorffImpliesSingletonSeparation := @exercise_9_2_6_a
abbrev GermsSeparateSingletons := @exercise_9_2_6_b
abbrev IndiscreteSingletonObstruction := @exercise_9_2_6_c
abbrev SingletonSeparationClosedCriterion := @exercise_9_2_6_d
abbrev DenseFamilyFromMinimumBase := @exercise_9_2_7_a

end
end Zorich.MathematicalAnalysis2.Chapter09
