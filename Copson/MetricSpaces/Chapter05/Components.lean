import Copson.MetricSpaces.Chapter05.Unions

noncomputable section
open Set
namespace Copson.MetricSpaces.Chapter05

variable {X : Type*} [MetricSpace X] {A B C : Set X} {x : X}

def p072_l06 (A : Set X) (a b : A) : Prop :=
  ∃ D, D ⊆ A ∧ a.val ∈ D ∧ b.val ∈ D ∧ IsPreconnected D
abbrev LinkedIn (A : Set X) := p072_l06 A

theorem p072_l09 (a : X) : IsConnected ({a} : Set X) := isConnected_singleton
abbrev SingletonConnected := @p072_l09

theorem p072_l09_refl (a : A) : LinkedIn A a a :=
  ⟨{a.val}, singleton_subset_iff.mpr a.property, rfl, rfl, (p072_l09 _).2⟩
abbrev LinkReflexive := @p072_l09_refl

theorem p072_l10 {a b : A} (link : LinkedIn A a b) : LinkedIn A b a := by
  obtain ⟨D, within, first, second, connected⟩ := link
  exact ⟨D, within, second, first, connected⟩
abbrev LinkSymmetric := @p072_l10

theorem p072_l11 {a b c : A} (first : LinkedIn A a b) (second : LinkedIn A b c) :
    LinkedIn A a c := by
  obtain ⟨D, insideD, left, middleD, connectedD⟩ := first
  obtain ⟨E, insideE, middleE, right, connectedE⟩ := second
  exact ⟨D ∪ E, union_subset insideD insideE, Or.inl left, Or.inr right,
    p070_l33 connectedD connectedE ⟨b.val, middleD, middleE⟩⟩
abbrev LinkTransitive := @p072_l11

theorem p072_l08 (A : Set X) : Equivalence (LinkedIn A) :=
  ⟨p072_l09_refl, p072_l10, p072_l11⟩
abbrev LinkEquivalence := @p072_l08

abbrev p072_l16 (A : Set X) (x : X) := connectedComponentIn A x
abbrev ComponentIn := @p072_l16

def p072_l17 (A : Set X) := connectedComponentIn A '' A
abbrev Components (A : Set X) := p072_l17 A

theorem p072_l17_class (a b : A) : LinkedIn A a b ↔ b.val ∈ connectedComponentIn A a.val := by
  constructor
  · rintro ⟨D, within, first, second, connected⟩
    exact connected.subset_connectedComponentIn first within second
  · intro member
    exact ⟨_, connectedComponentIn_subset _ _, mem_connectedComponentIn a.property, member,
      isPreconnected_connectedComponentIn⟩
abbrev LinkClassIsComponent := @p072_l17_class

theorem p072_l17_connected (member : C ∈ Components A) : IsConnected C := by
  obtain ⟨x, inside, rfl⟩ := member
  exact isConnected_connectedComponentIn_iff.mpr inside
abbrev EveryComponentConnected := @p072_l17_connected

lemma componentAtMember (component : C ∈ Components A) (member : x ∈ C) :
    C = connectedComponentIn A x := by
  obtain ⟨y, _, rfl⟩ := component
  exact connectedComponentIn_eq member

lemma componentSubset (component : C ∈ Components A) : C ⊆ A := by
  obtain ⟨y, _, rfl⟩ := component
  exact connectedComponentIn_subset _ _

theorem p072_l18 (member : x ∈ A) : ∃! C ∈ Components A, x ∈ C :=
  ⟨connectedComponentIn A x, ⟨⟨x, member, rfl⟩, mem_connectedComponentIn member⟩,
    fun _ part => componentAtMember part.1 part.2⟩
abbrev UniqueComponentAtPoint := @p072_l18

theorem p072_l19 (member : x ∈ A) :
    connectedComponentIn A x = ⋃₀ {D | D ⊆ A ∧ x ∈ D ∧ IsPreconnected D} := by
  refine Subset.antisymm (fun y inside => ⟨_, ⟨connectedComponentIn_subset A x,
    mem_connectedComponentIn member, isPreconnected_connectedComponentIn⟩, inside⟩) ?_
  rintro y ⟨D, ⟨within, contains, connected⟩, inside⟩
  exact connected.subset_connectedComponentIn contains within inside
abbrev ComponentAsUnion := @p072_l19

theorem p072_l20 (member : x ∈ A) :
    IsGreatest {D | D ⊆ A ∧ x ∈ D ∧ IsPreconnected D} (connectedComponentIn A x) :=
  ⟨⟨connectedComponentIn_subset A x, mem_connectedComponentIn member,
    isPreconnected_connectedComponentIn⟩, fun _ conditions =>
      conditions.2.2.subset_connectedComponentIn conditions.2.1 conditions.1⟩
abbrev ComponentGreatestConnectedSubset := @p072_l20

theorem p072_l21_counterexample :
    IsPreconnected (∅ : Set ℝ) ∧ Components (∅ : Set ℝ) = ∅ :=
  ⟨isPreconnected_empty, image_empty _⟩
abbrev EmptySetHasNoComponent := p072_l21_counterexample

-- `IsConnected` includes nonempty because of Errata Copson-021.
theorem p072_l21_corrected (connected : IsConnected A) : Components A = {A} := by
  obtain ⟨x, member⟩ := connected.nonempty
  ext C
  constructor
  · rintro ⟨y, inside, rfl⟩
    exact mem_singleton_iff.mpr (connected.2.connectedComponentIn inside)
  · rintro rfl
    exact ⟨x, member, connected.2.connectedComponentIn member⟩
abbrev NonemptyConnectedSetHasOneComponent := @p072_l21_corrected

theorem p072_l23 (x : X) : connectedComponentIn univ x = connectedComponent x :=
  connectedComponentIn_univ x
abbrev AmbientComponent := @p072_l23

theorem p072_l24 (x : X) : IsClosed (connectedComponent x) := isClosed_connectedComponent
abbrev AmbientComponentsClosed := @p072_l24

theorem p074_l35 (A : Set X) :
    ⋃₀ Components A = A ∧ ∀ family ⊆ Components A, ⋃₀ family = A → family = Components A := by
  constructor
  · refine Subset.antisymm (sUnion_subset fun _ part => componentSubset part) ?_
    exact fun x inside => ⟨_, ⟨x, inside, rfl⟩, mem_connectedComponentIn inside⟩
  · intro family parts cover
    refine Subset.antisymm parts ?_
    intro C part
    obtain ⟨x, inside⟩ := (p072_l17_connected part).nonempty
    have covered : x ∈ ⋃₀ family := by rw [cover]; exact componentSubset part inside
    obtain ⟨D, selected, member⟩ := covered
    have same := (componentAtMember part inside).trans (componentAtMember (parts selected) member).symm
    rwa [same]
abbrev UniqueCoverByComponents := @p074_l35

private lemma adherentInComponent (part : C ∈ Components A) (member : x ∈ A)
    (adherent : x ∈ closure C) : x ∈ C := by
  obtain ⟨y, inside, rfl⟩ := part
  have expanded := p070_l11 (isPreconnected_connectedComponentIn (F := A) (x := y))
    (subset_insert x _) (insert_subset adherent subset_closure)
  exact expanded.subset_connectedComponentIn (mem_insert_of_mem x (mem_connectedComponentIn inside))
    (insert_subset member (connectedComponentIn_subset A y)) (mem_insert x _)

theorem p074_l35_apart (first : B ∈ Components A) (second : C ∈ Components A)
    (distinct : B ≠ C) : Separated B C := by
  constructor
  · refine disjoint_left.mpr fun x inside adherent => distinct ?_
    exact (componentAtMember first inside).trans (componentAtMember second
      (adherentInComponent second (componentSubset first inside) adherent)).symm
  · refine disjoint_left.mpr fun x adherent inside => distinct ?_
    exact (componentAtMember first (adherentInComponent first
      (componentSubset second inside) adherent)).trans (componentAtMember second inside).symm
abbrev DistinctComponentsSeparated := @p074_l35_apart

end Copson.MetricSpaces.Chapter05
