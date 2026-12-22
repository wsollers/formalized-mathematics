import Mathlib.Data.Set.Subsingleton
import Mathlib.Data.Set.Disjoint
import Mathlib.Logic.ExistsUnique

namespace Hilbert.FoundationsOfGeometry.Chapter01

variable {Point : Type*}

-- Regard a line or plane extensionally as its set of incident points.
structure p007_l04 (Point : Type*) where
  lines : Set (Set Point)
  planes : Set (Set Point)

abbrev Geometry := p007_l04

variable (space : Geometry Point)

def p007_l33 : Prop :=
  ∀ A B : Point, A ≠ B → ∃ line ∈ space.lines, A ∈ line ∧ B ∈ line
abbrev LineExistence := @p007_l33

def p007_l40 : Prop :=
  ∀ line ∈ space.lines, ∀ other ∈ space.lines, ∀ A ∈ line, ∀ B ∈ line,
    A ≠ B → A ∈ other → B ∈ other → line = other
abbrev LineDetermination := @p007_l40

def Noncollinear (A B C : Point) : Prop :=
  ¬ ∃ line ∈ space.lines, A ∈ line ∧ B ∈ line ∧ C ∈ line

def p008_l02 : Prop :=
  ∀ A B C, Noncollinear space A B C →
    ∃ plane ∈ space.planes, A ∈ plane ∧ B ∈ plane ∧ C ∈ plane
abbrev PlaneExistence := @p008_l02

def p008_l05 : Prop :=
  ∀ plane ∈ space.planes, ∀ other ∈ space.planes, ∀ A ∈ plane, ∀ B ∈ plane, ∀ C ∈ plane,
    Noncollinear space A B C → A ∈ other → B ∈ other → C ∈ other → plane = other
abbrev PlaneDetermination := @p008_l05

def p008_l07 : Prop :=
  ∀ line ∈ space.lines, ∀ plane ∈ space.planes, ∀ A ∈ line, ∀ B ∈ line,
    A ≠ B → A ∈ plane → B ∈ plane → line ⊆ plane
abbrev PlaneContainsJoin := @p008_l07

def p008_l09 : Prop :=
  ∀ plane ∈ space.planes, ∀ other ∈ space.planes, ∀ A ∈ plane, A ∈ other →
    ∃ B ∈ plane, B ∈ other ∧ A ≠ B
abbrev SecondCommonPoint := @p008_l09

def p008_l11 : Prop :=
  (∀ line ∈ space.lines, ∃ A ∈ line, ∃ B ∈ line, A ≠ B) ∧
  (∀ plane ∈ space.planes, ∃ A ∈ plane, ∃ B ∈ plane, ∃ C ∈ plane, Noncollinear space A B C) ∧
  (∃ A B C D : Point, ¬ ∃ plane ∈ space.planes,
    A ∈ plane ∧ B ∈ plane ∧ C ∈ plane ∧ D ∈ plane)
abbrev IncidenceRichness := @p008_l11

structure Connection : Prop where
  join : p007_l33 space
  uniqueLine : p007_l40 space
  span : p008_l02 space
  uniquePlane : p008_l05 space
  containsJoin : p008_l07 space
  second : p008_l09 space
  rich : p008_l11 space

variable {space} {line other plane : Set Point}

theorem theorem_1_lines (rules : Connection space)
    (first : line ∈ space.lines) (second : other ∈ space.lines) (distinct : line ≠ other) :
    (line ∩ other).Subsingleton := by
  intro A onBothA B onBothB
  by_contra different
  exact distinct (rules.uniqueLine line first other second A onBothA.1 B onBothB.1
    different onBothA.2 onBothB.2)
abbrev DistinctLinesMeetAtMostOnce := @theorem_1_lines

theorem theorem_1_mixed (rules : Connection space)
    (isLine : line ∈ space.lines) (isPlane : plane ∈ space.planes) (outside : ¬ line ⊆ plane) :
    (line ∩ plane).Subsingleton := by
  intro A onBothA B onBothB
  by_contra different
  exact outside (rules.containsJoin line isLine plane isPlane A onBothA.1 B onBothB.1
    different onBothA.2 onBothB.2)
abbrev TransverseLineMeetsPlaneAtMostOnce := @theorem_1_mixed

private theorem offLineTriple (rules : Connection space) (isLine : line ∈ space.lines)
    {A B C : Point} (onA : A ∈ line) (onB : B ∈ line) (different : A ≠ B) (offC : C ∉ line) :
    Noncollinear space A B C := by
  rintro ⟨candidate, isCandidate, throughA, throughB, throughC⟩
  have same := rules.uniqueLine line isLine candidate isCandidate A onA B onB
    different throughA throughB
  exact offC (same.symm ▸ throughC)

theorem theorem_1_planes (rules : Connection space) (first : plane ∈ space.planes)
    (second : other ∈ space.planes) (distinct : plane ≠ other) :
    plane ∩ other = ∅ ∨ plane ∩ other ∈ space.lines := by
  by_cases meets : (plane ∩ other).Nonempty
  · obtain ⟨A, onFirst, onSecond⟩ := meets
    obtain ⟨B, inFirst, inSecond, different⟩ :=
      rules.second plane first other second A onFirst onSecond
    obtain ⟨join, isLine, onA, onB⟩ := rules.join A B different
    have contains := rules.containsJoin join isLine
    have equality : plane ∩ other = join := by
      apply Set.Subset.antisymm
      · intro C common
        by_contra outside
        exact distinct (rules.uniquePlane plane first other second A onFirst B inFirst C common.1
          (offLineTriple rules isLine onA onB different outside) onSecond inSecond common.2)
      · exact Set.subset_inter (contains plane first A onA B onB different onFirst inFirst)
          (contains other second A onA B onB different onSecond inSecond)
    exact Or.inr (equality.symm ▸ isLine)
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun A common => meets ⟨A, common⟩)
abbrev IntersectionOfDistinctPlanes := @theorem_1_planes

theorem theorem_2_point (rules : Connection space) (isLine : line ∈ space.lines)
    {C : Point} (outside : C ∉ line) :
    ∃! surface, surface ∈ space.planes ∧ line ⊆ surface ∧ C ∈ surface := by
  obtain ⟨A, onA, B, onB, different⟩ := rules.rich.1 line isLine
  have triple := offLineTriple rules isLine onA onB different outside
  obtain ⟨surface, isPlane, inA, inB, inC⟩ := rules.span A B C triple
  refine ⟨surface, ⟨isPlane, rules.containsJoin line isLine surface isPlane A onA B onB
    different inA inB, inC⟩, ?_⟩
  rintro candidate ⟨valid, contains, through⟩
  exact rules.uniquePlane candidate valid surface isPlane A (contains onA) B (contains onB)
    C through triple inA inB inC
abbrev PlaneThroughLineAndExteriorPoint := @theorem_2_point

theorem theorem_2_lines (rules : Connection space) (first : line ∈ space.lines)
    (second : other ∈ space.lines) (distinct : line ≠ other) (meets : (line ∩ other).Nonempty) :
    ∃! surface, surface ∈ space.planes ∧ line ⊆ surface ∧ other ⊆ surface := by
  have notContained : ¬ other ⊆ line := by
    intro contains
    obtain ⟨A, onA, B, onB, different⟩ := rules.rich.1 other second
    exact distinct (rules.uniqueLine line first other second A (contains onA) B (contains onB)
      different onA onB)
  obtain ⟨C, onOther, outside⟩ := Set.not_subset.mp notContained
  obtain ⟨A, onFirst, onSecond⟩ := meets
  obtain ⟨surface, ⟨valid, contains, through⟩, unique⟩ := theorem_2_point rules first outside
  have different : A ≠ C := fun equal => outside (equal ▸ onFirst)
  refine ⟨surface, ⟨valid, contains, rules.containsJoin other second surface valid
    A onSecond C onOther different (contains onFirst) through⟩, ?_⟩
  rintro candidate ⟨isPlane, hasFirst, hasSecond⟩
  exact unique candidate ⟨isPlane, hasFirst, hasSecond onOther⟩
abbrev PlaneThroughIntersectingLines := @theorem_2_lines

end Hilbert.FoundationsOfGeometry.Chapter01
