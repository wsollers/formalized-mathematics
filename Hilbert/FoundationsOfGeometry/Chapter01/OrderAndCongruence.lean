import Hilbert.FoundationsOfGeometry.Chapter01.Connection
import Mathlib.Data.List.Perm.Basic

namespace Hilbert.FoundationsOfGeometry.Chapter01

variable {Point : Type*} (space : Geometry Point) (between : Point → Point → Point → Prop)

def p009_l03 : Prop := ∀ A B C, between A B C → between C B A
abbrev ReverseBetweenness := @p009_l03

def p009_l05 : Prop :=
  ∀ line ∈ space.lines, ∀ A ∈ line, ∀ C ∈ line, A ≠ C →
    (∃ B ∈ line, between A B C) ∧ (∃ D ∈ line, between A C D)
abbrev InterpolationAndExtension := @p009_l05

def p009_l08 : Prop :=
  ∀ line ∈ space.lines, ∀ A ∈ line, ∀ B ∈ line, ∀ C ∈ line, A ≠ B → B ≠ C → A ≠ C →
    (between A B C ∧ ¬ between B A C ∧ ¬ between A C B) ∨
    (between B A C ∧ ¬ between A B C ∧ ¬ between A C B) ∨
    (between A C B ∧ ¬ between A B C ∧ ¬ between B A C)
abbrev UniqueMiddle := @p009_l08

def p009_l10 : Prop :=
  ∀ line ∈ space.lines, ∀ points : List Point, points.length = 4 → points.Nodup →
    (∀ x ∈ points, x ∈ line) → ∃ A B C D, points.Perm [A, B, C, D] ∧
      between A B C ∧ between A B D ∧ between A C D ∧ between B C D
abbrev OrderFourPoints := @p009_l10

def p009_l13 (A B : Point) : Set Point := {X | between A X B}
abbrev SegmentInterior := @p009_l13

theorem p009_l14 (reverse : p009_l03 between) (A B : Point) :
    p009_l13 between A B = p009_l13 between B A :=
  Set.ext fun X => ⟨reverse A X B, reverse B X A⟩
abbrev SegmentDoesNotDependOnOrientation := @p009_l14

def p009_l18 : Prop :=
  ∀ plane ∈ space.planes, ∀ A ∈ plane, ∀ B ∈ plane, ∀ C ∈ plane, Noncollinear space A B C →
    ∀ line ∈ space.lines, line ⊆ plane → A ∉ line → B ∉ line → C ∉ line →
    (line ∩ p009_l13 between A B).Nonempty →
    (line ∩ p009_l13 between B C).Nonempty ∨ (line ∩ p009_l13 between A C).Nonempty
abbrev Pasch := @p009_l18

def p011_l06 (line : Set Point) (origin direction : Point) : Set Point :=
  {X ∈ line | X ≠ origin ∧ ¬ between direction origin X}
abbrev HalfRay := @p011_l06

def p011_l09 (boundary : Set Point) (A B : Point) : Prop :=
  A ∉ boundary ∧ B ∉ boundary ∧ Disjoint boundary (p009_l13 between A B)
abbrev SameSide := @p011_l09

def p011_l12 : List Point → Set Point
  | [] => ∅
  | [A] => {A}
  | A :: B :: rest => insert A (p009_l13 between A B ∪ p011_l12 (B :: rest))
abbrev BrokenLineTrace := @p011_l12

def p012_l22 (plane line : Set Point) (A : Point) (candidate : Set Point) : Prop :=
  candidate ∈ space.lines ∧ candidate ⊆ plane ∧ A ∈ candidate ∧ Disjoint candidate line
abbrev ParallelThrough := @p012_l22

def p012_l23 : Prop :=
  ∀ plane ∈ space.planes, ∀ line ∈ space.lines, line ⊆ plane →
    ∀ A ∈ plane, A ∉ line → ∃! candidate, p012_l22 space plane line A candidate
abbrev EuclideanParallelPostulate := @p012_l23

-- Existence plays no role in the equivalence.
theorem theorem_8 (plane line : Set Point) :
    (∀ A ∈ plane, A ∉ line → {candidate | p012_l22 space plane line A candidate}.Subsingleton) ↔
    (∀ a ∈ space.lines, ∀ b ∈ space.lines, a ⊆ plane → b ⊆ plane → a ≠ b →
      Disjoint a line → Disjoint b line → Disjoint a b) := by
  constructor
  · intro unique a validA b validB inPlaneA inPlaneB distinct avoidsA avoidsB
    apply Set.disjoint_left.mpr
    intro X onA onB
    exact distinct (unique X (inPlaneA onA) (Set.disjoint_left.mp avoidsA onA)
      (x := a) (y := b) ⟨validA, inPlaneA, onA, avoidsA⟩ ⟨validB, inPlaneB, onB, avoidsB⟩)
  · intro parallel X _ _ a throughA b throughB
    obtain ⟨validA, inPlaneA, onA, avoidsA⟩ := throughA
    obtain ⟨validB, inPlaneB, onB, avoidsB⟩ := throughB
    by_contra distinct
    exact Set.disjoint_left.mp (parallel a validA b validB inPlaneA inPlaneB distinct
      avoidsA avoidsB) onA onB
abbrev ParallelUniquenessIffDisjointness := @theorem_8

variable {Object : Type*} (congruent : Object → Object → Prop)

def p013_l28 : Prop := ∀ a b c, congruent a b → congruent a c → congruent b c
abbrev CommonOriginal := @p013_l28

theorem p015_l19 (self : ∀ a, congruent a a) (common : p013_l28 congruent) :
    Equivalence congruent := by
  have reverse : ∀ {a b}, congruent a b → congruent b a :=
    fun {a b} given => common a b a given (self a)
  exact ⟨self, fun given => reverse given,
    fun {a b c} first second => common b a c (reverse first) second⟩
abbrev SegmentCongruenceEquivalence := @p015_l19

theorem p016_l02 (self : ∀ a, congruent a a) (common : p013_l28 congruent)
    {a b : Object} (given : congruent a b) : congruent b a :=
  (p015_l19 congruent self common).symm given
abbrev AngleCongruenceSymmetry := @p016_l02

variable (equalLength : Point → Point → Point → Point → Prop)

def p013_l19 : Prop :=
  ∀ A B : Point, A ≠ B → ∀ line ∈ space.lines, ∀ O ∈ line, ∀ D ∈ line, O ≠ D →
    ∃! X, X ∈ p011_l06 between line O D ∧ equalLength A B O X
abbrev LayOffSegment := @p013_l19

def p013_l31 : Prop :=
  ∀ A B C A' B' C', between A B C → between A' B' C' →
    equalLength A B A' B' → equalLength B C B' C' → equalLength A C A' C'
abbrev AddAdjacentSegments := @p013_l31

def p015_l23 {n : ℕ} (first second : Fin n → Point) : Prop :=
  ∀ i j, i ≠ j → equalLength (first i) (first j) (second i) (second j)
abbrev CongruentPointSeries := @p015_l23

def p020_l25 (plane : Set Point) (center radialPoint : Point) : Set Point :=
  {X ∈ plane | equalLength center X center radialPoint}
abbrev CircleThrough := @p020_l25

def p021_l06 : Prop :=
  ∀ (points : ℕ → Point) (target : Point), between (points 0) (points 1) target →
    (∀ i, between (points i) (points (i + 1)) (points (i + 2))) →
    (∀ i, equalLength (points 0) (points 1) (points i) (points (i + 1))) →
    ∃ n, between (points 0) target (points n)
abbrev ArchimedeanStepping := @p021_l06

end Hilbert.FoundationsOfGeometry.Chapter01
