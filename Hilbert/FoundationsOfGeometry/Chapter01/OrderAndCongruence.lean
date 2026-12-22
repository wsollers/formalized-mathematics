import Hilbert.FoundationsOfGeometry.Chapter01.Connection
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Preorder.Finite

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

section Interpolation

variable {space between} {line : Set Point}

-- Betweenness refers to three distinct points, as in the linear axioms.
private theorem nestedInterior (reverse : p009_l03 between)
    (middle : p009_l08 space between) (four : p009_l10 space between)
    (strict : ∀ A B C, between A B C → A ≠ B ∧ B ≠ C ∧ A ≠ C)
    (valid : line ∈ space.lines) {A Y X B : Point}
    (onA : A ∈ line) (onY : Y ∈ line) (onX : X ∈ line) (onB : B ∈ line)
    (inner : between A Y X) (outer : between A X B) : between A Y B := by
  have excludes {a b c : Point} (ha : a ∈ line) (hb : b ∈ line) (hc : c ∈ line)
      (ordered : between a b c) : ¬ between b a c ∧ ¬ between a c b := by
    obtain ⟨ab, bc, ac⟩ := strict a b c ordered
    rcases middle line valid a ha b hb c hc ab bc ac with chosen | left | right
    · exact chosen.2
    · exact (left.2.1 ordered).elim
    · exact (right.2.1 ordered).elim
  obtain ⟨ay, yx, ax⟩ := strict A Y X inner
  obtain ⟨_, xb, ab⟩ := strict A X B outer
  obtain ⟨notXAB, notABX⟩ := excludes onA onX onB outer
  obtain ⟨notYAX, notAXY⟩ := excludes onA onY onX inner
  have yb : Y ≠ B := fun same => notABX (same ▸ inner)
  have distinct : [A, Y, X, B].Nodup := by simp [ay, ax, ab, yx, yb, xb]
  have collinear : ∀ Z ∈ [A, Y, X, B], Z ∈ line := by simp [onA, onY, onX, onB]
  obtain ⟨p, q, r, s, perm, pqr, pqs, prs, qrs⟩ :=
    four line valid [A, Y, X, B] rfl distinct collinear
  have position (Z : Point) (member : Z ∈ [A, Y, X, B]) :
      Z = p ∨ Z = q ∨ Z = r ∨ Z = s := by simpa using perm.mem_iff.mp member
  have posA := position A (by simp)
  have posY := position Y (by simp)
  have posX := position X (by simp)
  have posB := position B (by simp)
  have rqp := reverse _ _ _ pqr
  have sqp := reverse _ _ _ pqs
  have srp := reverse _ _ _ prs
  have srq := reverse _ _ _ qrs
  -- Of the orders in II.4 only A,Y,X,B and its reverse can remain.
  grind only

theorem theorem_3 (reverse : p009_l03 between) (interpolate : p009_l05 space between)
    (middle : p009_l08 space between) (four : p009_l10 space between)
    (strict : ∀ A B C, between A B C → A ≠ B ∧ B ≠ C ∧ A ≠ C)
    (valid : line ∈ space.lines) {A B : Point} (onA : A ∈ line) (onB : B ∈ line)
    (distinct : A ≠ B) : (line ∩ p009_l13 between A B).Infinite := by
  let initial := fun endpoint => line ∩ p009_l13 between A endpoint
  have nonempty : (initial B).Nonempty := by
    obtain ⟨X, onX, inside⟩ := (interpolate line valid A onA B onB distinct).1
    exact ⟨X, onX, inside⟩
  intro finite
  obtain ⟨X, inside, minimal⟩ := Set.Finite.exists_minimalFor initial (initial B) finite nonempty
  have ax := (strict A X B inside.2).1
  obtain ⟨Y, onY, inner⟩ := (interpolate line valid A onA X inside.1 ax).1
  have onSegment : Y ∈ initial B :=
    ⟨onY, nestedInterior reverse middle four strict valid onA onY inside.1 onB inner inside.2⟩
  have contained : initial Y ⊆ initial X := by
    intro Z member
    exact ⟨member.1, nestedInterior reverse middle four strict valid onA member.1 onY
      inside.1 member.2 inner⟩
  have self : Y ∈ initial Y := minimal onSegment contained (show Y ∈ initial X from ⟨onY, inner⟩)
  exact (strict A Y Y self.2).2.1 rfl
abbrev InfinitelyManyInteriorPoints := @theorem_3

end Interpolation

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

def sideInterior {n : ℕ} (vertex : Fin n → Point) (index : Fin n) : Set Point :=
  p009_l13 between (vertex index) (vertex (finRotate n index))

def polygonTrace {n : ℕ} (vertex : Fin n → Point) : Set Point :=
  {X | ∃ index, X = vertex index ∨ X ∈ sideInterior between vertex index}

def p011_l15 {n : ℕ} (vertex : Fin n → Point) : Prop :=
  3 ≤ n ∧ Function.Injective vertex ∧
    (∀ i j, vertex i ∉ sideInterior between vertex j) ∧
    ∀ i j, i ≠ j → Disjoint (sideInterior between vertex i) (sideInterior between vertex j)
abbrev SimplePolygon := @p011_l15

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

def rayThrough (origin direction : Point) : Set Point :=
  {X | ∃ line ∈ space.lines, origin ∈ line ∧ direction ∈ line ∧
    X ∈ p011_l06 between line origin direction}

abbrev AngleData (Point : Type*) := Point × Set (Set Point)

def p014_l03_angle (vertex left right : Point) : AngleData Point :=
  (vertex, {rayThrough space between vertex left, rayThrough space between vertex right})
abbrev AngleAt := @p014_l03_angle

theorem p014_l06 (vertex left right : Point) :
    p014_l03_angle space between vertex left right =
      p014_l03_angle space between vertex right left := by
  unfold p014_l03_angle
  rw [Set.pair_comm]
abbrev ReverseAngleSides := @p014_l06

def isAngle (angle : AngleData Point) : Prop :=
  ∃ vertex left right, Noncollinear space vertex left right ∧
    angle = p014_l03_angle space between vertex left right

variable (equalAngle : AngleData Point → AngleData Point → Prop)

def p014_l31 : Prop :=
  ∀ original first second, isAngle space between original → isAngle space between first →
    isAngle space between second → equalAngle original first → equalAngle original second →
    equalAngle first second
abbrev AnglesCongruentToCommonOriginal := @p014_l31

def p015_l02 : Prop :=
  ∀ A B C A' B' C', Noncollinear space A B C → Noncollinear space A' B' C' →
    equalLength A B A' B' → equalLength A C A' C' →
    equalAngle (p014_l03_angle space between A B C) (p014_l03_angle space between A' B' C') →
    equalAngle (p014_l03_angle space between B A C) (p014_l03_angle space between B' A' C') ∧
      equalAngle (p014_l03_angle space between C A B) (p014_l03_angle space between C' A' B')
abbrev IncludedAnglePostulate := @p015_l02

def p015_l23 {n : ℕ} (first second : Fin n → Point) : Prop :=
  ∀ i j, i ≠ j → equalLength (first i) (first j) (second i) (second j)
abbrev CongruentPointSeries := @p015_l23

def p016_l06 (vertex shared left right : Point) : Prop :=
  Noncollinear space vertex shared left ∧ Noncollinear space vertex shared right ∧
    between left vertex right
abbrev SupplementaryAt := @p016_l06

def p016_l08 (vertex left right oppositeLeft oppositeRight : Point) : Prop :=
  Noncollinear space vertex left right ∧ Noncollinear space vertex oppositeLeft oppositeRight ∧
    between left vertex oppositeLeft ∧ between right vertex oppositeRight
abbrev VerticalAt := @p016_l08

def p016_l09 (vertex left right : Point) : Prop :=
  ∃ opposite, p016_l06 space between vertex left right opposite ∧
    equalAngle (p014_l03_angle space between vertex left right)
      (p014_l03_angle space between vertex left opposite)
abbrev RightAngleAt := @p016_l09

def p016_l10 (A B C A' B' C' : Point) : Prop :=
  Noncollinear space A B C ∧ Noncollinear space A' B' C' ∧
    equalLength A B A' B' ∧ equalLength A C A' C' ∧ equalLength B C B' C' ∧
    equalAngle (p014_l03_angle space between A B C) (p014_l03_angle space between A' B' C') ∧
    equalAngle (p014_l03_angle space between B A C) (p014_l03_angle space between B' A' C') ∧
    equalAngle (p014_l03_angle space between C A B) (p014_l03_angle space between C' A' B')
abbrev CongruentTriangles := @p016_l10

theorem p019_l13 (included : p015_l02 space between equalLength equalAngle)
    (reverseLength : ∀ A B C D, equalLength A B C D → equalLength C D A B)
    (selfAngle : ∀ angle, isAngle space between angle → equalAngle angle angle)
    (A B C : Point) (triangle : Noncollinear space C A B) (legs : equalLength C A C B) :
    equalAngle (p014_l03_angle space between A C B) (p014_l03_angle space between B C A) := by
  have swapped : Noncollinear space C B A := by
    rintro ⟨line, valid, onC, onB, onA⟩
    exact triangle ⟨line, valid, onC, onA, onB⟩
  have apex := selfAngle (p014_l03_angle space between C A B) ⟨C, A, B, triangle, rfl⟩
  exact (included C A B C B A triangle swapped legs (reverseLength _ _ _ _ legs)
    (by rw [p014_l06 space between C B A]; exact apex)).1
abbrev EqualLegsGiveEqualBaseAngles := @p019_l13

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
