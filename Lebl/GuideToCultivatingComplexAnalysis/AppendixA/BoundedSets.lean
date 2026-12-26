import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Data.Rat.Denumerable
import Mathlib.Algebra.Order.Archimedean.Basic
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Set

/-- Definition A.1.10 requires a center in the ambient space, even
for the empty subset. The bound can be any real number. -/
def definition_A_1_10 {X : Type*} [MetricSpace X] (S : Set X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B
abbrev BoundedAboutSomePoint := @definition_A_1_10 -- 235:9-13

open Classical in
/-- The discrete distance on an arbitrary set, p. 235. -/
def p235_l15 {X : Type*} (x y : X) : ℝ := if x = y then 0 else 1
abbrev UnitOffDiagonal := @p235_l15 -- 235:15-16

/-- The ordinary real line has points farther from a proposed center
than any proposed bound. In the discrete metric, zero serves as a
center and one is a bound. -/
theorem p235_l14 : ¬BoundedAboutSomePoint (univ : Set ℝ) ∧
    ∃ c : ℝ, ∀ x : ℝ, UnitOffDiagonal c x ≤ 1 := by
  constructor
  · rintro ⟨center, B, bound⟩
    have far := bound (center - (B + 1)) (mem_univ _)
    rw [Real.dist_eq, sub_sub_cancel] at far
    exact (lt_add_one B).not_ge ((le_abs_self _).trans far)
  · refine ⟨0, fun x => ?_⟩
    unfold UnitOffDiagonal p235_l15
    split
    · exact zero_le_one
    · exact le_rfl
abbrev TwoMetricsOnTheLine := @p235_l14 -- 235:14-16

/-- Supplied solution of Exercise A.1.1. When x and y are distinct,
the first leg already has length one, which bounds every distance.
No point has to be chosen from X. -/
theorem exercise_A_1_1 (X : Type*) : MetricConditions (UnitOffDiagonal (X := X)) := by
  have nonnegative (x y : X) : 0 ≤ UnitOffDiagonal x y := by
    unfold UnitOffDiagonal p235_l15
    split
    · exact le_rfl
    · exact zero_le_one
  refine ⟨nonnegative, ?_, ?_, ?_⟩
  · intro x y
    simp [UnitOffDiagonal, p235_l15]
  · intro x y
    by_cases same : x = y
    · subst y
      rfl
    simp [UnitOffDiagonal, p235_l15, same, Ne.symm same]
  · intro x y z
    by_cases same : x = y
    · subst y
      simp [UnitOffDiagonal, p235_l15]
    have first : UnitOffDiagonal x y = 1 := if_neg same
    have direct : UnitOffDiagonal x z ≤ 1 := by
      unfold UnitOffDiagonal p235_l15
      split
      · exact zero_le_one
      · exact le_rfl
    rw [first]
    exact direct.trans (le_add_of_nonneg_right (nonnegative y z))
abbrev UnitOffDiagonalIsMetric := @exercise_A_1_1 -- 235:23-24

/-- Counterexample to the assertion on p. 235, lines 16–17.
Exercise A.1.1 permits the discrete metric on the empty set, but
Definition A.1.10 would require a point of this set as a center. -/
theorem p235_l16_counterexample :
    ¬∃ center : Empty, ∃ bound : ℝ, ∀ x : Empty, UnitOffDiagonal center x ≤ bound := by
  rintro ⟨center, _⟩
  exact Empty.elim center
abbrev EmptySpaceHasNoCenter := @p235_l16_counterexample -- 235:16-17

/-- Correction of p. 235, lines 16–17. With a point available as
center, the entire discrete space lies at distance at most one. -/
theorem p235_l16_corrected {X : Type*} [MetricSpace X] [Nonempty X]
    (discrete : ∀ x y : X, x ≠ y → dist x y = 1) :
    BoundedAboutSomePoint (univ : Set X) := by
  obtain ⟨center⟩ := ‹Nonempty X›
  refine ⟨center, 1, ?_⟩
  intro x _
  by_cases same : center = x
  · rw [same, dist_self]
    exact zero_le_one
  · exact (discrete center x same).le
abbrev NonemptyDiscreteBound := @p235_l16_corrected -- 235:16-17

/-- The diameter on p. 235 takes values in the extended nonnegative
reals. In particular an unbounded set may have diameter infinity. -/
abbrev p235_l20 {X : Type*} [PseudoEMetricSpace X] (S : Set X) := Metric.ediam S
abbrev DiameterBySupremum := @p235_l20 -- 235:20-22

/-- Verify the supremum formula of p. 235. The nested suprema range
over precisely the pairs of points of S, even when S is empty. -/
theorem diameterIsLeastUpperBound {X : Type*} [PseudoEMetricSpace X] (S : Set X) :
    IsLUB {d | ∃ x ∈ S, ∃ y ∈ S, d = edist x y} (DiameterBySupremum S) := by
  unfold DiameterBySupremum p235_l20 Metric.ediam
  constructor
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
  · intro bound upper
    exact iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
      upper ⟨x, hx, y, hy, rfl⟩

/-- Supplied solution of Exercise A.1.6(a). Recenter using the
triangle inequality. Taking the absolute value and adding one
ensures positivity even for an empty subset with a negative bound. -/
theorem exercise_A_1_6_a {X : Type*} [MetricSpace X] [Nonempty X] (S : Set X) :
    BoundedAboutSomePoint S ↔ ∀ p : X, ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, dist p x ≤ B := by
  constructor
  · rintro ⟨center, B, bound⟩ p
    refine ⟨|dist p center + B| + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one, ?_⟩
    intro x hx
    calc
      dist p x ≤ dist p center + dist center x := dist_triangle _ _ _
      _ ≤ dist p center + B := add_le_add le_rfl (bound x hx)
      _ ≤ |dist p center + B| := le_abs_self _
      _ ≤ |dist p center + B| + 1 := (lt_add_one _).le
  · intro everyCenter
    obtain ⟨center⟩ := ‹Nonempty X›
    obtain ⟨B, _, bound⟩ := everyCenter center
    exact ⟨center, B, bound⟩
abbrev RecenterBound := @exercise_A_1_6_a -- 236:30-32

/-- Supplied solution of Exercise A.1.6(b). A center bound gives
twice that bound for all pair distances. Conversely choose a point
of S and bound its distances by the finite supremum. -/
theorem exercise_A_1_6_b {X : Type*} [MetricSpace X] {S : Set X} (inhabited : S.Nonempty) :
    BoundedAboutSomePoint S ↔ DiameterBySupremum S < ⊤ := by
  have supremum := diameterIsLeastUpperBound S
  constructor
  · rintro ⟨center, B, bound⟩
    suffices DiameterBySupremum S ≤ ENNReal.ofReal (B + B) from
      lt_of_le_of_lt this ENNReal.ofReal_lt_top
    apply supremum.2
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    exact (dist_triangle_left x y center).trans (add_le_add (bound x hx) (bound y hy))
  · intro finite
    obtain ⟨center, member⟩ := inhabited
    refine ⟨center, (DiameterBySupremum S).toReal, ?_⟩
    intro x hx
    rw [dist_edist]
    exact ENNReal.toReal_mono finite.ne (supremum.1 ⟨center, member, x, hx, rfl⟩)
abbrev BoundedByDiameter := @exercise_A_1_6_b -- 236:33-33

/-- Boundedness criteria on p. 235, lines 18–22. Lebl directs the
reader to Exercise A.1.6. He notes that diameter is usually defined
only for nonempty sets. For the extra empty case we use the bottom
element zero of the extended nonnegative reals as the empty supremum. -/
theorem p235_l18 {X : Type*} [MetricSpace X] [Nonempty X] (S : Set X) :
    (BoundedAboutSomePoint S ↔ ∀ p : X, ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, dist p x ≤ B) ∧
    (BoundedAboutSomePoint S ↔ DiameterBySupremum S < ⊤) := by
  refine ⟨RecenterBound S, ?_⟩
  rcases Set.eq_empty_or_nonempty S with empty | inhabited
  · subst S
    constructor
    · intro _
      change Metric.ediam (∅ : Set X) < ⊤
      rw [Metric.ediam_empty]
      exact ENNReal.zero_lt_top
    · intro _
      obtain ⟨center⟩ := ‹Nonempty X›
      exact ⟨center, 0, fun x hx => (Set.notMem_empty x hx).elim⟩
  · exact BoundedByDiameter inhabited
abbrev BoundednessCriteria := @p235_l18 -- 235:18-22

/-- Supplied solution of Exercise A.1.7(a). Index n denotes
Lebl's positive integer n + 1. Pull back the real metric along
this enumeration, which exceeds every proposed real bound. -/
theorem exercise_A_1_7_a :
    ∃ d : ℕ → ℕ → ℝ, MetricConditions d ∧ ¬∃ n : ℕ, ∃ B : ℝ, ∀ m : ℕ, d n m ≤ B := by
  let number (n : ℕ) : ℝ := (n : ℝ) + 1
  have injective : Function.Injective number := by
    intro n m same
    exact Nat.cast_injective (R := ℝ) (add_right_cancel same)
  refine ⟨fun n m => |number n - number m|, ?_, ?_⟩
  · refine ⟨fun n m => RealLineMetric.1 (number n) (number m), ?_, ?_, ?_⟩
    · intro n m
      exact (RealLineMetric.2.1 (number n) (number m)).trans injective.eq_iff
    · intro n m
      exact RealLineMetric.2.2.1 (number n) (number m)
    · intro n m k
      exact RealLineMetric.2.2.2 (number n) (number m) (number k)
  · rintro ⟨center, B, bound⟩
    obtain ⟨m, large⟩ := exists_nat_gt (B + number center)
    have beyond : B < number m - number center :=
      lt_sub_iff_add_lt.mpr (large.trans (lt_add_one _))
    have estimate : |number center - number m| ≤ B := bound m
    rw [abs_sub_comm] at estimate
    exact beyond.not_ge ((le_abs_self _).trans estimate)
abbrev UnboundedNaturals := @exercise_A_1_7_a -- 236:34-35

/-- Supplied solution of Exercise A.1.7(b). Index zero is the
first positive integer in Lebl's enumeration. Use it as center
and bound both possible discrete distances by one. -/
theorem exercise_A_1_7_b :
    ∃ d : ℕ → ℕ → ℝ, MetricConditions d ∧ ∃ n : ℕ, ∃ B : ℝ, ∀ m : ℕ, d n m ≤ B := by
  refine ⟨UnitOffDiagonal, UnitOffDiagonalIsMetric ℕ, 0, 1, ?_⟩
  intro m
  unfold UnitOffDiagonal p235_l15
  split
  · exact zero_le_one
  · exact le_rfl
abbrev BoundedNaturals := @exercise_A_1_7_b -- 236:36-36

/-- Supplied solution of Exercise A.1.7(c). Assign a different
rational to each positive integer, using all the rationals. Their
ordinary distances make every point a limit of other points. -/
theorem exercise_A_1_7_c :
    ∃ d : ℕ → ℕ → ℝ, MetricConditions d ∧
      ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, m ≠ n ∧ d n m < ε := by
  let enumeration : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let value (n : ℕ) : ℝ := enumeration n
  have injective : Function.Injective value :=
    (Rat.cast_injective (α := ℝ)).comp enumeration.injective
  refine ⟨fun n m => |value n - value m|, ?_, ?_⟩
  · refine ⟨fun n m => RealLineMetric.1 (value n) (value m), ?_, ?_, ?_⟩
    · intro n m
      exact (RealLineMetric.2.1 (value n) (value m)).trans injective.eq_iff
    · intro n m
      exact RealLineMetric.2.2.1 (value n) (value m)
    · intro n m k
      exact RealLineMetric.2.2.2 (value n) (value m) (value k)
  · intro n ε positive
    obtain ⟨q, above, below⟩ := exists_rat_btwn (lt_add_of_pos_right (value n) positive)
    obtain ⟨m, index⟩ := enumeration.surjective q
    have atIndex : value m = (q : ℝ) := congrArg (fun r : ℚ => (r : ℝ)) index
    refine ⟨m, ?_, ?_⟩
    · intro same
      exact above.ne ((congrArg value same.symm).trans atIndex)
    · change |value n - value m| < ε
      rw [atIndex, abs_sub_comm, abs_of_pos (sub_pos.mpr above)]
      exact sub_lt_iff_lt_add.mpr (below.trans_eq (add_comm _ _))
abbrev NaturalsWithoutIsolatedPoints := @exercise_A_1_7_c -- 236:37-38

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
