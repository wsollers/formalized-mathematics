import Vasudeva.MetricSpaces.Chapter02.Subspaces
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric TopologicalSpace Chapter01
open scoped ENNReal Topology
variable {X : Type*} [MetricSpace X] {B : Set (Set X)}

def definition_2_3_1 (x : X) (B : Set (Set X)) : Prop :=
  (∀ U ∈ B, IsOpen U ∧ x ∈ U) ∧
    ∀ G, IsOpen G → x ∈ G → ∃ U ∈ B, U ⊆ G
abbrev LocalOpenBase := @definition_2_3_1

theorem example_2_3_2_i (x : Tuple 2 2) : definition_2_3_1 x (ball x '' Ioi 0) := by
  constructor
  · rintro _ ⟨r, positive, rfl⟩
    exact ⟨isOpen_ball, mem_ball_self positive⟩
  · intro G opened inside
    obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ inside
    exact ⟨_, ⟨r, positive, rfl⟩, fits⟩
abbrev LocalDiskBase := example_2_3_2_i

def ellipse (x : Tuple 2 2) (t : ℝ) :=
  {y : Tuple 2 2 | (y 0 - x 0)^2 + 2 * (y 1 - x 1)^2 < t}
theorem example_2_3_2_ii (x : Tuple 2 2) : definition_2_3_1 x (ellipse x '' Ioi 0) := by
  constructor
  · rintro _ ⟨t, positive, rfl⟩
    refine ⟨isOpen_lt ?_ continuous_const, by simpa [ellipse] using (show 0 < t from positive)⟩
    fun_prop
  · intro G opened inside
    obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ inside
    refine ⟨_, ⟨r^2, sq_pos_of_pos positive, rfl⟩, fun y member => fits
      ((example_2_1_2_ii x y positive).mpr ?_)⟩
    change (y 0 - x 0)^2 + 2 * (y 1 - x 1)^2 < r^2 at member
    linarith [sq_nonneg (y 1 - x 1)]
abbrev LocalEllipseBase := example_2_3_2_ii

def rationalIntervals : Set (Set ℝ) :=
  (fun q : ℚ × ℚ => Ioo (q.1 : ℝ) (q.2 : ℝ)) '' {q | q.1 < q.2}

theorem example_2_3_2_iii (x : ℝ) :
    let family := {I ∈ rationalIntervals | x ∈ I}
    family.Countable ∧ definition_2_3_1 x family := by
  intro family
  refine ⟨((to_countable _).image _).mono (show family ⊆ rationalIntervals from fun _ h => h.1),
    ?_, ?_⟩
  · rintro _ ⟨⟨_, _, rfl⟩, inside⟩
    exact ⟨isOpen_Ioo, inside⟩
  · intro G opened inside
    obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ inside
    rw [Real.ball_eq_Ioo] at fits
    obtain ⟨a, left, below⟩ := exists_rat_btwn (show x-r < x by linarith)
    obtain ⟨b, above, right⟩ := exists_rat_btwn (show x < x+r by linarith)
    exact ⟨_, ⟨⟨(a,b), by change a < b; exact_mod_cast below.trans above, rfl⟩, below, above⟩,
      (Ioo_subset_Ioo left.le right.le).trans fits⟩
abbrev LocalRationalIntervals := example_2_3_2_iii

abbrev PositiveRat := {q : ℚ // 0 < (q : ℝ)}
theorem proposition_2_3_3 (x : X) :
    let family := range fun q : PositiveRat => ball x (q.val : ℝ)
    family.Countable ∧ definition_2_3_1 x family := by
  intro family
  refine ⟨countable_range _, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨isOpen_ball, mem_ball_self q.property⟩
  · intro G opened inside
    obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ inside
    obtain ⟨q, lower, upper⟩ := exists_rat_btwn positive
    exact ⟨_, ⟨⟨q, lower⟩, rfl⟩, (ball_subset_ball upper.le).trans fits⟩
abbrev RationalRadiusLocalBase := @proposition_2_3_3

def definition_2_3_4 (B : Set (Set X)) := ∅ ∉ B ∧ IsTopologicalBasis B
abbrev NonemptyOpenBasis := @definition_2_3_4

theorem p090_l04 (nonempty : ∅ ∉ B) (opened : ∀ U ∈ B, IsOpen U) :
    (definition_2_3_4 B ↔ ∀ G, IsOpen G → ∃ S ⊆ B, G = ⋃₀ S) ∧
    (definition_2_3_4 B ↔ ∀ x G, x ∈ G → IsOpen G → ∃ U ∈ B, x ∈ U ∧ U ⊆ G) := by
  have localTest : definition_2_3_4 B ↔ ∀ x G, x ∈ G → IsOpen G → ∃ U ∈ B, x ∈ U ∧ U ⊆ G :=
    ⟨fun basis _ _ => basis.2.exists_subset_of_mem_open,
      fun localBase => ⟨nonempty, isTopologicalBasis_of_isOpen_of_nhds opened localBase⟩⟩
  refine ⟨⟨fun basis _ => basis.2.open_eq_sUnion, fun cover => localTest.mpr ?_⟩, localTest⟩
  intro x G inside openG
  obtain ⟨S, within, rfl⟩ := cover G openG
  obtain ⟨U, member, belongs⟩ := inside
  exact ⟨U, within member, belongs, subset_sUnion_of_mem member⟩
abbrev EquivalentBasisTests := @p090_l04

theorem proposition_2_3_5 (X : Type*) [MetricSpace X] :
    definition_2_3_4 {U : Set X | ∃ x, definition_2_1_3 x U} := by
  constructor
  · rintro ⟨x, r, positive, equal⟩
    exact (show (ball x r).Nonempty from ⟨x, mem_ball_self positive⟩).ne_empty equal.symm
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨x, r, _, rfl⟩; exact isOpen_ball
    · intro x G inside opened
      obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ inside
      exact ⟨_, ⟨x, r, positive, rfl⟩, mem_ball_self positive, fits⟩
abbrev AllBallsBasis := @proposition_2_3_5

theorem definition_2_3_6 (X : Type*) [MetricSpace X] :
    SecondCountableTopology X ↔ ∃ B : Set (Set X), B.Countable ∧ definition_2_3_4 B := by
  constructor
  · intro second
    letI := second
    exact ⟨_, countable_countableBasis X, empty_notMem_countableBasis X, isBasis_countableBasis X⟩
  · rintro ⟨B, countable, _, basis⟩
    exact basis.secondCountableTopology countable
abbrev SecondCountabilityTest := @definition_2_3_6
theorem p090_l19 (X : Type*) [MetricSpace X] : FirstCountableTopology X := inferInstance
abbrev MetricFirstCountability := @p090_l19

theorem example_2_3_7_i : rationalIntervals.Countable ∧ definition_2_3_4 rationalIntervals := by
  refine ⟨(to_countable _).image _, ?_, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · rintro ⟨⟨a,b⟩, order, equality⟩
    exact (nonempty_Ioo.mpr (show (a : ℝ) < b by exact_mod_cast (show a < b from order))).ne_empty
      equality
  · rintro _ ⟨_, _, rfl⟩; exact isOpen_Ioo
  · intro x U inside opened
    obtain ⟨I, ⟨rational, contains⟩, fits⟩ := (example_2_3_2_iii x).2.2 U opened inside
    exact ⟨I, rational, contains, fits⟩
abbrev RationalIntervalBasis := example_2_3_7_i

def rationalBalls (D : Set X) := range fun pair : D × PositiveRat =>
  ball (pair.1 : X) (pair.2.val : ℝ)

theorem p094_l38 {D : Set X} (countable : D.Countable) (dense : Dense D) :
    (rationalBalls D).Countable ∧ definition_2_3_4 (rationalBalls D) := by
  letI := countable.to_subtype
  refine ⟨countable_range _, ?_, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · rintro ⟨⟨x,q⟩, equality⟩
    exact (show (ball (x : X) q.val).Nonempty from ⟨_, mem_ball_self q.property⟩).ne_empty equality
  · rintro _ ⟨_, rfl⟩; exact isOpen_ball
  · intro x G member opened
    obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ member
    obtain ⟨q, lower, upper⟩ := exists_rat_btwn (half_pos positive)
    obtain ⟨y, belongs, near⟩ := Metric.mem_closure_iff.mp (dense x) _ lower
    refine ⟨_, ⟨(⟨y, belongs⟩, ⟨q, lower⟩), rfl⟩, near, fun z inside => fits ?_⟩
    change dist z y < q at inside
    rw [mem_ball]
    linarith [dist_triangle_right z x y]
abbrev DenseCenterBasis := @p094_l38

def rationalTuples (p : ℝ≥0∞) (n : ℕ) :=
  range fun v : Fin n → ℚ => (WithLp.toLp p (fun i => (v i : ℝ)) : Tuple p n)

theorem example_2_3_13_ii (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    (rationalTuples p n).Countable ∧ Dense (rationalTuples p n) := by
  have rational : DenseRange (Pi.map (fun _ : Fin n => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  let coordinates := (PiLp.homeomorph p (fun _ : Fin n => ℝ)).symm
  exact ⟨countable_range _, coordinates.surjective.denseRange.comp rational coordinates.continuous⟩
abbrev DenseRationalTuples := @example_2_3_13_ii

theorem example_2_3_7_ii (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    (rationalBalls (rationalTuples p n)).Countable ∧
      definition_2_3_4 (rationalBalls (rationalTuples p n)) :=
  p094_l38 (example_2_3_13_ii p n).1 (example_2_3_13_ii p n).2
abbrev RationalPowerBallBasis := @example_2_3_7_ii

theorem example_2_3_7_iii (unit : UnitDiscrete X) :
    (∀ B : Set (Set X), definition_2_3_4 B → ∀ x, {x} ∈ B) ∧
      (¬Countable X → ¬SecondCountableTopology X) := by
  have contains (B : Set (Set X)) (basis : definition_2_3_4 B) (x : X) : {x} ∈ B := by
    obtain ⟨U, member, inside, fits⟩ := basis.2.exists_subset_of_mem_open
      (mem_singleton x) (example_2_1_6_iii unit _)
    exact (Subset.antisymm fits (singleton_subset_iff.mpr inside)) ▸ member
  refine ⟨contains, fun uncountable second => ?_⟩
  obtain ⟨B, countable, basis⟩ := (definition_2_3_6 X).mp second
  letI := countable.to_subtype
  exact uncountable (Function.Injective.countable (f := fun x => (⟨{x}, contains B basis x⟩ : B))
    (fun _ _ equal => singleton_injective (congrArg Subtype.val equal)))
abbrev DiscreteBasisObstruction := @example_2_3_7_iii

theorem p090_l36_counterexample :
    ∅ ∈ (preimage (Subtype.val : Ioi (0 : ℝ) → ℝ)) '' rationalIntervals := by
  refine ⟨Ioo (-1) 0, ⟨(-1,0), by norm_num, by norm_num⟩, ?_⟩
  exact eq_empty_of_forall_notMem fun x member => x.property.not_ge member.2.le
abbrev EmptyTraceException := p090_l36_counterexample

-- `\ {∅}` added because of Errata Vasudeva-014.
theorem p090_l36_corrected (basis : definition_2_3_4 B) (countable : B.Countable) (Y : Set X) :
    let traces := (preimage (Subtype.val : Y → X) '' B) \ {∅}
    traces.Countable ∧ definition_2_3_4 traces ∧ SecondCountableTopology Y := by
  intro traces
  have small : traces.Countable := (countable.image _).mono sdiff_subset
  have relative : IsTopologicalBasis traces := (basis.2.induced (Subtype.val : Y → X)).sdiff_empty
  exact ⟨small, ⟨fun member => member.2 rfl, relative⟩, relative.secondCountableTopology small⟩
abbrev NonemptyTraceBasis := @p090_l36_corrected

end Vasudeva.MetricSpaces.Chapter02
