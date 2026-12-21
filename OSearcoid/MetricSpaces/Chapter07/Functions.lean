import OSearcoid.MetricSpaces.Chapter07.Bounds
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Bornology Set Filter Metric Chapter01 Chapter06
open scoped Topology ENNReal
variable {X Y : Type*} [MetricSpace Y]

abbrev definition_7_4_1 (f : X → Y) := IsBounded (range f)
abbrev BoundedFunction {X Y : Type*} [MetricSpace Y] := @definition_7_4_1 X Y _

def BMap (X Y : Type*) [MetricSpace Y] := {f : X → Y // BoundedFunction f}

def discrepancy (f g : X → Y) : ℝ := ⨆ x, dist (f x) (g x)
def controlled (f g : X → Y) := BddAbove (range fun x => dist (f x) (g x))

theorem p124_l33 {f g : X → Y} (first : BoundedFunction f) (second : BoundedFunction g) :
    controlled f g := by
  let combined := first.union second
  refine ⟨diam (range f ∪ range g), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact dist_le_diam_of_mem combined (.inl (mem_range_self x)) (.inr (mem_range_self x))
abbrev TwoBoundedRangesControlPointwiseDistances := @p124_l33

theorem evalGap (f g : BMap X Y) (x : X) :
    dist (f.val x) (g.val x) ≤ discrepancy f.val g.val :=
  le_ciSup (p124_l33 f.property g.property) x

variable [Nonempty X]

theorem theorem_7_4_2 :
    IsMetric (fun f g : BMap X Y => discrepancy f.val g.val) := by
  refine ⟨fun f g => dist_nonneg.trans (evalGap f g (Classical.arbitrary X)), ?_, ?_, ?_⟩
  · intro f g
    refine ⟨fun equality => Subtype.ext (funext fun x => dist_le_zero.mp
      ((evalGap f g x).trans_eq equality)), ?_⟩
    rintro rfl
    simp [discrepancy]
  · intro f g
    unfold discrepancy
    exact iSup_congr fun x => dist_comm _ _
  intro f g h
  exact ciSup_le fun x => (dist_triangle _ (g.val x) _).trans
    (add_le_add (evalGap f g x) (evalGap g h x))
abbrev SupremumMetricOnBoundedFunctions := @theorem_7_4_2

instance : MetricSpace (BMap X Y) := theorem_7_4_2.toSpace

theorem example_7_4_3 (f g : BMap X ℝ) :
    dist f g = ⨆ x, |f.val x - g.val x| := by
  change discrepancy _ _ = _
  simp only [discrepancy, Real.dist_eq]
abbrev RealFunctionMetricNeedsNoDomainMetric := @example_7_4_3

omit [Nonempty X] in
theorem boundedIffInfinity {E : Type*} [NormedAddCommGroup E] (f : X → E) :
    BoundedFunction f ↔ Memℓp f ∞ := by
  rw [BoundedFunction, definition_7_4_1, isBounded_iff_forall_norm_le, memℓp_infty_iff]
  simp only [BddAbove, mem_upperBounds, forall_mem_range]

def example_7_4_3_algebra (X 𝕜 : Type*) [NormedField 𝕜] : Subalgebra 𝕜 (X → 𝕜) where
  carrier := {f | BoundedFunction f}
  mul_mem' := fun {f g} first second => (boundedIffInfinity _).mpr
    (((boundedIffInfinity f).mp first).infty_mul ((boundedIffInfinity g).mp second))
  add_mem' := fun {f g} first second => (boundedIffInfinity _).mpr
    (((boundedIffInfinity f).mp first).add ((boundedIffInfinity g).mp second))
  algebraMap_mem' := fun scalar => (boundedIffInfinity _).mpr (algebraMap_memℓp_infty scalar)
abbrev BoundedScalarFunctionsFormASubalgebra := @example_7_4_3_algebra

def definition_7_5_1 (f : X → ℝ) :=
  BoundedFunction f ∧ ∃ a b, f a = sInf (range f) ∧ f b = sSup (range f)
abbrev AttainsBounds {X : Type*} := @definition_7_5_1 X

omit [Nonempty X] in
theorem p126_l08 (f : X → ℝ) : AttainsBounds f ↔
    ∃ a b, IsLeast (range f) (f a) ∧ IsGreatest (range f) (f b) := by
  constructor
  · rintro ⟨bound, a, b, minimum, maximum⟩
    exact ⟨a, b, ⟨mem_range_self _, fun _ member => minimum.trans_le
      (csInf_le bound.bddBelow member)⟩, mem_range_self _,
      fun _ member => (le_csSup bound.bddAbove member).trans_eq maximum.symm⟩
  rintro ⟨a, b, minimum, maximum⟩
  exact ⟨isBounded_of_bddAbove_of_bddBelow ⟨_, maximum.2⟩ ⟨_, minimum.2⟩,
    a, b, minimum.csInf_eq.symm, maximum.csSup_eq.symm⟩
abbrev AttainmentExactlyByTwoExtremalValues := @p126_l08

theorem theorem_7_5_2 {f : X → ℝ} (bound : BoundedFunction f) (closed : IsClosed (range f)) :
    AttainsBounds f := by
  obtain ⟨a, minimum⟩ := closed.csInf_mem (range_nonempty f) bound.bddBelow
  obtain ⟨b, maximum⟩ := closed.csSup_mem (range_nonempty f) bound.bddAbove
  exact ⟨bound, a, b, minimum, maximum⟩
abbrev NonemptyClosedBoundedRealRangeAttainsBounds := @theorem_7_5_2

theorem exercise_7_5 : ∃ f : ℝ → ℝ, AttainsBounds f ∧ ¬ IsClosed (range f) := by
  let f := fun x : ℝ => if x ∈ Ioo (0 : ℝ) 1 then x else if x = 1 then 1 else -1
  have low : f 0 = -1 := by norm_num [f]
  have high : f 1 = 1 := by norm_num [f]
  have values (x : ℝ) : f x ∈ Icc (-1 : ℝ) 1 ∧ f x ≠ 0 := by
    unfold f
    split_ifs with inside
    · exact ⟨⟨by linarith [inside.1], inside.2.le⟩, inside.1.ne'⟩
    all_goals norm_num
  refine ⟨f, (p126_l08 f).mpr ⟨0, 1, ⟨mem_range_self _, ?_⟩, mem_range_self _, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact low.trans_le (values x).1.1
  · rintro _ ⟨x, rfl⟩; exact (values x).1.2.trans_eq high.symm
  intro closed
  have inside : Ioo (0 : ℝ) 1 ⊆ range f := fun x hx => ⟨x, if_pos hx⟩
  have included := closure_minimal inside closed
  rw [closure_Ioo zero_ne_one] at included
  obtain ⟨x, zero⟩ := included (left_mem_Icc.mpr zero_le_one)
  exact (values x).2 zero
abbrev AttainedExtremaDoNotForceClosedRange := exercise_7_5

end OSearcoid.MetricSpaces.Chapter07
