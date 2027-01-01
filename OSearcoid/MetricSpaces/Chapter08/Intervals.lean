import OSearcoid.MetricSpaces.Chapter08.Cubic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Real Filter Metric Chapter03
open scoped Topology

theorem example_8_3_6 (p q : Polynomial ℝ) :
    Continuous exp ∧ ContinuousOn log (Ioi 0) ∧ Continuous (fun x => p.eval x) ∧
    ContinuousOn (fun x => p.eval x / q.eval x) {x | q.eval x ≠ 0} ∧
    Continuous sin ∧ Continuous cos ∧ ContinuousOn tan {x | cos x ≠ 0} ∧
    Continuous (fun x : ℝ => |x|) :=
  ⟨continuous_exp, fun _ pos => (continuousAt_log (ne_of_gt pos)).continuousWithinAt,
    p.continuous, p.continuous.continuousOn.div q.continuous.continuousOn (fun _ h => h),
    continuous_sin, continuous_cos, fun _ h => (continuousAt_tan.mpr h).continuousWithinAt,
    continuous_id.abs⟩
abbrev ElementaryRealFunctionsOnTheirNaturalDomains := example_8_3_6

theorem p149_l07 {f g : ℝ → ℝ} (first : Continuous f) (second : Continuous g) (c : ℝ) :
    Continuous (f + g) ∧ Continuous (f * g) ∧ Continuous (fun x => c * f x) ∧
      ContinuousOn (fun x => f x / g x) {x | g x ≠ 0} :=
  ⟨first.add second, first.mul second, continuous_const.mul first,
    first.continuousOn.div second.continuousOn (fun _ h => h)⟩
abbrev RealArithmeticPreservesContinuityOnTheAppropriateDomain := @p149_l07

def tangentBranch (n : ℤ) := Ioo ((2 * n - 1) * π / 2) ((2 * n + 1) * π / 2)

theorem p149_l17 (n : ℤ) : tan (n * π) = 0 ∧
    StrictMonoOn tan (tangentBranch n) ∧ ContinuousOn tan (tangentBranch n) := by
  have shift {x : ℝ} (member : x ∈ tangentBranch n) :
      x - n * π ∈ Ioo (-(π/2)) (π/2) := by
    constructor <;> linarith [member.1, member.2]
  refine ⟨tan_int_mul_pi _, ?_, ?_⟩
  · intro x hx y hy order
    simpa [tan_sub_int_mul_pi] using strictMonoOn_tan (shift hx) (shift hy)
      (sub_lt_sub_right order ((n:ℝ)*π))
  intro x hx
  have localLimit := continuousAt_tan.mpr
    (cos_pos_of_mem_Ioo (shift hx)).ne'
  simpa only [Function.comp_def, tan_sub_int_mul_pi] using
    (localLimit.comp (f := fun t : ℝ => t - n * π) (x := x)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt (s := tangentBranch n)
abbrev ShiftedTangentBranchesIncreaseContinuouslyThroughTheirZeros := p149_l17

def RealTrace (S : Set ℝ) := ∃ f : ℝ → ℝ, Continuous f ∧ range f = S

theorem intervalTrace {a b : ℝ} (ordered : a < b) : RealTrace (Ioo a b) := by
  let f := fun x => (a + b * exp x) / (1 + exp x)
  refine ⟨f, Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity), ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have positive : 0 < 1 + exp x := by positivity
    exact ⟨(lt_div_iff₀ positive).mpr (by nlinarith [mul_lt_mul_of_pos_right ordered (exp_pos x)]),
      (div_lt_iff₀ positive).mpr (by linarith)⟩
  rintro ⟨left, right⟩
  have positive := div_pos (sub_pos.mpr left) (sub_pos.mpr right)
  refine ⟨log ((y-a)/(b-y)), ?_⟩
  rw [show ∀ x, f x = (a + b * exp x)/(1 + exp x) by intro; rfl, exp_log positive,
    div_eq_iff (by positivity)]
  have nonzero := (sub_pos.mpr right).ne'
  field_simp
  <;> ring

theorem exercise_8_7 {S : Set ℝ} (nonempty : S.Nonempty) (interval : OrdConnected S) :
    ∃ f : ℝ → ℝ, Continuous f ∧ range f = S := by
  let a := sInf S
  let b := sSup S
  have choices := (isPreconnected_iff_ordConnected.mpr interval).mem_intervals
  simp only [mem_insert_iff, mem_singleton_iff] at choices
  change RealTrace S
  rcases choices with closed | halfLeft | halfRight | openBoth | left | above | right | below |
    full | empty
  · change S = Icc a b at closed
    have order : a ≤ b := nonempty_Icc.mp (closed ▸ nonempty)
    rw [closed]
    refine ⟨fun x => max a (min x b), by fun_prop, Subset.antisymm ?_ ?_⟩
    · exact range_subset_iff.mpr fun x => ⟨le_max_left _ _, max_le order (min_le_right _ _)⟩
    exact fun x member => ⟨x, by
      change max a (min x b) = x
      rw [min_eq_left member.2, max_eq_right member.1]⟩
  · change S = Ico a b at halfLeft
    have order : a < b := nonempty_Ico.mp (halfLeft ▸ nonempty)
    rw [halfLeft]
    refine ⟨fun x => max a (b - exp x), by fun_prop, Subset.antisymm
      (range_subset_iff.mpr fun x => ⟨le_max_left _ _, max_lt order
        (sub_lt_self _ (exp_pos x))⟩) ?_⟩
    intro x member
    exact ⟨log (b-x), by
      change max a (b - exp (log (b-x))) = x
      rw [exp_log (sub_pos.mpr member.2), sub_sub_cancel, max_eq_right member.1]⟩
  · change S = Ioc a b at halfRight
    have order : a < b := nonempty_Ioc.mp (halfRight ▸ nonempty)
    rw [halfRight]
    refine ⟨fun x => min b (a + exp x), by fun_prop, Subset.antisymm
      (range_subset_iff.mpr fun x => ⟨lt_min order (lt_add_of_pos_right _ (exp_pos x)),
        min_le_left _ _⟩) ?_⟩
    intro x member
    exact ⟨log (x-a), by
      change min b (a + exp (log (x-a))) = x
      rw [exp_log (sub_pos.mpr member.1), add_comm a (x-a), sub_add_cancel, min_eq_right member.2]⟩
  · rw [openBoth] at nonempty ⊢
    exact intervalTrace (nonempty_Ioo.mp nonempty)
  · change S = Ici a at left
    rw [left]
    exact ⟨fun x => max a x, by fun_prop, Subset.antisymm
      (range_subset_iff.mpr fun x => mem_Ici.mpr (le_max_left a x)) (fun x h => ⟨x, max_eq_right h⟩)⟩
  · change S = Ioi a at above
    rw [above]
    exact ⟨fun x => a + exp x, by fun_prop, Subset.antisymm
      (range_subset_iff.mpr fun x => lt_add_of_pos_right _ (exp_pos x))
      (fun x h => ⟨log (x-a), by
        change a + exp (log (x-a)) = x
        rw [exp_log (sub_pos.mpr h), add_comm a (x-a), sub_add_cancel]⟩)⟩
  · change S = Iic b at right
    rw [right]
    exact ⟨fun x => min b x, by fun_prop, Subset.antisymm
      (range_subset_iff.mpr fun x => mem_Iic.mpr (min_le_left b x)) (fun x h => ⟨x, min_eq_right h⟩)⟩
  · change S = Iio b at below
    rw [below]
    exact ⟨fun x => b - exp x, by fun_prop, Subset.antisymm
      (range_subset_iff.mpr fun x => sub_lt_self _ (exp_pos x))
      (fun x h => ⟨log (b-x), by
        change b - exp (log (b-x)) = x
        rw [exp_log (sub_pos.mpr h), sub_sub_cancel]⟩)⟩
  · exact ⟨id, continuous_id, range_id.trans full.symm⟩
  exact (nonempty.ne_empty empty).elim
abbrev AllNonemptyRealIntervalsAreContinuousImagesOfTheLine := @exercise_8_7

theorem exercise_8_8_forward {S : Set ℝ}
    (test : ∀ f : S → ℝ, Continuous f → IsClosed (range f)) : IsClosed S := by
  simpa using test Subtype.val continuous_subtype_val
abbrev ClosedRangeTestImpliesClosedDomain := @exercise_8_8_forward

theorem exercise_8_8_counterexample :
    ∃ S : Set ℝ, S.Nonempty ∧ IsClosed S ∧ ∃ f : S → ℝ, Continuous f ∧ ¬ IsClosed (range f) := by
  refine ⟨univ, univ_nonempty, isClosed_univ, fun x => exp x.val,
    continuous_exp.comp continuous_subtype_val, ?_⟩
  have equality : range (fun x : (univ : Set ℝ) => exp x.val) = range exp :=
    Subset.antisymm (range_subset_iff.mpr fun _ => mem_range_self _)
      (by rintro _ ⟨x, rfl⟩; exact ⟨⟨x, trivial⟩, rfl⟩)
  rw [equality, Real.range_exp]; exact rayNotClosed
abbrev ExponentialRefutesClosedRangesOnClosedDomains := exercise_8_8_counterexample

def planeGraph (S : Set ℝ) (f : ℝ → ℝ) : Set Plane := {p | p 0 ∈ S ∧ p 1 = f (p 0)}

theorem p302_l27 {S : Set ℝ} (notClosed : ¬ IsClosed S) :
    ¬ IsClosed (planeGraph S (fun _ => 0)) := by
  intro closed
  have continuous : Continuous (fun t : ℝ => t • (!₂[1,0] : Plane)) := by fun_prop
  apply notClosed
  simpa [planeGraph, preimage, Set.setOf_mem_eq] using closed.preimage continuous
abbrev ZeroGraphDetectsNonclosedDomains := @p302_l27

theorem p302_l30 {S : Set ℝ} (hasPoint : S.Nonempty) (closed : IsClosed S)
    (f : ℝ → ℝ) (p : Plane) (outside : p 0 ∉ S) :
    0 < infDist (p 0) S ∧ infDist (p 0) S ≤ infDist p (planeGraph S f) := by
  obtain ⟨x, member⟩ := hasPoint
  refine ⟨(closed.notMem_iff_infDist_pos ⟨_, member⟩).mp outside,
    (isGLB_infDist (x := p) (s := planeGraph S f) ⟨!₂[x,f x], member, rfl⟩).2 ?_⟩
  rintro _ ⟨q, onGraph, rfl⟩
  refine (infDist_le_dist_of_mem onGraph.1).trans ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact (planeGaps p q).1
abbrev ExteriorFirstCoordinateBoundsEuclideanGraphClearance := @p302_l30

theorem p302_l31 {S : Set ℝ} {f : ℝ → ℝ} (continuous : ContinuousOn f S)
    (p : Plane) (member : p 0 ∈ S) (outside : p 1 ≠ f (p 0)) :
    ∃ δ > 0, δ < |p 1 - f (p 0)| / 2 ∧
      ∀ q ∈ planeGraph S f, δ ≤ |q 0 - p 0| ∨ |p 1 - f (p 0)| / 2 < |q 1 - p 1| := by
  have positive := half_pos (abs_pos.mpr (sub_ne_zero.mpr outside))
  obtain ⟨r, pos, close⟩ := Metric.continuousWithinAt_iff.mp (continuous _ member) _ positive
  refine ⟨min r (|p 1 - f (p 0)| / 2 / 2), lt_min pos (half_pos positive),
    (min_le_right _ _).trans_lt (half_lt_self positive), fun q onGraph => ?_⟩
  by_cases near : dist (q 0) (p 0) < r
  · right
    have estimate := close onGraph.1 near
    have triangle := dist_triangle_left (p 1) (f (p 0)) (f (q 0))
    rw [onGraph.2]
    simp only [Real.dist_eq] at triangle estimate
    linarith
  exact .inl ((min_le_left _ _).trans (by rwa [← Real.dist_eq, ← not_lt]))
abbrev VerticalGraphGapForcesHorizontalOrVerticalSeparation := @p302_l31

theorem p302_l36 {S : Set ℝ} (closed : IsClosed S) {f : ℝ → ℝ} (continuous : ContinuousOn f S) :
    IsClosed (planeGraph S f) := by
  apply isClosed_of_closure_subset
  intro p adherent
  have member : p 0 ∈ S := (closure_minimal (fun q onGraph => onGraph.1)
    (closed.preimage (show Continuous (fun q : Plane => q 0) by fun_prop))) adherent
  refine ⟨member, ?_⟩
  by_contra different
  obtain ⟨δ, positive, small, separated⟩ := p302_l31 continuous p member different
  obtain ⟨q, onGraph, near⟩ := Metric.mem_closure_iff.mp adherent δ positive
  rcases separated q onGraph with horizontal | vertical
  · exact near.not_ge (horizontal.trans (planeGaps p q).1)
  exact near.not_ge ((small.trans vertical).le.trans (planeGaps p q).2)
abbrev ContinuousFunctionsOnClosedRealDomainsHaveClosedPlaneGraphs := @p302_l36

-- Closed graphs replace closed ranges because of Errata OSearcoid-020.
theorem exercise_8_8_graph {S : Set ℝ} : IsClosed S ↔
    ∀ f : ℝ → ℝ, ContinuousOn f S → IsClosed (planeGraph S f) :=
  ⟨fun closed _ continuous => p302_l36 closed continuous,
    fun test => Classical.byContradiction fun notClosed =>
      p302_l27 notClosed (test _ continuousOn_const)⟩
abbrev GraphVersionOfTheClosedDomainCriterion := @exercise_8_8_graph

end OSearcoid.MetricSpaces.Chapter08
