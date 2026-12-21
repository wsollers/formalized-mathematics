import Vasudeva.MetricSpaces.Chapter03.Contractions
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Function Filter Topology MeasureTheory Chapter01
variable {I J : Set ℝ} {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x₀ y₀ : ℝ}

-- 144:87-94 A solution stays in the specified rectangle and differentiates within its interval.
def definition_3_7_8 (I J : Set ℝ) (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) (u : ℝ → ℝ) :=
  MapsTo u I J ∧ u x₀ = y₀ ∧ ∀ x ∈ I, HasDerivWithinAt u (f x (u x)) I x
abbrev InitialValueSolution := definition_3_7_8

-- 145:1-15 The integral equation includes the existence of each integral.
def definition_3_7_9 (I J : Set ℝ) (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) (u : ℝ → ℝ) :=
  MapsTo u I J ∧ ∀ x ∈ I, IntervalIntegrable (fun t => f t (u t)) volume x₀ x ∧
    u x = ODE.picard f x₀ y₀ u x
abbrev IntegralSolution := definition_3_7_9

lemma localSegment (interval : OrdConnected I) (base : x₀ ∈ I) {x : ℝ} (member : x ∈ I) :
    ∃ l r, Icc l r ⊆ I ∧ x₀ ∈ Icc l r ∧ x ∈ Icc l r ∧ Icc l r ∈ 𝓝[I] x := by
  have left : ∃ l ∈ I, l ≤ x ∧ Ici l ∈ 𝓝[I] x := by
    by_cases smaller : ∃ l ∈ I, l < x
    · obtain ⟨l, inside, lt⟩ := smaller
      exact ⟨l, inside, lt.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds lt)⟩
    · exact ⟨x, member, le_rfl, mem_of_superset self_mem_nhdsWithin
        fun t inside => le_of_not_gt fun lt => smaller ⟨t, inside, lt⟩⟩
  have right : ∃ r ∈ I, x ≤ r ∧ Iic r ∈ 𝓝[I] x := by
    by_cases larger : ∃ r ∈ I, x < r
    · obtain ⟨r, inside, lt⟩ := larger
      exact ⟨r, inside, lt.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds lt)⟩
    · exact ⟨x, member, le_rfl, mem_of_superset self_mem_nhdsWithin
        fun t inside => le_of_not_gt fun lt => larger ⟨t, inside, lt⟩⟩
  obtain ⟨l, low, le, before⟩ := left
  obtain ⟨r, high, ge, after⟩ := right
  refine ⟨min l x₀, max r x₀, interval.out ?_ ?_,
    ⟨min_le_right _ _, le_max_right _ _⟩,
    ⟨(min_le_left _ _).trans le, ge.trans (le_max_left _ _)⟩, ?_⟩
  · rcases min_choice l x₀ with eq | eq <;> simp [eq, low, base]
  · rcases max_choice r x₀ with eq | eq <;> simp [eq, high, base]
  · exact mem_of_superset (inter_mem before after)
      (fun _ inside => ⟨(min_le_left _ _).trans inside.1, inside.2.trans (le_max_left _ _)⟩)

-- 145:15-15 The integral identity forces continuity without assuming it of the unknown.
theorem p145_l15 (interval : OrdConnected I) (base : x₀ ∈ I)
    (solution : IntegralSolution I J f x₀ y₀ u) : ContinuousOn u I := by
  intro x member
  obtain ⟨l,r,subset,start,inside,near⟩ := localSegment interval base member
  have order := start.1.trans start.2
  have finite := (solution.2 l (subset (left_mem_Icc.mpr order))).1.symm.trans
    (solution.2 r (subset (right_mem_Icc.mpr order))).1
  have regular := intervalIntegral.continuousOn_primitive_interval' finite
    (show x₀ ∈ uIcc l r by rwa [uIcc_of_le order])
  rw [uIcc_of_le order] at regular
  have agrees : EqOn u (ODE.picard f x₀ y₀ u) (Icc l r) :=
    fun _ within => (solution.2 _ (subset within)).2
  have continuous : ContinuousOn (ODE.picard f x₀ y₀ u) (Icc l r) := continuousOn_const.add regular
  exact (continuous.congr agrees x inside).mono_of_mem_nhdsWithin near
abbrev IntegralSolutionContinuous := @p145_l15

-- 145:16-34 Equivalence of integral and differential solutions on an arbitrary interval.
theorem proposition_3_7_10 (interval : OrdConnected I) (base : x₀ ∈ I)
    (regular : ContinuousOn (uncurry f) (I ×ˢ J)) :
    InitialValueSolution I J f x₀ y₀ u ↔ IntegralSolution I J f x₀ y₀ u := by
  constructor
  · rintro ⟨stable, rfl, derivative⟩
    have continuous := HasDerivWithinAt.continuousOn derivative
    have composed : ContinuousOn (fun t => f t (u t)) I :=
      regular.comp (continuousOn_id.prodMk continuous) (fun _ within => ⟨within, stable within⟩)
    refine ⟨stable, fun x inside => ?_⟩
    have subset : uIcc x₀ x ⊆ I := by
      rcases le_total x₀ x with order | order
      · rw [uIcc_of_le order]; exact interval.out base inside
      · rw [uIcc_of_ge order]; exact interval.out inside base
    exact ⟨(composed.mono subset).intervalIntegrable,
      (ODE.picard_eq_of_hasDerivAt (regular.mono (prod_mono subset (Subset.refl _)))
        (fun t within => (derivative t (subset within)).mono subset)
        (fun _ within => stable (subset within))).symm⟩
  intro solution
  refine ⟨solution.1, by simpa [ODE.picard_apply] using (solution.2 x₀ base).2, ?_⟩
  intro x member
  obtain ⟨l,r,subset,start,inside,near⟩ := localSegment interval base member
  have derivative := ODE.hasDerivWithinAt_picard_Icc start
    (regular.mono (prod_mono subset (Subset.refl _))) ((p145_l15 interval base solution).mono subset)
    (fun t ht => solution.1 (subset ht)) y₀ inside
  exact (derivative.congr (fun t ht => (solution.2 t (subset ht)).2)
    (solution.2 x member).2).mono_of_mem_nhdsWithin near
abbrev DifferentialIntegralEquivalence := @proposition_3_7_10

def curveSet (a b : ℝ) (J : Set ℝ) := {u : C(Icc a b, ℝ) | ∀ x, u x ∈ J}

lemma closedCurves (a b : ℝ) (closed : IsClosed J) : IsClosed (curveSet a b J) := by
  have expression : curveSet a b J = ⋂ x : Icc a b, {u : C(Icc a b, ℝ) | u x ∈ J} := by
    ext u; simp [curveSet]
  rw [expression]
  exact isClosed_iInter fun x => closed.preimage (continuous_eval_const x)

-- 145:36-146:10 Closed interval constraints are closed in the supremum metric.
theorem proposition_3_7_11 (a b l m : ℝ) :
    IsClosed (curveSet a b (Icc l m)) ∧ CompleteSpace (curveSet a b (Icc l m)) :=
  ⟨closedCurves _ _ isClosed_Icc, (closedCurves _ _ isClosed_Icc).completeSpace_coe⟩
abbrev CompleteIntervalCurves := proposition_3_7_11

end Vasudeva.MetricSpaces.Chapter03
