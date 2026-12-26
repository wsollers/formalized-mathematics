import Zorich.MathematicalAnalysis2.Chapter10.PartialDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity
import Zorich.MathematicalAnalysis2.Chapter10.RestrictedIncrement
import Mathlib.Data.ENNReal.BigOperators

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y}
  {D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y}

-- PDF 95:26–31. D i is the derivative of the ith partial mapping.
def hasPartialDerivativesOn (U : Set (PiLp p X)) (f : PiLp p X → Y)
    (D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y) : Prop :=
  ∀ i, ∀ a ∈ U, definition_10_3_2 (partialDomain U a i) (definition_10_3_3 f a i) (a i) (D i a)

-- PDF 95:32–37. Sum the linear maps on the corresponding coordinates.
def p095_l32 (D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y) (x : PiLp p X) :
    continuousLinearSubspace K (PiLp p X) Y := by
  let L : PiLp p X →ₗ[K] Y :=
    { toFun := fun h => ∑ i, (D i x).val (h i)
      map_add' := by
        intro h k
        simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c h
        simp only [PiLp.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨L, ?_⟩
  change Continuous (fun h : PiLp p X => ∑ i, (D i x).val (h i))
  exact continuous_finsetSum _ fun i _ =>
    (show Continuous (D i x).val from (D i x).property).comp (PiLp.continuous_apply p X i)

-- Add the components from last to first, as for (x₁,x₂ + h₂) in
-- the two-variable proof. At stage n just the indices j ≥ n have changed.
def incrementStage (x h : PiLp p X) (n : ℕ) : PiLp p X :=
  WithLp.toLp p fun j => if n ≤ j.val then x j + h j else x j

omit [∀ i, NormedSpace K (X i)] [Fact (1 ≤ p)] in
theorem nextStage (x h : PiLp p X) (i : Fin m) :
    incrementStage x h (i.val + 1) + PiLp.single p i (h i) = incrementStage x h i.val := by
  ext j
  by_cases same : j = i
  · subst j
    simp [incrementStage]
  have comparison : (i < j) ↔ i ≤ j := by omega
  simp [incrementStage, same, comparison]

omit [∀ i, NormedSpace K (X i)] [Fact (1 ≤ p)] in
theorem stageLimit (x : PiLp p X) (n : ℕ) :
    Tendsto (fun h => incrementStage x h n) (𝓝 0) (𝓝 x) := by
  have continuous : Continuous (fun h => incrementStage x h n) := by
    apply (PiLp.continuous_toLp p X).comp
    apply continuous_pi
    intro j
    by_cases changed : n ≤ j.val
    · simp only [if_pos changed]
      exact (continuous_const (y := x j)).add (PiLp.continuous_apply p X j)
    · simp only [if_neg changed]
      exact continuous_const
  have base : incrementStage x 0 n = x := by
    ext j
    simp [incrementStage]
  simpa only [base] using continuous.tendsto 0

-- PDF 95:38–51. Successive differences telescope. The linear terms
-- are subtracted one coordinate at a time.
theorem p095_l38 (f : PiLp p X → Y)
    (D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y) (x h : PiLp p X) :
    f (x + h) - f x - (p095_l32 D x).val h =
      ∑ i : Fin m, (f (incrementStage x h i.val) - f (incrementStage x h (i.val + 1)) -
        (D i x).val (h i)) := by
  have initial : incrementStage x h m = x := by
    ext j
    simp [incrementStage, not_le.mpr j.isLt]
  have final : incrementStage x h 0 = x + h := by
    ext j
    simp [incrementStage]
  have identity : (∑ i : Fin m,
      (f (incrementStage x h i.val) - f (incrementStage x h (i.val + 1)))) = f (x + h) - f x := by
    rw [Finset.sum_fin_eq_sum_range]
    have telescope := Finset.sum_range_sub' (fun n => f (incrementStage x h n)) m
    rw [initial, final] at telescope
    refine Eq.trans (Finset.sum_congr rfl ?_) telescope
    intro n member
    simp [Finset.mem_range.mp member]
  rw [Finset.sum_sub_distrib, identity]
  rfl

-- A slice based at a different point of the same coordinate line
-- is still the same partial mapping, with the same domain.
omit [Fact (1 ≤ p)] in
theorem partialAlongSlice (partials : hasPartialDerivativesOn U f D)
    (a : PiLp p X) (i : Fin m) (u : X i) (member : coordinateSlice a i u ∈ U) :
    definition_10_3_2 (partialDomain U a i) (definition_10_3_3 f a i) u
      (D i (coordinateSlice a i u)) := by
  have value : coordinateSlice a i u i = u := by simp [coordinateSlice]
  have slice : coordinateSlice (coordinateSlice a i u) i = coordinateSlice a i := by
    funext v
    ext j
    by_cases same : j = i
    · subst j
      simp [coordinateSlice]
    simp [coordinateSlice, same]
  have derivative := partials i _ member
  unfold partialDomain definition_10_3_3 at *
  rw [slice, value] at derivative
  exact derivative

abbrev CandidateDifferentialByPartials := @p095_l32
abbrev SuccessiveCoordinateIncrements := @p095_l38

end
end Zorich.MathematicalAnalysis2.Chapter10
