import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity
import Zorich.MathematicalAnalysis2.Chapter10.CompositionNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
  {U : Set X} {V : Set Y} {x : X} {f : X → Y} {g : Y → Z}
  {L : continuousLinearSubspace K X Y} {α : X → Y}

-- Even if a nonzero input has zero increment under the first map,
-- the second remainder estimate still applies since it vanishes at zero.
theorem remainderLittleONhds (inside : x ∈ interior U) (expansion : formula_10_31 U f x L α) :
    α =o[𝓝 0] (fun h => h) := by
  have zero : α 0 = 0 := by
    have equation := expansion.1 0 (by rw [add_zero]; exact interior_subset inside)
    simpa only [add_zero, sub_self, map_zero, zero_add] using equation.symm
  have nearby : ∀ᶠ h in 𝓝 (0 : X), x + h ∈ U := by
    have translated : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
        (show Tendsto (fun h : X => h) (𝓝 0) (𝓝 0) from tendsto_id)
    exact translated.eventually (mem_interior_iff_mem_nhds.mp inside)
  apply IsLittleO.of_bound
  intro ε pos
  filter_upwards [nearby, eventually_nhdsWithin_iff.mp (expansion.2.bound pos)]
    with h member estimate
  by_cases vanishes : h = 0
  · simp [vanishes, zero]
  exact estimate ⟨vanishes, member⟩

-- Formula (10.28) controls the image of any family of vectors.
theorem linearImageBigO {ι : Type*} (L : continuousLinearSubspace K X Y)
    (h : ι → X) (l : Filter ι) : (fun i => L.val (h i)) =O[l] h := by
  have finite := (finiteLinearNorm_iff_continuous L.val).mpr L.property
  exact IsBigO.of_bound (linearTransformationNorm L.val).toReal
    (Eventually.of_forall fun i => formula_10_28 L.val finite (h i))

-- The linear part and the remainder are each O(h).
theorem incrementIsBigO (expansion : formula_10_31 U f x L α) :
    (fun h => f (x + h) - f x) =O[𝓝[admissibleIncrements U x] 0] (fun h => h) := by
  have estimate := (linearImageBigO L (fun h => h) (𝓝[admissibleIncrements U x] 0)).add
    expansion.2.isBigO
  apply estimate.congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h member
  exact (expansion.1 h member.2).symm

-- PDF 80:10–16. Supplied proof of rule b. Put k = f(x+h) − f(x).
-- Substitution leaves two errors, g′(f(x)) α(h) and β(k).
theorem p080_l10 (openU : IsOpen U) (openV : IsOpen V) (maps : Set.MapsTo f U V)
    (point : x ∈ U) (first : definition_10_3_1 U f x K)
    (second : definition_10_3_1 V g (f x) K) :
    ∃ d : definition_10_3_1 U (g ∘ f) x K,
      differentialAt d = composeContinuousLinear (differentialAt second) (differentialAt first) := by
  let A := differentialAt first
  let B := differentialAt second
  obtain ⟨_, α, expansionA⟩ := differentialAt_spec first
  obtain ⟨_, β, expansionB⟩ := differentialAt_spec second
  let k := fun h => f (x + h) - f x
  have inside : x ∈ interior U := by rwa [openU.interior_eq]
  have image : f x ∈ interior V := by rw [openV.interior_eq]; exact maps point
  have tends : Tendsto k (𝓝[admissibleIncrements U x] 0) (𝓝 0) := by
    have translated : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
        (show Tendsto (fun h : X => h) (𝓝 0) (𝓝 0) from tendsto_id)
    have limit := ((p079_l24 first).tendsto.comp translated).sub_const (f x)
    rw [sub_self] at limit
    exact limit.mono_left nhdsWithin_le_nhds
  have smallA := (linearImageBigO B α _).trans_isLittleO expansionA.2
  have smallB := ((remainderLittleONhds image expansionB).comp_tendsto tends).trans_isBigO
    (incrementIsBigO expansionA)
  apply differentialOfExpansion (α := fun h => B.val (α h) + β (k h)) inside
  refine ⟨?_, smallA.add smallB⟩
  intro h member
  have shifted : f x + k h = f (x + h) := add_sub_cancel _ _
  have equation := expansionB.1 (k h) (by rw [shifted]; exact maps member)
  rw [shifted] at equation
  have split : k h = A.val h + α h := expansionA.1 h member
  change g (f (x + h)) - g (f x) = B.val (A.val h) + (B.val (α h) + β (k h))
  calc
    _ = B.val (k h) + β (k h) := equation
    _ = _ := by rw [split, map_add, add_assoc]

abbrev DifferentialOfComposition := @p080_l10

end Zorich.MathematicalAnalysis2.Chapter10
