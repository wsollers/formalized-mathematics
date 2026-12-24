import Zorich.MathematicalAnalysis2.Chapter10.TransformationArguments

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
namespace ArgumentSplit

variable {K : Type*} [RCLike K] {r : ℕ} {U : Fin r → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace K (U i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- Give the inner space precisely the norm of Proposition 2.
scoped instance transformationGroup : NormedAddCommGroup (p074_l22 K U Y) :=
  transformationNormedGroup K U Y

scoped instance transformationSpace : NormedSpace K (p074_l22 K U Y) :=
  NormedSpace.ofCore (p075_l03 K U Y)

end ArgumentSplit

open ArgumentSplit

variable {K : Type*} [RCLike K] {m k : ℕ} (X : Fin (m + k) → Type*) {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- Fix the first m entries of A. The resulting map is continuous
-- because inserting a fixed tuple is continuous in each component.
def fixFirst (A : p074_l22 K X Y) (x : ∀ i, First X i) : p074_l22 K (Last X) Y := by
  let slice : (∀ j, Last X j) → Y := fun y => A.val (join X x y)
  have linear : definition_10_2_2 K slice := by
    intro y j
    constructor
    · intro u v
      simp only [slice, join_updateLast]
      exact A.val.map_update_add (join X x y) (j.natAdd m) u v
    intro c u
    simp only [slice, join_updateLast]
    exact A.val.map_update_smul (join X x y) (j.natAdd m) c u
  refine ⟨linear.toMultilinearMap, ?_⟩
  have cont : Continuous (join X x) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [join, Fin.addCases_left]
      exact continuous_const
    simp only [join, Fin.addCases_right]
    exact continuous_apply j
  exact (show Continuous A.val from A.property).comp cont

-- In the first m entries one checks the laws by evaluating
-- both sides at an arbitrary tuple y of the remaining entries.
def groupArgumentsRaw (A : p074_l22 K X Y) :
    multilinearTransformations K (First X) (p074_l22 K (Last X) Y) := by
  refine MultilinearMap.mk' (fixFirst X A) ?_ ?_
  · intro x i u v
    apply Subtype.ext
    apply MultilinearMap.ext
    intro y
    change A.val (join X (Function.update x i (u + v)) y) =
      A.val (join X (Function.update x i u) y) + A.val (join X (Function.update x i v) y)
    simp only [join_updateFirst]
    exact A.val.map_update_add (join X x y) (i.castAdd k) u v
  intro x i c u
  apply Subtype.ext
  apply MultilinearMap.ext
  intro y
  change A.val (join X (Function.update x i (c • u)) y) =
    c • A.val (join X (Function.update x i u) y)
  simp only [join_updateFirst]
  exact A.val.map_update_smul (join X x y) (i.castAdd k) c u

-- PDF 76:22–25. Evaluate B first at the initial segment,
-- then evaluate the resulting transformation at the remaining entries.
def formula_10_30 (B : multilinearTransformations K (First X) (p074_l22 K (Last X) Y))
    (z : ∀ i, X i) : Y := (B (first X z)).val (last X z)

abbrev EvaluationInTwoGroups := @formula_10_30

def ungroupRaw (B : multilinearTransformations K (First X) (p074_l22 K (Last X) Y)) :
    multilinearTransformations K X Y := by
  refine MultilinearMap.mk' (formula_10_30 X B) ?_ ?_
  · intro z i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro u v
      simp only [formula_10_30, updateFirst, B.map_update_add]
      rfl
    intro u v
    simp only [formula_10_30, updateLast]
    exact (B (first X z)).val.map_update_add (last X z) j u v
  intro z i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro c u
    simp only [formula_10_30, updateFirst, B.map_update_smul]
    rfl
  intro c u
  simp only [formula_10_30, updateLast]
  exact (B (first X z)).val.map_update_smul (last X z) j c u

end
end Zorich.MathematicalAnalysis2.Chapter10
