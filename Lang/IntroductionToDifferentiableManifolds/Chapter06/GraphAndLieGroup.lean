import Mathlib.Geometry.Manifold.GroupLieAlgebra

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter06

open VectorField
open scoped Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem p159_l17 (U : Set (E × F)) (A : E × F → E →L[ℝ] F) (V : E × F → E × F) :
    (∀ x ∈ U, V x ∈ Set.range (fun u => (u, A x u))) ↔
      ∀ x ∈ U, (V x).2 = A x (V x).1 := by
  constructor
  · intro h x hx
    obtain ⟨u, hu⟩ := h x hx
    rw [← hu]
  · intro h x hx
    exact ⟨(V x).1, Prod.ext rfl (h x hx).symm⟩
abbrev SectionOfGraph := @p159_l17

abbrev p167_l14 (I : ModelWithCorners ℝ E E) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E G] := GroupLieAlgebra I G
abbrev LieAlgebraAtIdentity := @p167_l14

theorem p167_l14_add {I : ModelWithCorners ℝ E E} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace E G] (v w : GroupLieAlgebra I G) :
    mulInvariantVectorField (v + w) = mulInvariantVectorField v + mulInvariantVectorField w :=
  mulInvariantVectorField_add v w
abbrev InvariantFieldAddition := @p167_l14_add

theorem proposition_5_1 [CompleteSpace E] {I : ModelWithCorners ℝ E E} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [LieGroup I (minSmoothness ℝ 3) G]
    (v w : GroupLieAlgebra I G) :
    mulInvariantVectorField (mlieBracket I (mulInvariantVectorField v)
      (mulInvariantVectorField w) 1) =
      mlieBracket I (mulInvariantVectorField v) (mulInvariantVectorField w) :=
  mulInvariantVector_mlieBracket v w
abbrev BracketOfInvariantFields := @proposition_5_1

end Lang.IntroductionToDifferentiableManifolds.Chapter06
