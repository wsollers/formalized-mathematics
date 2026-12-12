import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesCompletion
import Mathlib.Topology.Instances.Real.Lemmas
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set UniformSpace
set_option autoImplicit false

theorem helper_rational_cast_isometry : Isometry (fun q : ℚ => (q:ℝ)) :=
  Isometry.of_dist_eq Rat.dist_cast
abbrev RationalCastIntoTheRealsIsAnIsometry := @helper_rational_cast_isometry

noncomputable def exercise_3_25_extension : Completion ℚ → ℝ := Completion.extension (fun q : ℚ => (q:ℝ))
noncomputable abbrev ExtensionOfRationalCastToTheCompletion := @exercise_3_25_extension

theorem exercise_3_25_isometry : Isometry exercise_3_25_extension := helper_rational_cast_isometry.completion_extension
abbrev RationalCompletionEmbedsIsometricallyIntoTheReals := @exercise_3_25_isometry

theorem exercise_3_25_cast (q : ℚ) : exercise_3_25_extension (q:Completion ℚ)=(q:ℝ) :=
  Completion.extension_coe helper_rational_cast_isometry.uniformContinuous q
abbrev RationalCompletionMapPreservesRationalValues := @exercise_3_25_cast

theorem exercise_3_25_surjective : Function.Surjective exercise_3_25_extension := by
  have hd : DenseRange exercise_3_25_extension := by
    apply Rat.denseRange_cast.mono
    rintro r ⟨q,rfl⟩
    exact ⟨(q:Completion ℚ),exercise_3_25_cast q⟩
  have hc := exercise_3_25_isometry.isClosedEmbedding.isClosed_range
  intro x
  have h := hd x
  rwa [hc.closure_eq] at h
abbrev EveryRealNumberComesFromTheRationalCompletion := @exercise_3_25_surjective

noncomputable def exercise_3_25 : exercise_3_24_space ℚ ≃ᵢ ℝ :=
  (helper_completion_quotient_isometry ℚ).trans
    { toEquiv := Equiv.ofBijective exercise_3_25_extension ⟨exercise_3_25_isometry.injective,exercise_3_25_surjective⟩
      isometry_toFun := exercise_3_25_isometry }
noncomputable abbrev TheCompletionOfTheRationalsIsTheRealLine := @exercise_3_25

theorem exercise_3_25_preserves_embedding (q : ℚ) : exercise_3_25 (exercise_3_24_embedding q)=(q:ℝ) := by
  change exercise_3_25_extension (helper_completion_quotient_map (exercise_3_24_embedding q))=(q:ℝ)
  rw [helper_completion_map_constant,exercise_3_25_cast]
abbrev RationalCauchyClassCorrespondsToItsRealValue := @exercise_3_25_preserves_embedding
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
