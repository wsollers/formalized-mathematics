import Tao.Analysis2.Chapter05.PeriodicMeanSquare

/-! Exercise 5.2.6(a), PDF 113. Bound the mean square distance
by the uniform distance on the same periodic subspace. -/

namespace Tao.Analysis2.Chapter05

open Chapter01 Chapter03

theorem meanSquareLeUniform (f g : PeriodicMap) :
    MeanSquareDistance f g ≤ PeriodicDistance f g := by
  have comparison := (p111_l70 (differenceContinuous f g)).2
  have uniform : PeriodicSup (values f - values g) = PeriodicDistance f g :=
    (p109_l35 f g).symm
  exact comparison.trans_eq uniform

theorem exercise_5_2_6_a (sequence : ℕ → PeriodicMap) (limit : PeriodicMap)
    (uniform : UniformLimitIn dist (fun n => values (sequence n)) (values limit)) :
    ConvergesIn MeanSquareDistance 1 sequence limit := by
  have convergence := (proposition_3_4_4 (distLaws ℂ)
    (fun n => (sequence n).val) limit.val).mpr uniform
  intro ε positive
  obtain ⟨threshold, valid, close⟩ := convergence ε positive
  exact ⟨threshold, valid, fun n later =>
    (meanSquareLeUniform (sequence n) limit).trans (close n later)⟩

abbrev UniformConvergenceImpliesMeanSquare := exercise_5_2_6_a

end Tao.Analysis2.Chapter05
