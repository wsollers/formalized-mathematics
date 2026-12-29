import Tao.Analysis2.Chapter05.NormComparison

/-! Exercise 5.2.6(a), PDF 113. Bound the mean square distance
by the uniform distance on the same periodic subspace. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Filter Topology Chapter01 Chapter03

theorem exercise_5_2_6_a (F : ℕ → PeriodicMap) (f : PeriodicMap)
    (ht : UniformLimitIn dist (fun n => values (F n)) (values f)) :
    ConvergesIn MeanSquareDistance 1 F f := by
  have hu := (proposition_3_4_4 (distLaws ℂ) (fun n => (F n).val) f.val).mpr ht
  intro ε hε
  obtain ⟨N,hN,h⟩ := hu ε hε
  refine ⟨N,hN,fun n hn => ?_⟩
  rw [meanSquareDistanceExtension]
  refine (extendedNormLeSup (differenceContinuous (F n) f)).2.trans ?_
  have he : PeriodicSup (values (F n) - values f) = PeriodicDistance (F n) f :=
    (p109_l35 _ _).symm
  rw [he]
  exact h n hn

abbrev UniformConvergenceImpliesMeanSquare := exercise_5_2_6_a

end

end Tao.Analysis2.Chapter05
