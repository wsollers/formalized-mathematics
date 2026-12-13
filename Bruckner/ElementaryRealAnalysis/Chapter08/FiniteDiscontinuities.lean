import Bruckner.ElementaryRealAnalysis.Chapter06.NullExamples
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannSufficiency

/-! §8.2.1. The conclusion concerns the sums in Theorem 8.1, not
the continuity requirement in Definition 8.2. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set

theorem exercise_8_2_15 {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hd : {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}.Finite) :
    RiemannIntegrable f a b :=
  ⟨_, (bounded_ae_hasRiemannIntegral hab hb (Chapter06.example_6_31 hd)).2⟩

abbrev BoundedWithFinitelyManyDiscontinuitiesHasTaggedLimit := @exercise_8_2_15

end Bruckner.ElementaryRealAnalysis.Chapter08
