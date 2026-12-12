import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.DividedDifference
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem exercise_5_20 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → V} {n : ℕ} (hab : a ≤ b) (h : ContDiffOn ℝ (n+1) u (Icc a b))
    (hx : x ∈ Icc a b) (H : ∀ t ∈ Icc a b, ‖iteratedDerivWithin (n+1) u (Icc a b) t‖ ≤ m) :
    ‖u x - taylorWithinEval u n (Icc a b) a x‖ ≤ m*(x-a)^(n+1)/n.factorial :=
  taylor_mean_remainder_bound hab h hx H
noncomputable abbrev VectorTaylorRemainderBound := @exercise_5_20

open scoped ContDiff in
theorem exercise_5_21 {s : Set ℝ} (hs : IsClosed s) :
    ∃ f : ℝ → ℝ, (∀ t, f t = 0 ↔ t ∈ s) ∧ Differentiable ℝ f ∧
      (∀ n : ℕ, ContDiff ℝ n f) ∧ ContDiff ℝ ∞ f := by
  obtain ⟨f,hf,H,_⟩ := hs.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  refine ⟨f,fun t => ?_,H.differentiable (by simp),fun n => H.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)),H⟩
  have K : t ∈ Function.support f ↔ t ∈ sᶜ := by rw [hf]
  simpa [Function.mem_support] using not_congr K
noncomputable abbrev SmoothFunctionWithPrescribedClosedZeroSet := @exercise_5_21

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
