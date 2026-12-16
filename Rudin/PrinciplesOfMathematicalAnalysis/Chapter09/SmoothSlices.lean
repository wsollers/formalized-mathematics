import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Rectangle
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Parameter

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Metric
def definition_9_39_class {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ k : Fin m, ∀ i j : Fin n,
    let g := fun x => f x k
    let p := fun x => lineDeriv ℝ g x (EuclideanSpace.single j 1)
    (∀ x ∈ s, LineDifferentiableAt ℝ g x (EuclideanSpace.single j 1) ∧
      LineDifferentiableAt ℝ p x (EuclideanSpace.single i 1)) ∧
    ContinuousOn (definition_9_39 g i j) s
noncomputable abbrev TwiceContinuousPartials := @definition_9_39_class

theorem theorem_9_42_continuous {a b c d s : ℝ} {p : ℝ → ℝ → ℝ}
    (hs : s ∈ Ioo c d)
    (C : ContinuousOn (fun z : ℝ × ℝ => p z.1 z.2) (Icc a b ×ˢ Icc c d))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ x ∈ Icc a b, dist (p x t) (p x s) < ε := by
  obtain ⟨δ,l,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous C) ε he
  filter_upwards [Ioo_mem_nhds hs.1 hs.2, ball_mem_nhds s l] with t ht h
  intro x hx
  exact H (x := (x,t)) ⟨hx,Ioo_subset_Icc_self ht⟩ (y := (x,s))
    ⟨hx,Ioo_subset_Icc_self hs⟩ (by simpa [Prod.dist_eq, l] using (mem_ball.mp h))
noncomputable abbrev UniformOnRectangle := @theorem_9_42_continuous

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
