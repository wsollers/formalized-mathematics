import Zorich.MathematicalAnalysis2.Chapter10.CycloidScales

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 111:27–28. The multiple scales above concern entire
-- parametric curves. For a graph in (10.71), each depth must
-- give just one horizontal coordinate. On an arc extending
-- beyond π, the parameters π ± u violate this requirement.
theorem cycloidBeyondMaximumNotGraph {a T : ℝ} (scale : 0 < a) (beyond : Real.pi < T) :
    ¬ ∃ y : ℝ → ℝ, ∀ t ∈ Icc 0 T, (descentCycloid a t).2 = y (descentCycloid a t).1 := by
  rintro ⟨y, graph⟩
  obtain ⟨u, positive, short⟩ :=
    exists_between (lt_min Real.pi_pos (sub_pos.mpr beyond))
  obtain ⟨small, remaining⟩ := lt_min_iff.mp short
  have sine := Real.sin_pos_of_pos_of_lt_pi positive small
  have left := graph (Real.pi - u) ⟨by linarith, by linarith⟩
  have right := graph (Real.pi + u) ⟨by linarith, by linarith⟩
  simp only [descentCycloid, Real.cos_pi_sub, Real.sin_pi_sub,
    add_comm Real.pi u, Real.cos_add_pi, Real.sin_add_pi] at left right
  have same := mul_left_cancel₀ scale.ne' (left.trans right.symm)
  linarith

-- Both branches used for the sketch's common endpoint extend
-- past that maximum. They do not by themselves supply two
-- admissible graphs solving the Euler boundary value problem.
theorem nonuniqueScalesOutsideGraphClass :
    ∃ a t : ℝ, 1 < a ∧
      descentCycloid 1 (3 * Real.pi) = (2, 3 * Real.pi) ∧
      descentCycloid a t = (2, 3 * Real.pi) ∧
      (¬ ∃ y : ℝ → ℝ, ∀ u ∈ Icc 0 (3 * Real.pi),
        (descentCycloid 1 u).2 = y (descentCycloid 1 u).1) ∧
      ¬ ∃ y : ℝ → ℝ, ∀ u ∈ Icc 0 t, (descentCycloid a u).2 = y (descentCycloid a u).1 := by
  obtain ⟨_, second, a, larger, _, t, inside, first⟩ := p111_l26
  exact ⟨a, t, larger, second, first,
    cycloidBeyondMaximumNotGraph zero_lt_one (by linarith [Real.pi_pos]),
    cycloidBeyondMaximumNotGraph (zero_lt_one.trans larger) inside.1⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
