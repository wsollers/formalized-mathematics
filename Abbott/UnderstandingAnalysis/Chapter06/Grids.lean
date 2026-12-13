import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Instances.Real.Lemmas

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

noncomputable def grid (n i : ℕ) : ℝ := -1 + (i:ℝ)/(2*(n+1:ℝ))
noncomputable def interpolant (n : ℕ) :=
  Lagrange.interpolate (Finset.range (4*(n+1)+1)) (grid n) (fun i => |grid n i|)

theorem theorem_P218L016 : (∀ n, (interpolant n).eval (1/2) = 1/2) ∧
    Tendsto (fun n => (interpolant n).eval (1/2)) atTop (𝓝 (1/2)) := by
  have k (n : ℕ) : (interpolant n).eval (1/2) = 1/2 := by
    have h : Function.Injective (grid n) := by
      intro i j e
      unfold grid at e
      have t := (div_left_inj' (by positivity : (2:ℝ)*(n+1) ≠ 0)).mp (add_left_cancel e)
      exact_mod_cast t
    have z : grid n (3*(n+1)) = 1/2 := by
      unfold grid; push_cast; field_simp; ring
    have t := Lagrange.eval_interpolate_at_node (fun i => |grid n i|)
      h.injOn (show 3*(n+1) ∈ Finset.range (4*(n+1)+1) by rw [Finset.mem_range]; omega)
    rw [z,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at t
    exact t
  exact ⟨k,tendsto_const_nhds.congr fun n => (k n).symm⟩
abbrev PersistentInterpolationNode := @theorem_P218L016

end Abbott.UnderstandingAnalysis.Chapter06
