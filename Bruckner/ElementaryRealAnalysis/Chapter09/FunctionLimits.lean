import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! §§9.2–9.3. As in Chapter 3, index zero is the first term.
The prefix of length zero is empty. All convergence tests retain D. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

abbrev definition_9_2 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, Tendsto (fun n => F n x) atTop (𝓝 (f x))

abbrev PointwiseLimitOn := definition_9_2

noncomputable abbrev p562_l05 (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, F k x

noncomputable abbrev FunctionPartialSum := p562_l05

abbrev definition_9_3 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  PointwiseLimitOn (FunctionPartialSum F) f D

abbrev PointwiseSeriesOn := definition_9_3

theorem definition_9_3_iff (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) :
    PointwiseSeriesOn F f D ↔ ∀ x ∈ D, Chapter03.OrderedSum (fun k => F k x) (f x) := Iff.rfl

abbrev PointwiseSeriesUsesOrderedSums := definition_9_3_iff

abbrev definition_9_9 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  TendstoUniformlyOn F f atTop D

abbrev UniformLimitOn := definition_9_9

theorem definition_9_9_iff (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) :
    UniformLimitOn F f D ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ D, |F n x - f x| < ε := by
  rw [UniformLimitOn, definition_9_9, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [abs_sub_comm, ← Real.dist_eq]
    exact hN n hn x hx
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact hN n hn x hx

abbrev UniformConvergenceByOneThresholdForAllPoints := definition_9_9_iff

abbrev definition_9_11 (F : ℕ → ℝ → ℝ) (D : Set ℝ) : Prop :=
  UniformCauchySeqOn F atTop D

abbrev UniformlyCauchyOn := definition_9_11

theorem definition_9_11_iff (F : ℕ → ℝ → ℝ) (D : Set ℝ) :
    UniformlyCauchyOn F D ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ D, |F m x - F n x| < ε := by
  simp only [UniformlyCauchyOn, definition_9_11, Metric.uniformCauchySeqOn_iff, Real.dist_eq]

abbrev UniformCauchyByTwoTailIndices := definition_9_11_iff

abbrev p574_l13 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  UniformLimitOn (FunctionPartialSum F) f D

abbrev UniformSeriesOn := p574_l13

end Bruckner.ElementaryRealAnalysis.Chapter09
