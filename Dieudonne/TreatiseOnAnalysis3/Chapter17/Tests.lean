import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter17
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 17.1 · Total degree of a multi-index. -/
def p251_l11 {n : ℕ} (v : Fin n → ℕ) := ∑ i, v i
abbrev TotalDegree := @p251_l11

/-- 17.1 · Multi-index factorial. -/
def p251_l12 {n : ℕ} (v : Fin n → ℕ) := ∏ i, Nat.factorial (v i)
abbrev MultiFactorial := @p251_l12

/-- 17.1 · Degrees add for componentwise addition. -/
theorem p251_l13 {n : ℕ} (v w : Fin n → ℕ) : TotalDegree (v + w) = TotalDegree v + TotalDegree w := by
  change ∑ i, (v i + w i) = (∑ i, v i) + ∑ i, w i
  rw [Finset.sum_add_distrib]
abbrev DegreeOfSum := @p251_l13

/-- 17.1 · Complex functions differentiable over the reals on an open set. -/
abbrev p251_l23 (U : Opens E) (r : ℕ∞ω) (f : E → ℂ) := ContDiffOn ℝ r f (U : Set E)
abbrev ComplexFunctionClass := @p251_l23

/-- 17.1.5 · Pullback lands in the asserted class, before the topology comparison. -/
theorem p254_l05 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Opens E} {V : Opens F}
    {r : ℕ∞ω} {f : E → ℂ} {φ : F → E} (hf : ComplexFunctionClass U r f)
    (hφ : ContDiffOn ℝ r φ V) (h : MapsTo φ V U) : ComplexFunctionClass V r (f ∘ φ) :=
  hf.comp hφ h
abbrev CompositionPreservesClass := @p254_l05

/-- 17.2.1 · Vanishing on a covering family detects the zero section. -/
theorem p255_l25 {X ι : Type*} {V : X → Type*} [∀ x, Zero (V x)] (s : ∀ x, V x)
    (U : ι → Set X) (hc : univ ⊆ ⋃ i, U i) (h : ∀ i, ∀ x ∈ U i, s x = 0) : s = 0 := by
  funext x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_univ x))
  exact h i x hi
abbrev SeparatingCover := @p255_l25

/-- 17.9.1 · The positivity region of a continuous cutoff is open. -/
theorem p285_l21 {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    IsOpen {x | 0 < f x} := isOpen_lt continuous_const hf
abbrev PositiveRegionOpen := @p285_l21

/-- 17.9.2 · Radial finite parts use precisely the complement of the origin. -/
theorem p286_l27 (V : Type*) [NormedAddCommGroup V] : {x : V | 0 < ‖x‖} = ({0} : Set V)ᶜ := by
  ext x
  exact norm_pos_iff
abbrev RadialPositiveRegion := @p286_l27

end Dieudonne.TreatiseOnAnalysis3.Chapter17
