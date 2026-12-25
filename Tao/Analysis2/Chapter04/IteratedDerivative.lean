import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Definition 4.2.4 (PDF 82). Every derivative is relative to the
same domain E. The order-zero function is f itself. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def definition_4_2_4_derivative (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  (fun u : ℝ → ℝ => derivWithin u E)^[k] f

abbrev DerivativeOn := definition_4_2_4_derivative

theorem derivativeOnZero (E : Set ℝ) (f : ℝ → ℝ) : DerivativeOn E f 0 = f := rfl

theorem derivativeOnOne (E : Set ℝ) (f : ℝ → ℝ) :
    DerivativeOn E f 1 = derivWithin f E := rfl

theorem derivativeOnSucc (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :
    DerivativeOn E f (k+1) = derivWithin (DerivativeOn E f k) E :=
  Function.iterate_succ_apply' _ k _

open Set Topology

/-- Relative differentiability requires a genuine limit point, even when
the domain is not open. A derivative at an isolated point is excluded. -/
def RelativeSlope (E : Set ℝ) (f : ℝ → ℝ) (x L : ℝ) :=
  x ∈ E ∧ x ∈ closure (E \ {x}) ∧ HasDerivWithinAt f L E x

def RelativeDifferentiable (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∃ L, RelativeSlope E f x L

lemma relativeSlopeOfNeighborhood {E : Set ℝ} {f : ℝ → ℝ} {x L : ℝ}
    (domain : E ∈ 𝓝 x) (slope : HasDerivAt f L x) : RelativeSlope E f x L := by
  refine ⟨mem_of_mem_nhds domain, ?_, slope.hasDerivWithinAt⟩
  obtain ⟨a, b, ⟨left, right⟩, subset⟩ := mem_nhds_iff_exists_Ioo_subset.mp domain
  apply closure_mono (s := Ioo a x)
  · exact fun y hy => ⟨subset ⟨hy.1, hy.2.trans right⟩, hy.2.ne⟩
  · rw [closure_Ioo left.ne]
    exact ⟨left.le, le_rfl⟩

lemma relativeSlopeOnLine {f : ℝ → ℝ} {x L : ℝ} (slope : HasDerivAt f L x) :
    RelativeSlope univ f x L :=
  relativeSlopeOfNeighborhood Filter.univ_mem slope

def definition_4_2_4 (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  ∀ j < k, ∀ x ∈ E, RelativeDifferentiable E (DerivativeOn E f j) x

abbrev DifferentiableTimes := definition_4_2_4

theorem onceDifferentiable (E : Set ℝ) (f : ℝ → ℝ) :
    DifferentiableTimes E f 1 ↔ ∀ x ∈ E, RelativeDifferentiable E f x := by
  constructor
  · exact fun h => h 0 zero_lt_one
  · intro h j before
    have zero : j = 0 := by omega
    rw [zero, derivativeOnZero]
    exact h

theorem p082_l34 (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :
    DerivativeOn E f 0 = f ∧ DifferentiableTimes E f 0 ∧
    DerivativeOn E f (k+1) = derivWithin (DerivativeOn E f k) E ∧
    (DifferentiableTimes E f (k+1) ↔
      (∀ x ∈ E, RelativeDifferentiable E f x) ∧ DifferentiableTimes E (derivWithin f E) k) := by
  refine ⟨derivativeOnZero E f, fun j below => (Nat.not_lt_zero j below).elim,
    derivativeOnSucc E f k, ?_⟩
  -- After the first differentiation, order j for f' is order j+1 for f.
  have shift (j : ℕ) : DerivativeOn E (derivWithin f E) j = DerivativeOn E f (j+1) := rfl
  constructor
  · intro higher
    refine ⟨higher 0 (Nat.succ_pos k), ?_⟩
    intro j below
    rw [shift]
    exact higher (j+1) (Nat.succ_lt_succ below)
  · rintro ⟨first, remaining⟩ (_ | j) below
    · exact first
    · rw [← shift]
      exact remaining j (Nat.lt_of_succ_lt_succ below)

abbrev RecursiveDerivativeRules := p082_l34

def definition_4_2_4_smooth (E : Set ℝ) (f : ℝ → ℝ) := ∀ k, DifferentiableTimes E f k

abbrev SmoothOn := definition_4_2_4_smooth

end

end Tao.Analysis2.Chapter04
