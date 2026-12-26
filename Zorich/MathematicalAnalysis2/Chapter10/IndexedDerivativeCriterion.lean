import Zorich.MathematicalAnalysis2.Chapter10.ContinuousHigherPartials
import Zorich.MathematicalAnalysis2.Chapter10.HigherDerivativeClasses
import Mathlib.Data.List.OfFn

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

-- PDF 103:3–7. The product in line 3 ends at Xₙ, but the display
-- lets the indices run through m. If n < m it includes index n+1,
-- for which the printed product has no factor.
theorem p103_l03_obstruction {n m : ℕ} (tooMany : n < m) :
    ∃ i : Fin m, ∀ j : Fin n, j.val ≠ i.val :=
  ⟨⟨n, tooMany⟩, fun j => Nat.ne_of_lt j.isLt⟩

universe u
variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type u} {Y : Type u}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)}

-- Use the m factors of PDF 102:31–39. The order n is independent
-- of m. A tuple of n indices lists precisely the partials tested
-- by the preceding criterion, with repetitions allowed.
theorem p103_l03_corrected (domain : IsOpen U) (f : PiLp p X → Y) (n : ℕ) :
    formula_10_58 domain f ∈ p102_l59 K domain n ↔
      ∀ indices : Fin n → Fin m, continuousPartialInSlots K U f (List.ofFn indices) := by
  rw [memHigherDerivativeClass, continuousOrder_iff_partials domain]
  constructor
  · intro allLists indices
    exact (continuousPartialInSlots_iff _).mpr (allLists _ List.length_ofFn)
  intro allTuples indices length
  subst n
  have tested := allTuples indices.get
  rw [List.ofFn_get] at tested
  exact (continuousPartialInSlots_iff _).mp tested

-- When m = n both printed index ranges already agree.
theorem equalFactorAndDerivativeCounts (domain : IsOpen U) (f : PiLp p X → Y) :
    formula_10_58 domain f ∈ p102_l59 K domain m ↔
      ∀ indices : Fin m → Fin m, continuousPartialInSlots K U f (List.ofFn indices) :=
  p103_l03_corrected domain f m

abbrev MissingProductFactor := @p103_l03_obstruction
abbrev ClassMembershipByIndexedPartials := @p103_l03_corrected

end Zorich.MathematicalAnalysis2.Chapter10
