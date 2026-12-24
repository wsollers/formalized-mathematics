import Tao.Analysis2.Chapter08.NonnegativeAddition

/-! Lemma 8.2.13. The proof uses the domain of Definition
8.2.2, so its nonnegative functions are assumed measurable.
The effect of dropping this premise is checked separately. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : ℕ → Coordinates n → ℝ≥0∞}

def lowerTail (f : ℕ → Coordinates n → ℝ≥0∞) (k : ℕ) (x : Coordinates n) :=
  ⨅ j : ℕ, f (j+k) x

theorem lowerTailMono (f : ℕ → Coordinates n → ℝ≥0∞) (x : Coordinates n) :
    Monotone (fun k => lowerTail f k x) := by
  intro i j hij
  apply le_iInf
  intro k
  have h := iInf_le (fun m => f (m+i) x) (k+j-i)
  rwa [Nat.sub_add_cancel (by omega : i ≤ k+j)] at h

theorem p190_l24 (Ω : Set (Coordinates n)) (f : ℕ → Coordinates n → ℝ≥0∞) (k : ℕ) :
    nonnegativeIntegral Ω (lowerTail f k) ≤ ⨅ j : ℕ, nonnegativeIntegral Ω (f (j+k)) :=
  le_iInf fun j => proposition_8_2_6_c fun x _ => iInf_le (fun m => f (m+k) x) j

abbrev IntegralOfInfimumBound := @p190_l24

variable [NeZero n]

theorem p190_l03 (hf : ∀ k, NonnegativeMeasurable Ω (f k)) :
    NonnegativeMeasurable Ω (fun x => liminf (fun k => f k x) atTop) ∧
    nonnegativeIntegral Ω (fun x => liminf (fun k => f k x) atTop) =
      ⨆ k, nonnegativeIntegral Ω (lowerTail f k) := by
  have h (k) : NonnegativeMeasurable Ω (lowerTail f k) :=
    measurableInf (f := fun j => f (j+k)) fun j => hf _
  simp only [liminf_eq_iSup_iInf_of_nat']
  exact ⟨measurableSup h,(theorem_8_2_9 h (fun x _ => lowerTailMono f x)).2.2⟩

abbrev IntegrateIncreasingLowerTails := @p190_l03

theorem lemma_8_2_13_corrected (hf : ∀ k, NonnegativeMeasurable Ω (f k)) :
    nonnegativeIntegral Ω (fun x => liminf (fun k => f k x) atTop) ≤
      liminf (fun k => nonnegativeIntegral Ω (f k)) atTop := by
  rw [(p190_l03 hf).2,liminf_eq_iSup_iInf_of_nat']
  exact iSup_mono (p190_l24 Ω f)

abbrev FatouForMeasurableFunctions := @lemma_8_2_13_corrected

end

end Tao.Analysis2.Chapter08
