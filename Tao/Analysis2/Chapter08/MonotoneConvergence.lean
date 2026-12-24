import Tao.Analysis2.Chapter08.ComparisonDomains
import Tao.Analysis2.Chapter08.IncreasingDomains

/-! Theorem 8.2.9, PDFs 186–188. Compare every simple minorant
after multiplying by 1 − ε. Exhaustion by the comparison sets,
followed by the limit as ε decreases to zero, gives the hard bound. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)}
variable {s : Coordinates n → ℝ} {f : ℕ → Coordinates n → ℝ≥0∞}

theorem p186_l79 (Ω : Set (Coordinates n)) (f : ℕ → Coordinates n → ℝ≥0∞) :
    (⨆ k, nonnegativeIntegral Ω (f k)) ≤ nonnegativeIntegral Ω (fun x => ⨆ k, f k x) :=
  iSup_le fun k => proposition_8_2_6_c fun x _ => le_iSup (fun j => f j x) k

abbrev IntegralBoundsEachStage := @p186_l79

theorem p187_l58 (hf : ∀ k, NonnegativeMeasurable Ω (f k))
    (hs : Minorant Ω s (fun x => ⨆ k, f k x)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ENNReal.ofReal c * simpleIntegral (comparison Ω f s c k) s ≤
      nonnegativeIntegral Ω (f k) := by
  let E := comparison Ω f s c k
  have he := p187_l57 hf hs.simple c k
  have hsub : E ⊆ Ω := fun _ hx => hx.1
  have ht := restrictSimple hs.simple he hsub
  rw [← proposition_8_1_10_c ht hc]
  refine le_trans (minorantBound (f := f k) ?_) (restrictionLe (nonnegativeDomain (hf k)) hsub _)
  exact ⟨(lemma_8_1_3 ht ht c).2,fun x hx => mul_nonneg hc (hs.nonneg x hx.1),
    fun _ hx => hx.2⟩

abbrev ScaledIntegralOnComparisonSet := @p187_l58

variable [NeZero n]

theorem p187_l35 (hf : ∀ k, NonnegativeMeasurable Ω (f k))
    (hm : ∀ x ∈ Ω, Monotone (fun k => f k x))
    (hs : Minorant Ω s (fun x => ⨆ k, f k x)) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ENNReal.ofReal c * simpleIntegral Ω s ≤ ⨆ k, nonnegativeIntegral Ω (f k) := by
  obtain ⟨ha,hu⟩ := p187_l53 hm hs hc'
  rw [← p188_l03 hs.simple (p187_l57 hf hs.simple c) ha hu,ENNReal.mul_iSup]
  exact iSup_mono (p187_l58 hf hs hc)

abbrev ScaledMinorantBound := @p187_l35

theorem p187_l24 (hf : ∀ k, NonnegativeMeasurable Ω (f k))
    (hm : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    nonnegativeIntegral Ω (fun x => ⨆ k, f k x) ≤ ⨆ k, nonnegativeIntegral Ω (f k) := by
  apply integralBound
  intro s hs
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  have ht : a ≠ ∞ := ha.ne_top
  have hlt : a.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr ha
  simpa [ENNReal.ofReal_toReal ht] using p187_l35 hf hm hs ENNReal.toReal_nonneg hlt

abbrev IntegralUpperBoundByExhaustion := @p187_l24

theorem theorem_8_2_9 (hf : ∀ k, NonnegativeMeasurable Ω (f k))
    (hm : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    0 ≤ nonnegativeIntegral Ω (f 0) ∧ Monotone (fun k => nonnegativeIntegral Ω (f k)) ∧
    nonnegativeIntegral Ω (fun x => ⨆ k, f k x) = ⨆ k, nonnegativeIntegral Ω (f k) :=
  ⟨bot_le,fun _ _ h => proposition_8_2_6_c fun x hx => hm x hx h,
    le_antisymm (p187_l24 hf hm) (p186_l79 _ _)⟩

abbrev MonotoneConvergence := @theorem_8_2_9

end

end Tao.Analysis2.Chapter08
