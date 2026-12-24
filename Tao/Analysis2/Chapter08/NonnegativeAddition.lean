import Tao.Analysis2.Chapter08.MonotoneConvergence
import Tao.Analysis2.Chapter08.NonnegativeLimits

/-! Lemma 8.2.10, PDFs 188–189. Add increasing approximants.
Use the same diagonal supremum identity for the functions and
then for the integrals of the two simple sequences. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)}
variable {f g : Coordinates n → ℝ≥0∞} {s t : ℕ → Coordinates n → ℝ}

structure Approximates (Ω : Set (Coordinates n)) (s : ℕ → Coordinates n → ℝ)
    (f : Coordinates n → ℝ≥0∞) : Prop where
  simple : ∀ k, SimpleOn Ω (s k)
  nonneg : ∀ k, ∀ x ∈ Ω, 0 ≤ s k x
  increasing : ∀ x ∈ Ω, Monotone (fun k => s k x)
  limit : EqOn (fun x => ⨆ k, ENNReal.ofReal (s k x)) f Ω

theorem approximants (hf : NonnegativeMeasurable Ω f) : ∃ s, Approximates Ω s f := by
  obtain ⟨s,hs,h⟩ := lemma_8_1_5 hf
  exact ⟨s,hs,fun k x hx => (h x hx).1 k,fun x hx => (h x hx).2.1,
    fun x hx => (h x hx).2.2.2.1⟩

theorem p188_l55 (hs : Approximates Ω s f) (ht : Approximates Ω t g) :
    Approximates Ω (fun k x => s k x + t k x) (fun x => f x + g x) := by
  refine ⟨fun k => (lemma_8_1_3 (hs.simple k) (ht.simple k) 0).1,
    fun k x hx => add_nonneg (hs.nonneg k x hx) (ht.nonneg k x hx),
    fun x hx _ _ h => add_le_add (hs.increasing x hx h) (ht.increasing x hx h),?_⟩
  intro x hx
  dsimp only
  have h₁ : Monotone (fun k => ENNReal.ofReal (s k x)) :=
    fun _ _ h => ENNReal.ofReal_le_ofReal (hs.increasing x hx h)
  have h₂ : Monotone (fun k => ENNReal.ofReal (t k x)) :=
    fun _ _ h => ENNReal.ofReal_le_ofReal (ht.increasing x hx h)
  rw [← hs.limit hx,← ht.limit hx]
  refine Eq.trans ?_ (ENNReal.iSup_add_iSup_of_monotone h₁ h₂).symm
  exact iSup_congr fun k => ENNReal.ofReal_add (hs.nonneg k x hx) (ht.nonneg k x hx)

abbrev IncreasingSumsApproximate := @p188_l55

theorem Approximates.measurable (hs : Approximates Ω s f) : NonnegativeMeasurable Ω f :=
  measurableCongr (measurableSup (f := fun k x => ENNReal.ofReal (s k x))
    fun k => castSimpleMeasurable (hs.simple k) (hs.nonneg k)) hs.limit

theorem measurableAdd (hf : NonnegativeMeasurable Ω f) (hg : NonnegativeMeasurable Ω g) :
    NonnegativeMeasurable Ω (fun x => f x + g x) := by
  obtain ⟨s,hs⟩ := approximants hf
  obtain ⟨t,ht⟩ := approximants hg
  exact (p188_l55 hs ht).measurable

variable [NeZero n]

theorem p188_l57 (hs : Approximates Ω s f) :
    nonnegativeIntegral Ω f = ⨆ k, simpleIntegral Ω (s k) := by
  have h := (theorem_8_2_9 (f := fun k x => ENNReal.ofReal (s k x))
    (fun k => castSimpleMeasurable (hs.simple k) (hs.nonneg k))
    (fun x hx _ _ h => ENNReal.ofReal_le_ofReal (hs.increasing x hx h))).2.2
  rw [integralCongr hs.limit] at h
  exact h.trans (iSup_congr fun k => p185_l45 (hs.simple k) (hs.nonneg k))

abbrev IntegrateIncreasingApproximants := @p188_l57

omit [NeZero n] in
theorem p189_l10 (hs : Approximates Ω s f) :
    Monotone (fun k => simpleIntegral Ω (s k)) :=
  fun i j h => proposition_8_1_10_d (hs.simple i) (hs.simple j) (hs.nonneg i)
    (fun x hx => hs.increasing x hx h)

abbrev SimpleStageIntegralMonotonicity := @p189_l10

theorem lemma_8_2_10 (hf : NonnegativeMeasurable Ω f) (hg : NonnegativeMeasurable Ω g) :
    nonnegativeIntegral Ω (fun x => f x + g x) =
      nonnegativeIntegral Ω f + nonnegativeIntegral Ω g := by
  obtain ⟨s,hs⟩ := approximants hf
  obtain ⟨t,ht⟩ := approximants hg
  rw [p188_l57 (p188_l55 hs ht),p188_l57 hs,p188_l57 ht,
    ENNReal.iSup_add_iSup_of_monotone (p189_l10 hs) (p189_l10 ht)]
  exact iSup_congr fun k => proposition_8_1_10_b (hs.simple k) (ht.simple k)
    (hs.nonneg k) (ht.nonneg k)

abbrev IntegralOfNonnegativeSum := @lemma_8_2_10

end

end Tao.Analysis2.Chapter08
