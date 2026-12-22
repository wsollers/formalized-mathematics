import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter01

open Filter
open scoped ContDiff NNReal Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {x : E} {U : Set E} {p : ℕ∞ω}

theorem p018_l01 (u : E →ₗᵢ[ℝ] F) : Function.Injective u := u.injective
abbrev NormPreservingInjection := @p018_l01

abbrev p019_l18 (f : E → F) (A : E →L[ℝ] F) (x : E) := HasFDerivAt f A x
abbrev DerivativeAt := @p019_l18

theorem p019_l23 {A B : E →L[ℝ] F} (ha : HasFDerivAt f A x) (hb : HasFDerivAt f B x) :
    A = B := ha.unique hb
abbrev UniqueDifferential := @p019_l23

theorem proposition_3_1 {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x := hg.comp x hf
abbrev ChainRule := @proposition_3_1

abbrev p020_l08 (p : ℕ∞ω) (f : E → F) (U : Set E) := ContDiffOn ℝ p f U
abbrev RegularOn := @p020_l08

theorem proposition_3_2 {V : Set F} (hf : ContDiffOn ℝ p f U) (hg : ContDiffOn ℝ p g V)
    (hr : Set.MapsTo f U V) : ContDiffOn ℝ p (g ∘ f) U := hg.comp hf hr
abbrev RegularComposition := @proposition_3_2

theorem proposition_3_6 (A : E →L[ℝ] F) (x : E) : HasFDerivAt A A x := A.hasFDerivAt
abbrev DerivativeOfLinearMap := @proposition_3_6

theorem proposition_3_7_regularity (hf : ContDiffOn ℝ p f U) (A : F →L[ℝ] G) :
    ContDiffOn ℝ p (A ∘ f) U := A.contDiff.comp_contDiffOn hf
abbrev LinearPostcomposition := @proposition_3_7_regularity

theorem proposition_3_10_i {A : E → E →L[ℝ] F} (h : ContDiffOn ℝ p A U) :
    ContDiffOn ℝ p (fun z : E × E => A z.1 z.2) (U ×ˢ Set.univ) := by
  have h₁ : ContDiffOn ℝ p (A ∘ Prod.fst) (U ×ˢ (Set.univ : Set E)) :=
    h.comp contDiffOn_fst (fun _ hz => hz.1)
  exact h₁.clm_apply contDiffOn_snd
abbrev RegularEvaluation := @proposition_3_10_i

theorem proposition_3_10_ii {A : E → E →L[ℝ] F} {B : E → F →L[ℝ] G}
    (ha : ContDiffOn ℝ p A U) (hb : ContDiffOn ℝ p B U) :
    ContDiffOn ℝ p (fun x => (B x).comp (A x)) U := hb.clm_comp ha
abbrev RegularOperatorProduct := @proposition_3_10_ii

theorem proposition_3_10_iii {a : E → ℝ} {A : E → E →L[ℝ] F}
    (ha : ContDiffOn ℝ p a U) (hA : ContDiffOn ℝ p A U) :
    ContDiffOn ℝ p (fun x => a x • A x) U := ha.smul hA
abbrev RegularOperatorScaling := @proposition_3_10_iii

theorem proposition_3_10_iv {A B : E → E →L[ℝ] F} (ha : ContDiffOn ℝ p A U) (hb : ContDiffOn ℝ p B U) :
    ContDiffOn ℝ p (fun x => A x + B x) U := ha.add hb
abbrev RegularOperatorSum := @proposition_3_10_iv

theorem lemma_5_1_nonempty {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} {T : X → X} (h : ContractingWith K T) :
    ∃ y, T y = y ∧ (∀ z, T z = z → z = y) ∧
      ∀ x, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 y) :=
  ⟨ContractingWith.fixedPoint T h, h.fixedPoint_isFixedPt,
    fun _ hz => h.fixedPoint_unique hz, h.tendsto_iterate_fixedPoint⟩
abbrev ContractionLimit := @lemma_5_1_nonempty

end Lang.IntroductionToDifferentiableManifolds.Chapter01
