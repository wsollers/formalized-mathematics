import Abbott.UnderstandingAnalysis.Chapter05.Corners
import Abbott.UnderstandingAnalysis.Chapter05.Variants
import Abbott.UnderstandingAnalysis.Chapter03.TypicalFunctions
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}
open Chapter03 MeasureTheory

theorem theorem_P173L057 : ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧
    ∀ q : ℚ, ¬ DifferentiableAt ℝ f (q:ℝ) := by
  obtain ⟨u,hu⟩ := exists_surjective_nat ℚ
  obtain ⟨h,k,m⟩ := theorem_P178L011 (fun n => u n)
  refine ⟨_,h.add continuous_id,k,fun q => ?_⟩
  obtain ⟨n,rfl⟩ := hu q
  exact m n
abbrev RationalCorners := @theorem_P173L057

theorem theorem_P177L065 : DifferentiableSomewhereᶜ ∈ residual Paths ∧ Dense DifferentiableSomewhereᶜ :=
  Chapter03.theorem_P121L040
abbrev TypicalNowhereDifferentiability := @theorem_P177L065

theorem theorem_P178L013 (h : Monotone f) : ∀ᵐ x, DifferentiableAt ℝ f x := h.ae_differentiableAt
abbrev MonotoneAlmostEverywhere := @theorem_P178L013

theorem theorem_P178L023 (h : ∀ x, HasDerivAt f (D x) x)
    (hl : Tendsto D (𝓝[<] a) (𝓝 c)) (hr : Tendsto D (𝓝[>] a) (𝓝 d)) : c = d := by
  have l := theorem_P156L012.mp (h a)
  have t : Tendsto (fun x => f x-f a) (𝓝 a) (𝓝 0) := by
    simpa using (h a).continuousAt.tendsto.sub_const (f a)
  have u : Tendsto (fun x => x-a) (𝓝 a) (𝓝 0) := by
    simpa using (show Tendsto (fun x => x) (𝓝 a) (𝓝 a) from tendsto_id).sub_const a
  have p : c = D a := tendsto_nhds_unique
    (HasDerivAt.lhopital_zero_nhdsLT (f' := D) (g' := fun _ => 1)
      (Eventually.of_forall fun x => (h x).sub_const (f a))
      (Eventually.of_forall fun x => (hasDerivAt_id' x).sub_const a)
      (Eventually.of_forall fun _ => one_ne_zero)
      (t.mono_left nhdsWithin_le_nhds) (u.mono_left nhdsWithin_le_nhds) (by simpa using hl))
    (l.mono_left (nhdsLT_le_nhdsNE a))
  exact p.trans (tendsto_nhds_unique (l.mono_left (nhdsGT_le_nhdsNE a))
    (HasDerivAt.lhopital_zero_nhdsGT (f' := D) (g' := fun _ => 1)
      (Eventually.of_forall fun x => (h x).sub_const (f a))
      (Eventually.of_forall fun x => (hasDerivAt_id' x).sub_const a)
      (Eventually.of_forall fun _ => one_ne_zero)
      (t.mono_left nhdsWithin_le_nhds) (u.mono_left nhdsWithin_le_nhds) (by simpa using hr)))
abbrev NoDerivativeJump := @theorem_P178L023

theorem theorem_P178L031 (h : Continuous f) (a : ℝ) : ∀ b, HasDerivAt (fun u => ∫ x in a..u, f x) (f b) b :=
  fun _ => intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
abbrev ContinuousPrimitive := @theorem_P178L031

theorem theorem_P178L037 : (fun u : ℝ => ∫ x in (0:ℝ)..u, if x ≤ 0 then (-1:ℝ) else 1) = abs ∧
    Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  refine ⟨?_,example_5_2_2_ii⟩
  funext u
  rcases le_total 0 u with hu|hu
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) (Eventually.of_forall fun x hx => by
      rw [uIoc_of_le hu] at hx; exact if_neg (not_le.mpr hx.1))]
    simp [abs_of_nonneg hu]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (-1:ℝ)) (Eventually.of_forall fun x hx => by
    rw [uIoc_of_ge hu] at hx; exact if_pos hx.2)]
  simp [abs_of_nonpos hu]
abbrev IntegratedCorner := @theorem_P178L037

theorem theorem_P165L045 (h : DifferentiableOn ℝ f (Ioo a b)) :
    MonotoneOn f (Ioo a b) ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv f x := by
  constructor
  · intro m x hx
    rw [← derivWithin_of_isOpen isOpen_Ioo hx]
    exact m.derivWithin_nonneg
  intro p
  exact monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h.continuousOn (h.mono interior_subset)
    (fun x hx => p x (interior_subset hx))
abbrev DerivativeSignCriterion := @theorem_P165L045

end Abbott.UnderstandingAnalysis.Chapter05
