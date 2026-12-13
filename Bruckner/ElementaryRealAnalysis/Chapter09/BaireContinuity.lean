import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimitsExercises
import Bruckner.ElementaryRealAnalysis.Chapter07.QuotientExercises
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuityOscillation
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! §9.8, pp. 586–588. In the book's forward quotients the first index is
one. Near the right endpoint of an open interval we shorten the increment
so that every approximant samples the function only inside that interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

noncomputable section

theorem p608_l23 {I : Set ℝ} {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hG : ∀ n, ContinuousOn (G n) I) (hu : TendstoUniformlyOn G g atTop I) :
    ContinuousOn g I :=
  hu.continuousOn (Eventually.of_forall hG).frequently

abbrev UniformConvergencePreservesContinuityOnDomain := @p608_l23

/-- The example recalled from §9.2, retaining the endpoint `1`. -/
theorem p608_l20 :
    ∃ (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, ContinuousOn (G n) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => G n x) atTop (𝓝 (g x))) ∧
      ¬ ContinuousOn g (Icc 0 1) ∧ ¬ TendstoUniformlyOn G g atTop (Icc 0 1) := by
  obtain ⟨G, g, hc, ht, hd⟩ := Chapter05.exercise_5_9_19_b
  exact ⟨G, g, hc, ht, hd, fun hu => hd (p608_l23 hc hu)⟩

abbrev ContinuousPowersDoNotConvergeUniformly := p608_l20

theorem p608_l26 {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hz : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (f (x + h n) - f x) / h n) atTop (𝓝 (deriv f x)) := by
  have hq := (Chapter07.note_161 f x (𝓝 (deriv f x))).mp
    ((Chapter05.p287_l14 f x (deriv f x)).mp hf.hasDerivAt)
  have ht : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall fun n => (hp n).ne'⟩
  exact hq.comp ht

abbrev DerivativeAlongPositiveNullIncrements := @p608_l26

abbrev p608_l33 (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (f (x + 1 / ((n : ℝ) + 1)) - f x) / (1 / ((n : ℝ) + 1))

abbrev ForwardReciprocalQuotient := p608_l33

theorem p609_l04 {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    (∀ n, Continuous (p608_l33 f n)) ∧
      ∀ x, Tendsto (fun n => p608_l33 f n x) atTop (𝓝 (deriv f x)) := by
  constructor
  · intro n
    let h : ℝ := 1 / ((n : ℝ) + 1)
    have ht : Continuous (fun x : ℝ => x + h) := continuous_id.add continuous_const
    exact ((hf.continuous.comp ht).sub hf.continuous).div_const h
  · intro x
    exact p608_l26 (hf x) (h := fun n => 1 / ((n : ℝ) + 1))
      (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat

abbrev ContinuousForwardQuotientsConvergeToDerivative := @p609_l04

private theorem openDomainContinuity {I : Set ℝ} (ho : IsOpen I)
    {G : ℕ → I → ℝ} {g : ℝ → ℝ} (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x.val))) :
    Dense {x : I | ContinuousAt g x.val} ∧ IsGδ {x : I | ContinuousAt g x.val} ∧
      {x : I | ContinuousAt g x.val} ∈ residual I := by
  have he : {x : I | ContinuousAt g x.val} = {x | ContinuousAt (I.restrict g) x} := by
    ext x
    exact (continuousWithinAt_iff_continuousAt (ho.mem_nhds x.property)).symm.trans
      (continuousWithinAt_iff_continuousAt_restrict g x.property)
  rw [he]
  letI : BaireSpace I := ho.baireSpace
  exact theorem_9_39_baire (g := I.restrict g) hG hlim

theorem p609_l09 {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Dense {x | ContinuousAt (deriv f) x} ∧ IsGδ {x | ContinuousAt (deriv f) x} ∧
      {x | ContinuousAt (deriv f) x} ∈ residual ℝ := by
  obtain ⟨hc, ht⟩ := p609_l04 hf
  have hd := (openDomainContinuity (I := univ) isOpen_univ
    (G := fun n => univ.restrict (p608_l33 f n)) (g := deriv f)
    (fun n => (hc n).comp continuous_subtype_val) (fun x => ht x.val)).1
  rw [Subtype.dense_iff] at hd
  have hd' : Dense {x | ContinuousAt (deriv f) x} := by
    intro x
    refine closure_mono ?_ (hd (mem_univ x))
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hδ := IsGδ.setOf_continuousAt (deriv f)
  exact ⟨hd', hδ, residual_of_dense_Gδ hδ hd'⟩

abbrev DerivativeContinuityPointsOnTheLine := @p609_l09

theorem p610_l40 (a b : ℝ) :
    ∃ h : ℕ → Ioo a b → ℝ, (∀ n, Continuous (h n)) ∧
      (∀ n x, 0 < h n x ∧ x.val + h n x ∈ Ioo a b) ∧
      ∀ x, Tendsto (fun n => h n x) atTop (𝓝 0) := by
  let h (n : ℕ) (x : Ioo a b) := min ((b - x.val) / 2) (1 / ((n : ℝ) + 1))
  have hp (n : ℕ) (x : Ioo a b) : 0 < h n x :=
    lt_min (half_pos (sub_pos.mpr x.property.2)) (by positivity)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro n
    have hc : Continuous (fun x : Ioo a b => (b - x.val) / 2) :=
      (continuous_const.sub continuous_subtype_val).div_const 2
    exact hc.min continuous_const
  · intro n x
    refine ⟨hp n x, x.property.1.trans (lt_add_of_pos_right _ (hp n x)), ?_⟩
    have hu : h n x ≤ (b - x.val) / 2 := min_le_left _ _
    linarith only [hu, x.property.2]
  · intro x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun n => (hp n x).le) (fun n => min_le_right _ _)

abbrev ContinuousPositiveIncrementsInsideOpenInterval := p610_l40

theorem corollary_9_40_quotients {a b : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ G : ℕ → Ioo a b → ℝ, (∀ n, Continuous (G n)) ∧
      ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (deriv f x.val)) := by
  obtain ⟨h, hc, hp, hz⟩ := p610_l40 a b
  refine ⟨fun n x => (f (x.val + h n x) - f x.val) / h n x, ?_, ?_⟩
  · intro n
    have hu : Continuous (fun x : Ioo a b => f (x.val + h n x)) :=
      hf.continuousOn.comp_continuous (continuous_subtype_val.add (hc n))
        (fun x => (hp n x).2)
    have hv : Continuous (fun x : Ioo a b => f x.val) :=
      hf.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)
    exact (hu.sub hv).div (hc n) (fun x => (hp n x).1.ne')
  · intro x
    exact p608_l26 (hf.differentiableAt (isOpen_Ioo.mem_nhds x.property))
      (h := fun n => h n x) (fun n => (hp n x).1) (hz x)

abbrev DerivativeAsContinuousPointwiseLimitOnOpenInterval := @corollary_9_40_quotients

theorem p609_l10 {a b : ℝ} {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioo a b)) :
    Dense {x : Ioo a b | ContinuousAt (deriv f) x.val} ∧
      IsGδ {x : Ioo a b | ContinuousAt (deriv f) x.val} ∧
      {x : Ioo a b | ContinuousAt (deriv f) x.val} ∈ residual (Ioo a b) := by
  obtain ⟨G, hc, ht⟩ := corollary_9_40_quotients hf
  exact openDomainContinuity isOpen_Ioo (g := deriv f) hc ht

abbrev DerivativeContinuityPointsOnOpenInterval := @p609_l10

theorem corollary_9_40 {a b : ℝ} {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioo a b)) :
    {x : Ioo a b | ContinuousAt (deriv f) x.val} ∈ residual (Ioo a b) ∧
      Dense {x : Ioo a b | ContinuousAt (deriv f) x.val} := by
  obtain ⟨hd, _, hr⟩ := p609_l10 hf
  exact ⟨hr, hd⟩

abbrev DerivativeContinuityIsResidualAndDense := @corollary_9_40

end

end Bruckner.ElementaryRealAnalysis.Chapter09
