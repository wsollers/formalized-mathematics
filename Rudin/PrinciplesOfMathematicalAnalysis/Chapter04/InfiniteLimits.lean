import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Jumps
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.EReal.Inv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

theorem definition_4_32 (U : Set EReal) :
    (U ∈ 𝓝 (⊤ : EReal) ↔ ∃ c : ℝ, Ioi (c : EReal) ⊆ U) ∧
    (U ∈ 𝓝 (⊥ : EReal) ↔ ∃ c : ℝ, Iio (c : EReal) ⊆ U) :=
  ⟨EReal.mem_nhds_top_iff, EReal.mem_nhds_bot_iff⟩
abbrev InfiniteNeighborhoods := @definition_4_32

-- Literal nonemptiness in the printed definition is tested before deleting x.
def definition_4_33 (E : Set ℝ) (f : ℝ → ℝ) (x A : EReal) : Prop :=
  ∀ U ∈ 𝓝 A, ∃ V ∈ 𝓝 x, (∃ t ∈ E, (t : EReal) ∈ V) ∧
    ∀ t ∈ E, (t : EReal) ∈ V → (t : EReal) ≠ x → (f t : EReal) ∈ U
abbrev PrintedExtendedLimit := @definition_4_33

noncomputable def definition_4_33_approach (E : Set ℝ) (x : EReal) : Filter ℝ :=
  comap (fun t : ℝ => (t : EReal)) (𝓝 x) ⊓ 𝓟 {t ∈ E | (t : EReal) ≠ x}
noncomputable abbrev ExtendedPuncturedApproach := @definition_4_33_approach

def definition_4_33_proper (E : Set ℝ) (f : ℝ → ℝ) (x A : EReal) : Prop :=
  (definition_4_33_approach E x).NeBot ∧
    Tendsto (fun t => (f t : EReal)) (definition_4_33_approach E x) (𝓝 A)
abbrev ExtendedLimitAtAccumulationPoint := @definition_4_33_proper

variable {E : Set ℝ} {x A B : EReal} {f g : ℝ → ℝ}

theorem definition_4_33_equiv (h : (definition_4_33_approach E x).NeBot) :
    definition_4_33 E f x A ↔ definition_4_33_proper E f x A := by
  rw [definition_4_33_proper, and_iff_right h, tendsto_def]
  constructor
  · intro H U hu
    obtain ⟨V, hv, _, k⟩ := H U hu
    exact mem_inf_of_inter (preimage_mem_comap hv) (mem_principal_self _)
      (fun _ ht => k _ ht.2.1 ht.1 ht.2.2)
  intro H U hu
  have hm := H U hu
  unfold definition_4_33_approach at hm
  rw [mem_inf_principal] at hm
  obtain ⟨V, hv, hk⟩ := hm
  haveI := h
  have he : ∀ᶠ (t : ℝ) in definition_4_33_approach E x, (t : EReal) ∈ V ∧
      t ∈ E ∧ (t : EReal) ≠ x :=
    mem_inf_of_inter (preimage_mem_comap hv) (mem_principal_self _) (fun _ ht => ht)
  obtain ⟨t, ht, htE, _⟩ := he.exists
  exact ⟨V, hv, ⟨t, htE, ht⟩, fun t ht hV hn => hk hV ⟨ht, hn⟩⟩
abbrev PrintedCriterionOnProperApproach := @definition_4_33_equiv

theorem definition_4_33_finite (p q : ℝ) :
    definition_4_33_proper E f p q ↔ definition_4_1 E f p q := by
  have he : definition_4_33_approach E p = 𝓝[E \ {p}] p := by
    unfold definition_4_33_approach
    rw [← EReal.isEmbedding_coe.isInducing.nhds_eq_comap, nhdsWithin]
    simp only [ne_eq, EReal.coe_eq_coe_iff]
    rfl
  rw [definition_4_33_proper, he, EReal.tendsto_coe, helper_punctured_iff,
    helper_limit_point_iff, accPt_principal_iff_nhdsWithin]
abbrev FiniteExtendedLimitAgreesWithMetricLimit := @definition_4_33_finite

theorem helper_isolated_counterexample :
    (∀ A, definition_4_33 {0} (fun _ => 0) 0 A) ∧
      ¬definition_4_1 {0} (fun _ : ℝ => (0 : ℝ)) 0 0 := by
  constructor
  · intro A U _
    refine ⟨univ, univ_mem, ⟨0, rfl, mem_univ _⟩, ?_⟩
    simp
  intro h
  obtain ⟨y, hy, hn, _⟩ := h.1 1 one_pos
  exact hn hy
abbrev IsolatedPointAdmitsEveryPrintedLimit := @helper_isolated_counterexample

theorem theorem_4_34 (hf : definition_4_33_proper E f x A)
    (hg : definition_4_33_proper E f x B) : B = A := by
  haveI := hf.1
  exact tendsto_nhds_unique hg.2 hf.2
abbrev ExtendedLimitUniqueOnProperApproach := @theorem_4_34

theorem theorem_4_34_add (hf : definition_4_33_proper E f x A)
    (hg : definition_4_33_proper E g x B) (h : A ≠ ⊤ ∨ B ≠ ⊥) (k : A ≠ ⊥ ∨ B ≠ ⊤) :
    definition_4_33_proper E (f + g) x (A + B) := by
  refine ⟨hf.1, ?_⟩
  have hc : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (A,B) :=
    EReal.continuousAt_add h k
  simpa only [Pi.add_apply, EReal.coe_add, Function.comp_def] using
    hc.tendsto.comp (hf.2.prodMk_nhds hg.2)
abbrev ExtendedLimitSumExcludingOppositeInfinities := @theorem_4_34_add

theorem theorem_4_34_mul (hf : definition_4_33_proper E f x A)
    (hg : definition_4_33_proper E g x B) (h₁ : A ≠ 0 ∨ B ≠ ⊥) (h₂ : A ≠ 0 ∨ B ≠ ⊤)
    (h₃ : A ≠ ⊥ ∨ B ≠ 0) (h₄ : A ≠ ⊤ ∨ B ≠ 0) :
    definition_4_33_proper E (f * g) x (A * B) := by
  refine ⟨hf.1, ?_⟩
  simpa only [Pi.mul_apply, EReal.coe_mul] using EReal.Tendsto.mul hf.2 hg.2 h₁ h₂ h₃ h₄
abbrev ExtendedLimitProductExcludingZeroTimesInfinity := @theorem_4_34_mul

theorem helper_extended_inverse {l : Filter ℝ}
    (h : Tendsto (fun t => (g t : EReal)) l (𝓝 B)) (hb : B ≠ 0) :
    Tendsto (fun t => ((g t)⁻¹ : ℝ)) l (𝓝 (B⁻¹).toReal) := by
  induction B using EReal.rec with
  | coe b =>
    simpa only [← EReal.coe_inv, EReal.toReal_coe] using (EReal.tendsto_coe.mp h).inv₀ (EReal.coe_ne_zero.mp hb)
  | top =>
    have ht : Tendsto g l atTop := tendsto_atTop.2 fun b =>
      (EReal.tendsto_nhds_top_iff_real.mp h b).mono fun _ ht => (EReal.coe_lt_coe_iff.mp ht).le
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  | bot =>
    have ht : Tendsto g l atBot := tendsto_atBot.2 fun b =>
      (EReal.tendsto_nhds_bot_iff_real.mp h b).mono fun _ ht => (EReal.coe_lt_coe_iff.mp ht).le
    simpa [Function.comp_def] using tendsto_inv_atBot_zero.comp ht
abbrev ReciprocalLimitAtNonzeroExtendedValue := @helper_extended_inverse

theorem theorem_4_34_div (hf : definition_4_33_proper E f x A)
    (hg : definition_4_33_proper E g x B) (hb : B ≠ 0)
    (h : (A ≠ ⊤ ∧ A ≠ ⊥) ∨ (B ≠ ⊤ ∧ B ≠ ⊥)) :
    definition_4_33_proper E (f / g) x (A / B) ∧
      ∀ᶠ t in definition_4_33_approach E x, g t ≠ 0 := by
  refine ⟨⟨hf.1, ?_⟩, (hg.2.eventually_ne hb).mono fun _ ht => EReal.coe_ne_zero.mp ht⟩
  have hi := EReal.tendsto_coe.mpr (helper_extended_inverse hg.2 hb)
  have he : ((B⁻¹).toReal : EReal) = B⁻¹ := by cases B using EReal.rec <;> simp [← EReal.coe_inv]
  rw [he] at hi
  have H : (A ≠ ⊥ ∨ B⁻¹ ≠ 0) ∧ (A ≠ ⊤ ∨ B⁻¹ ≠ 0) := by
    rcases h with ha | hb'
    · exact ⟨Or.inl ha.2, Or.inl ha.1⟩
    have hn : B⁻¹ ≠ 0 := by cases B using EReal.rec <;> simp_all [← EReal.coe_inv]
    exact ⟨Or.inr hn, Or.inr hn⟩
  have hk := EReal.Tendsto.mul hf.2 hi (Or.inr (he ▸ EReal.coe_ne_bot _))
    (Or.inr (he ▸ EReal.coe_ne_top _)) H.1 H.2
  simpa only [Pi.div_apply, div_eq_mul_inv, EReal.coe_mul, EReal.coe_inv] using hk
abbrev ExtendedQuotientExcludingZeroAndInfiniteRatios := @theorem_4_34_div

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
