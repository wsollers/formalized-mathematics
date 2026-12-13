import Bruckner.ElementaryRealAnalysis.Chapter05.CountableDiscontinuities
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeContinuityOscillation
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireCharacterization
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! §9.8, Exercises 1–3, 5 and Note 248. Index zero uses the increment `1`.
Two spikes of opposite sign give both failures at a single level. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter06
open scoped Topology NNReal
open Chapter05 (RealCharacteristic)

noncomputable section

theorem note_248 {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hu : UniformLimitOn (ForwardReciprocalQuotient F) (deriv F) univ) :
    Continuous (deriv F) :=
  continuousOn_univ.mp (p608_l23 (fun n => ((p609_l04 hF).1 n).continuousOn) hu)

abbrev UniformForwardQuotientsForceContinuousDerivative := @note_248

theorem exercise_9_8_1 :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧
      let G := fun (n : ℕ) (x : ℝ) =>
        ((n : ℝ) + 1) * (F (x + 1 / ((n : ℝ) + 1)) - F x)
      PointwiseLimitOn G (deriv F) univ ∧ ¬ UniformLimitOn G (deriv F) univ := by
  obtain ⟨F, hF, hd⟩ := Chapter07.exercise_7_2_21
  refine ⟨F, hF, ?_⟩
  intro G
  have he : G = ForwardReciprocalQuotient F := by
    funext n x
    simp only [G, ForwardReciprocalQuotient, p608_l33, div_eq_mul_inv, one_mul, inv_inv]
    exact mul_comm _ _
  rw [he]
  exact ⟨fun x _ => (p609_l04 hF).2 x, fun hu => hd (note_248 hF hu).continuousAt⟩

abbrev ForwardQuotientsConvergeOnlyPointwise := exercise_9_8_1

theorem baireOneClosedCharacteristic {S : Set ℝ} (hs : IsClosed S) :
    BaireOneOn (RealCharacteristic S) univ := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hz : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n x => (thickenedIndicator (hp n) S x : ℝ),
    fun n => (NNReal.continuous_coe.comp (thickenedIndicator (hp n) S).continuous).continuousOn,
    ?_⟩
  intro x _
  have h := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hp hz S) x
  rw [hs.closure_eq] at h
  have he : RealCharacteristic S x = ((S.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by
    by_cases hx : x ∈ S <;> simp [RealCharacteristic, Chapter05.p318_l29, hx]
  rw [he]
  exact NNReal.tendsto_coe.mpr h

private theorem oppositeSpikes :
    ∃ f : ℝ → ℝ, BaireOneOn f univ ∧ {x | 0 < f x} = {0} ∧ {x | f x < 0} = {1} := by
  obtain ⟨G, hG, hg⟩ := baireOneClosedCharacteristic (isClosed_singleton (x := (0 : ℝ)))
  obtain ⟨H, hH, hh⟩ := baireOneClosedCharacteristic (isClosed_singleton (x := (1 : ℝ)))
  refine ⟨fun x => RealCharacteristic {0} x - RealCharacteristic {1} x,
    ⟨fun n x => G n x - H n x, fun n => (hG n).sub (hH n),
      fun x hx => (hg x hx).sub (hh x hx)⟩, ?_, ?_⟩
  all_goals
    ext x
    by_cases h₀ : x = 0
    · subst x
      norm_num [RealCharacteristic, Chapter05.p318_l29, Set.indicator]
    by_cases h₁ : x = 1
    · subst x
      norm_num [RealCharacteristic, Chapter05.p318_l29, Set.indicator]
    simp [RealCharacteristic, Chapter05.p318_l29, Set.indicator, h₀, h₁]

theorem exercise_9_8_2 :
    ∃ (f : ℝ → ℝ) (a : ℝ), BaireOneOn f univ ∧
      ¬ IsOpen {x | a < f x} ∧ ¬ IsOpen {x | f x < a} ∧
      IsFσ {x | a < f x} ∧ IsFσ {x | f x < a} := by
  obtain ⟨f, hf, hp, hn⟩ := oppositeSpikes
  refine ⟨f, 0, hf, ?_⟩
  rw [hp, hn]
  exact ⟨not_isOpen_singleton _, not_isOpen_singleton _,
    IsFσ.of_isClosed isClosed_singleton, IsFσ.of_isClosed isClosed_singleton⟩

abbrev NeitherStrictLevelNeedBeOpen := exercise_9_8_2

theorem exercise_9_8_3 :
    ∃ (f : ℝ → ℝ) (a : ℝ), BaireOneOn f univ ∧
      ¬ IsClosed {x | a ≤ f x} ∧ ¬ IsClosed {x | f x ≤ a} ∧
      IsGδ {x | a ≤ f x} ∧ IsGδ {x | f x ≤ a} := by
  obtain ⟨f, a, hf, hp, hn, hfp, hfn⟩ := exercise_9_8_2
  refine ⟨f, a, hf, ?_⟩
  have h₁ : {x | a ≤ f x} = {x | f x < a}ᶜ := by ext; simp
  have h₂ : {x | f x ≤ a} = {x | a < f x}ᶜ := by ext; simp
  rw [h₁, h₂]
  exact ⟨fun h => hn (isClosed_compl_iff.mp h), fun h => hp (isClosed_compl_iff.mp h), hfn, hfp⟩

abbrev NeitherWeakLevelNeedBeClosed := exercise_9_8_3

/-- Outside the relative interior of an open-set preimage, every point
of that preimage must be a discontinuity. No endpoints need to be removed. -/
theorem exercise_9_8_5 {f : ℝ → ℝ} {I : Set ℝ}
    (hd : {x ∈ I | ¬ ContinuousWithinAt f I x}.Countable) : BaireOneOn f I := by
  have hpre {U : Set ℝ} (ho : IsOpen U) : IsFσ (I.restrict f ⁻¹' U) := by
    let S := I.restrict f ⁻¹' U
    have hc : (S \ interior S).Countable := by
      refine (hd.preimage (show Function.Injective (Subtype.val : I → ℝ)
        from Subtype.val_injective)).mono ?_
      rintro x ⟨hx, hn⟩
      refine ⟨x.property, fun h => hn ?_⟩
      have ht := (continuousWithinAt_iff_continuousAt_restrict f x.property).mp h
      exact mem_interior_iff_mem_nhds.mpr (ht.preimage_mem_nhds (ho.mem_nhds hx))
    have he : S = interior S ∪ (S \ interior S) := (union_sdiff_cancel interior_subset).symm
    change IsGδ Sᶜ
    rw [he, compl_union]
    exact isOpen_interior.isClosed_compl.isGδ.inter hc.isGδ_compl
  exact p611_l08.mpr fun a =>
    ⟨hpre (U := Ioi a) isOpen_Ioi, hpre (U := Iio a) isOpen_Iio⟩

abbrev CountableDiscontinuitiesGiveBaireOne := @exercise_9_8_5

theorem exercise_9_8_5_in_particular {f : ℝ → ℝ} {I : Set ℝ}
    (hf : Chapter05.MonotonicOn f I) : BaireOneOn f I :=
  exercise_9_8_5 (Chapter05.p362_l08 hf)

abbrev MonotonicBaireOneByCountableDiscontinuities := @exercise_9_8_5_in_particular

end

end Bruckner.ElementaryRealAnalysis.Chapter09
