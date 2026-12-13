import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperCancellation
import Bruckner.ElementaryRealAnalysis.Chapter08.InfiniteImproperOscillation
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamplesCriterion

/-! §8.8, pp. 528–530. The two introductory examples converge absolutely.
The signed limits in the definitions also allow genuinely conditional
examples. Null support, in contrast, need not give even proper truncations. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set Filter MeasureTheory
open Chapter05 (RealCharacteristic)
open scoped Topology

noncomputable section

theorem p550_l12 :
    ContinuousOn InverseSquareRoot (Ioc 0 1) ∧
    ¬ ContinuousWithinAt InverseSquareRoot (Icc 0 1) 0 ∧
    UnboundedFromRight InverseSquareRoot 0 ∧ ¬ RiemannIntegrable InverseSquareRoot 0 1 ∧
    (∀ δ ∈ Ioo (0 : ℝ) 1, HasRiemannIntegral InverseSquareRoot δ 1 (2 - 2 * Real.sqrt δ)) ∧
    Tendsto (fun δ => 2 - 2 * Real.sqrt δ) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun δ => ∫ x in δ..1, InverseSquareRoot x) (𝓝[>] 0) (𝓝 2) ∧
    HasRiemannLeftImproper InverseSquareRoot 0 1 2 ∧
    RiemannLeftAbsolutelyConverges InverseSquareRoot 0 1 := by
  obtain ⟨hc, hd, hu, hn⟩ := p525_l20
  have hi := (p550_l22 hc).mpr p525_l37
  obtain ⟨J, hj⟩ := p527_l30.2
  refine ⟨hc, hd, hu, hn, fun _ h => (p525_l30 h).2, p525_l37.2.2.2.congr' ?_, p525_l37.2.2.2, hi,
    ⟨2, hi⟩, J, (p550_l22 hc.abs).mpr ⟨?_, hj⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact (theorem_8_17_value (p525_l30 hδ).2).2.symm
  · simpa only [UnboundedFromRight, p527_l07, abs_abs] using hu

abbrev InverseRootTaggedTruncationsConvergeAbsolutelyToTwo := p550_l12

theorem p551_l10 (a : ℝ) : ¬ ∃ u v : ℝ, Icc u v = Ici a := by
  rintro ⟨u, v, he⟩
  obtain ⟨x, hx⟩ := exists_gt (max a v)
  obtain ⟨ha, hv⟩ := max_lt_iff.mp hx
  have h : x ∈ Icc u v := by rw [he]; exact ha.le
  exact hv.not_ge h.2

abbrev NoFiniteTaggedIntervalIsARay := p551_l10

theorem p551_l12 :
    (∀ X : ℝ, 1 < X → HasRiemannIntegral (fun x => 1 / x ^ 2) 1 X (1 - 1 / X)) ∧
    Tendsto (fun X : ℝ => 1 - 1 / X) atTop (𝓝 1) ∧
    Tendsto (fun X : ℝ => ∫ x in (1 : ℝ)..X, 1 / x ^ 2) atTop (𝓝 1) ∧
    HasRiemannTailIntegral (fun x => 1 / x ^ 2) 1 1 ∧
    RiemannTailAbsolutelyConverges (fun x => 1 / x ^ 2) 1 := by
  obtain ⟨hval, hi⟩ := p529_l06
  have h := (p551_l11 hi.1).mpr hi
  obtain ⟨J, hj⟩ := p530_l33.2
  refine ⟨fun X hx => ?_, ?_, hi.2, h, ⟨1, h⟩, J, (p551_l11 hi.1.abs).mpr hj⟩
  · exact (riemannIntegral_iff ((definition_8_29_iff.mp h).1 X hx)).mpr (hval X hx.le).symm
  · simpa only [one_div, sub_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1

abbrev ReciprocalSquareTaggedPrefixesConvergeAbsolutelyToOne := p551_l12

theorem p551_l49 {f : ℝ → ℝ} {a b : ℝ} (h : RiemannLeftConverges f a b) :
    ¬ RiemannIntegrable f a b := by
  obtain ⟨_, hi⟩ := h
  intro hp
  obtain ⟨M, hM⟩ := p550_l07 hp
  obtain ⟨x, hx, hm⟩ :=
    (definition_8_28_iff.mp hi).2.1 (b - a) (sub_pos.mpr hi.1) M
  exact hm.not_ge (hM x ⟨hx.1.le, by linarith [hx.2]⟩)

abbrev GenuinelySingularIntegralsAreNotOrdinary := @p551_l49

theorem p551_l50 (f : ℝ → ℝ) (a b : ℝ) :
    (a < b → UnboundedFromRight f a →
      (∀ δ ∈ Ioo 0 (b - a), RiemannIntegrable f (a + δ) b) →
      RiemannLeftDiverges f a b ∨ RiemannLeftAbsolutelyConverges f a b ∨
        RiemannLeftConditionallyConverges f a b) ∧
    ((∀ X : ℝ, a < X → RiemannIntegrable f a X) →
      RiemannTailDiverges f a ∨ RiemannTailAbsolutelyConverges f a ∨
        RiemannTailConditionallyConverges f a) := by
  constructor
  · intro hab hu hp
    by_cases hc : RiemannLeftConverges f a b
    · by_cases ha : RiemannLeftConverges (fun x => |f x|) a b
      · exact Or.inr (Or.inl ⟨hc, ha⟩)
      · exact Or.inr (Or.inr ⟨hc, ha⟩)
    · exact Or.inl ⟨hab, hu, hp, hc⟩
  · intro hp
    by_cases hc : RiemannTailConverges f a
    · by_cases ha : RiemannTailConverges (fun x => |f x|) a
      · exact Or.inr (Or.inl ⟨hc, ha⟩)
      · exact Or.inr (Or.inr ⟨hc, ha⟩)
    · exact Or.inl ⟨hp, hc⟩

abbrev ImproperTaggedConvergenceAlternatives := p551_l50

theorem p551_l51 :
    (∃ f, RiemannLeftConditionallyConverges f 0 1) ∧
      RiemannTailConditionallyConverges Real.sinc 0 := by
  obtain ⟨f, I, hi, hn⟩ := p527_l26
  have hf := hi.2.1
  obtain ⟨J, hj⟩ := exercise_8_5_10.1
  refine ⟨⟨f, ⟨I, (p550_l22 hf).mpr hi⟩, ?_⟩, ⟨J, (p551_l11 hj.1).mpr hj⟩, ?_⟩
  · rintro ⟨K, hk⟩
    exact hn ⟨K, ((p550_l22 hf.abs).mp hk).2⟩
  · rintro ⟨K, hk⟩
    exact exercise_8_5_10.2 ⟨⟨J, hj⟩, K, (p551_l11 hj.1.abs).mp hk⟩

abbrev BothImproperTaggedIntegralsAdmitConditionalConvergence := p551_l51

private theorem supportedOnRationals {f : ℝ → ℝ} (h : ∀ x ∉ RationalPoints, f x = 0) :
    Integrable f volume := by
  apply (show Integrable (0 : ℝ → ℝ) volume from integrable_zero ℝ ℝ volume).congr
  filter_upwards [(countable_range ((↑) : ℚ → ℝ)).ae_notMem volume] with x hx
  exact (h x hx).symm

theorem p552_l05 :
    ∃ f : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ 1) ∧ Integrable f volume ∧
      ¬ RiemannIntegrable f 0 1 :=
  ⟨RealCharacteristic RationalPoints, example_8_13.1,
    supportedOnRationals fun x hx => (Chapter05.p318_l33 x).2 hx, example_8_13.2⟩

abbrev AMeasurableBoundedFunctionMissedByOrdinaryTaggedSums := p552_l05

theorem p552_l07 :
    ∃ f : ℝ → ℝ, UnboundedFromRight f 0 ∧ Integrable f volume ∧
      (∀ a b : ℝ, 0 < a → a < b → ¬ RiemannIntegrable f a b) ∧
      ¬ RiemannLeftConverges f 0 1 := by
  let d := RealCharacteristic RationalPoints
  let f := fun x : ℝ => x⁻¹ * d x
  have hu : UnboundedFromRight f 0 := by
    intro δ hδ M
    have ht : {x : ℝ | M < x⁻¹} ∈ 𝓝[>] 0 :=
      tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop M)
    obtain ⟨ε, he, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
    obtain ⟨x, hx, hq⟩ := (example_4_2_5.2 0 (min δ ε) (lt_min hδ he)).1
    obtain ⟨hxδ, hxε⟩ := lt_min_iff.mp hx.2
    refine ⟨x, ⟨hx.1, by rwa [zero_add]⟩, ?_⟩
    have hm : M < x⁻¹ := hs ⟨hx.1, hxε⟩
    simpa only [f, d, (Chapter05.p318_l33 x).1 hq, mul_one] using
      hm.trans_le (le_abs_self _)
  have hi : Integrable f volume := supportedOnRationals fun x hx => by
    simp only [f, d, (Chapter05.p318_l33 x).2 hx, mul_zero]
  have hn (a b : ℝ) (ha : 0 < a) (hab : a < b) : ¬ RiemannIntegrable f a b := by
    intro hp
    have he : ∀ x ∈ Icc a b, d x = x * f x :=
      fun x hx => (mul_inv_cancel_left₀ (ha.trans_le hx.1).ne' (d x)).symm
    apply exercise_8_6_1 hab
    refine (theorem_8_17 hab).mpr ⟨⟨1, fun x _ => ?_⟩, ?_⟩
    · rw [abs_of_nonneg (p534_l21 x).1]
      exact (p534_l21 x).2
    · refine (Chapter06.definition_6_30_iff _).mpr
        (measure_mono_null ?_ ((Chapter06.definition_6_30_iff _).mp (p541_l09 hp)))
      rintro x ⟨hx, hd⟩
      exact ⟨hx, fun hc => hd ((continuousWithinAt_id.mul hc).congr_of_mem he hx)⟩
  refine ⟨f, hu, hi, hn, ?_⟩
  rintro ⟨I, hI⟩
  exact hn _ _ (by norm_num : (0 : ℝ) < 0 + 1 / 2) (by norm_num : (0 : ℝ) + 1 / 2 < 1)
    ((definition_8_28_iff.mp hI).2.2.1 (1 / 2) (by constructor <;> norm_num))

abbrev AnIntegrableSingularityWithoutAnyProperTaggedTruncations := p552_l07

end
end Bruckner.ElementaryRealAnalysis.Chapter08
