import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmeticFat
import Bruckner.ElementaryRealAnalysis.Chapter07.CantorDerivative
import Bruckner.ElementaryRealAnalysis.Chapter08.VolterraFTC
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue

/-! Exercise 8.7.9(d), Note 237 and the Volterra comparison in §9.7
(PDF 549, 557, 606–607; printed 527, 535, 584–585).

Use the same waves as Exercise 7.4.2. Their derivative bound does not
depend on the length of the gap. Positive measure obstructs integration
on the whole interval, while nowhere density leaves smaller intervals
where the derivative is continuous. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter06 Chapter07 Chapter07.CantorDerivativeProof Filter MeasureTheory Set
open scoped NNReal Topology

variable {P : Set ℝ} {a b x : ℝ}

private theorem smoothGapWave (hx : x ∈ Ioo a b) : ContDiffAt ℝ 1 (gapWave a b) x := by
  let t : ℝ → ℝ := fun y => (b - a) * ((y - a) * (b - y))
  have hp : 0 < t x :=
    mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hc (c : ℝ) : ContDiffAt ℝ 1 (fun _ : ℝ => c) x := contDiffAt_const
  have hi : ContDiffAt ℝ 1 (fun y : ℝ => y) x := contDiffAt_id
  have ht : ContDiffAt ℝ 1 t x := (hc (b - a)).mul ((hi.sub (hc a)).mul ((hc b).sub hi))
  have hs : ContDiffAt ℝ 1 (fun y => Real.sin (1 / t y)) x := ((hc 1).div ht hp.ne').sin
  have hn : 1 + 2 * t x ≠ 0 := by positivity
  change ContDiffAt ℝ 1
    (fun y => t y ^ 2 * Real.sin (1 / t y) / (1 + 2 * t y) / (b - a) ^ 2) x
  exact (((ht.pow 2).mul hs).div ((hc 1).add ((hc 2).mul ht)) hn).div_const ((b - a) ^ 2)

private theorem gapDerivative (D : CantorGapListing P) (hx : x ∈ Ioo (0 : ℝ) 1 \ P) :
    |deriv (cantorPatch D) x| ≤ 1 ∧ ContinuousAt (deriv (cantorPatch D)) x := by
  rw [D.cover] at hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  have he : cantorPatch D =ᶠ[𝓝 x] gapWave (D.a n) (D.b n) :=
    eventually_of_mem (Ioo_mem_nhds hn.1 hn.2) fun _ hy => ((exercise_7_4_2_b D).2 n).1 hy
  constructor
  · rw [he.deriv_eq]
    obtain ⟨_, _, _, _, _, _, _, hb⟩ := exercise_7_4_2_a (D.lt n)
    exact (hb x (Ioo_subset_Icc_self hn)).2
  · have hc := (smoothGapWave hn).congr_of_eventuallyEq he
    exact (hc.derivWithin (m := 0) (by simp)).continuousAt

private theorem exteriorDerivative (D : CantorGapListing P) (hx : x ∉ Ioo (0 : ℝ) 1) :
    deriv (cantorPatch D) x = 0 := by
  classical
  have hz (y : ℝ) (hy : y ∉ Ioo (0 : ℝ) 1) : cantorPatch D y = 0 := by
    have hn : ¬ ∃ n, y ∈ Ioo (D.a n) (D.b n) := by
      intro h
      have he : y ∈ Ioo (0 : ℝ) 1 \ P := by rw [D.cover]; exact mem_iUnion.mpr h
      exact hy he.1
    rw [cantorPatch, dif_neg hn]
  apply deriv_zero_of_frequently_const (c := 0)
  rcases le_or_gt x 0 with hl | hl
  · refine Frequently.filter_mono ?_ (nhdsLT_le_nhdsNE x)
    apply Eventually.frequently
    exact eventually_nhdsWithin_of_forall fun y hy =>
      hz y fun h => (not_lt_of_ge hl) (h.1.trans hy)
  · have hr : 1 ≤ x := le_of_not_gt fun h => hx ⟨hl, h⟩
    refine Frequently.filter_mono ?_ (nhdsGT_le_nhdsNE x)
    apply Eventually.frequently
    exact eventually_nhdsWithin_of_forall fun y hy =>
      hz y fun h => (not_lt_of_ge hr) (lt_trans hy h.2)

theorem p606_l32 (D : CantorGapListing P) (hP : IsRealCantorSet P) (hs : P ⊆ Icc 0 1) :
    Differentiable ℝ (cantorPatch D) ∧ (∀ x, |deriv (cantorPatch D) x| ≤ 1) ∧
    LipschitzWith 1 (cantorPatch D) ∧
    ∀ x ∈ P, cantorPatch D x = 0 ∧ deriv (cantorPatch D) x = 0 ∧
      ¬ ContinuousWithinAt (deriv (cantorPatch D)) (Icc 0 1) x := by
  have hd := (exercise_7_4_2_c D).2
  have hb (x : ℝ) : |deriv (cantorPatch D) x| ≤ 1 := by
    by_cases hp : x ∈ P
    · rw [(exercise_7_4_2_d D hs x hp).2.1, abs_zero]
      exact zero_le_one
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact (gapDerivative D ⟨hx, hp⟩).1
    rw [exteriorDerivative D hx, abs_zero]
    exact zero_le_one
  refine ⟨hd, hb, lipschitzWith_of_nnnorm_deriv_le hd ?_, ?_⟩
  · intro x
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one] using hb x
  · intro x hx
    exact ⟨((exercise_7_4_2_b D).1 x (Or.inl hx)).1, (exercise_7_4_2_d D hs x hx).2.1,
      (exercise_7_4_2_e D hP hs x hx).2⟩

abbrev PatchedCantorWavesHaveUniformDerivativeAndLipschitzBounds := @p606_l32

theorem p606_l33 {g : ℝ → ℝ} (hs : P ⊆ Icc a b) (hn : ¬ IsNullSet P)
    (hd : ∀ x ∈ P, ¬ ContinuousWithinAt (deriv g) (Icc a b) x) :
    ¬ RiemannIntegrable (deriv g) a b := by
  intro hi
  apply hn
  refine (p408_l15 P).mpr (measure_mono_null ?_ ((p408_l15 _).mp (p541_l09 hi)))
  exact fun x hx => ⟨hs hx, hd x hx⟩

abbrev NonNullDerivativeDiscontinuitiesPreventRiemannIntegrability := @p606_l33

theorem p607_l04 {g : ℝ → ℝ} (hab : a < b) (hi : ¬ RiemannIntegrable (deriv g) a b) :
    ¬ ∀ x ∈ Icc a b, OrientedRiemannIntegral (deriv g) a x (g x - g a) := by
  intro h
  have hb := h b (right_mem_Icc.mpr hab.le)
  rw [OrientedRiemannIntegral, p492_l15, if_pos hab] at hb
  exact hi ⟨_, hb⟩

abbrev NoRiemannFundamentalTheoremWithoutDerivativeIntegrability := @p607_l04

/-- Every open subinterval contains a nondegenerate closed interval of
integration, not just a point of continuity of the derivative. -/
theorem p606_l09 (D : CantorGapListing P) (hn : IsNowhereDense P)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Ioo a b ∧ RiemannIntegrable (deriv (cantorPatch D)) c d := by
  obtain ⟨u, v, huv, hsub, he⟩ := (definition_6_3 P).mp hn a b hab
  obtain ⟨c, huc, hcv⟩ := exists_between huv
  obtain ⟨d, hcd, hdv⟩ := exists_between hcv
  have hs : Icc c d ⊆ Ioo u v := Icc_subset_Ioo huc hdv
  refine ⟨c, d, hcd, hs.trans hsub, p533_l42 hcd ?_⟩
  intro x hx
  have hg : x ∈ Ioo (0 : ℝ) 1 \ P :=
    ⟨Ioo_subset_Ioo ha hb (hsub (hs hx)), fun hp =>
      disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr he) hp (hs hx)⟩
  exact (gapDerivative D hg).2.continuousWithinAt

abbrev EveryOpenSubintervalContainsAVolterraIntegrationInterval := @p606_l09

theorem p606_l04 :
    ∃ (P : Set ℝ) (g : ℝ → ℝ), IsRealCantorSet P ∧ P ⊆ Icc 0 1 ∧ volume.real P = 1 / 2 ∧
      Differentiable ℝ g ∧ (∀ x, |deriv g x| ≤ 1) ∧ LipschitzWith 1 g ∧
      (∀ x ∈ P, g x = 0 ∧ deriv g x = 0 ∧ ¬ ContinuousWithinAt (deriv g) (Icc 0 1) x) ∧
      ¬ RiemannIntegrable (deriv g) 0 1 ∧
      (¬ ∀ x ∈ Icc (0 : ℝ) 1, OrientedRiemannIntegral (deriv g) 0 x (g x - g 0)) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Ioo a b ∧ RiemannIntegrable (deriv g) c d := by
  obtain ⟨a, b, _, _, _, _, hp, hn, _, _, hv⟩ := p390_l09
  let P := Icc (0 : ℝ) 1 \ (⋃ n, Ioo (a n) (b n))
  have hs : P ⊆ Icc 0 1 := sdiff_subset
  have hP : IsRealCantorSet P := ⟨hp.1, isCompact_Icc.isBounded.subset hs, hp.2, hn⟩
  have hpos : ¬ IsNullSet P := by
    intro hz
    have h : volume.real P = 0 := by
      rw [Measure.real, (p408_l15 P).mp hz, ENNReal.toReal_zero]
    have : (0 : ℝ) = 1 / 2 := h.symm.trans hv
    norm_num at this
  obtain ⟨D⟩ := cantorGapListing_exists hP hs
  obtain ⟨hd, hb, hl, hbad⟩ := p606_l32 D hP hs
  have hi : ¬ RiemannIntegrable (deriv (cantorPatch D)) 0 1 :=
    p606_l33 hs hpos fun x hx => (hbad x hx).2.2
  exact ⟨P, cantorPatch D, hP, hs, hv, hd, hb, hl, hbad, hi, p607_l04 zero_lt_one hi,
    fun _ _ ha hab hb => p606_l09 D hn ha hab hb⟩

abbrev VolterraExampleOnAHalfMeasureCantorSet := p606_l04

theorem exercise_8_7_9_d :
    ∃ F : ℝ → ℝ, LipschitzWith 1 F ∧ Differentiable ℝ F ∧
      (∀ x, |deriv F x| ≤ 1) ∧ ¬ RiemannIntegrable (deriv F) 0 1 := by
  obtain ⟨_, g, _, _, _, hd, hb, hl, _, hi, _⟩ := p606_l04
  exact ⟨g, hl, hd, hb, hi⟩

abbrev LipschitzFunctionWithBoundedNonRiemannIntegrableDerivative := exercise_8_7_9_d

theorem note_237 :
    (∃ F : ℝ → ℝ, ¬ ContinuousWithinAt F (Icc 0 1) 0 ∧
      AEPrimitiveData (fun _ => 0) F 0 1 ∧ F 1 - F 0 ≠ 0) ∧
    (ContinuousOn CantorFunction (Icc 0 1) ∧
      ¬ ∃ K : ℝ≥0, LipschitzOnWith K CantorFunction (Icc 0 1)) ∧
    ∃ F : ℝ → ℝ, LipschitzWith 1 F ∧ Differentiable ℝ F ∧ (∀ x, |deriv F x| ≤ 1) ∧
      ¬ IsNullSet {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt (deriv F) (Icc 0 1) x} := by
  obtain ⟨F, hj, he, hf, _⟩ := exercise_8_7_9_a
  obtain ⟨hc, _, hC, _, hfail⟩ := exercise_8_7_9_b
  obtain ⟨g, hl, hd, hb, hi⟩ := exercise_8_7_9_d
  refine ⟨⟨F, hj, hf, by rw [he]; exact one_ne_zero⟩, ⟨hc, ?_⟩, g, hl, hd, hb, ?_⟩
  · rintro ⟨K, hK⟩
    exact hfail (exercise_8_7_9_c hC hK)
  · intro hn
    exact hi ((theorem_8_17 zero_lt_one).mpr ⟨⟨1, fun x _ => hb x⟩, hn⟩)

abbrev JumpStaircaseAndVolterraDistinguishTheFTCHypotheses := note_237

end Bruckner.ElementaryRealAnalysis.Chapter08
