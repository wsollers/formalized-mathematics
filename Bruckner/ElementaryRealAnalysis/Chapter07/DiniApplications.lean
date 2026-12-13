import Bruckner.ElementaryRealAnalysis.Chapter06.NullCovers
import Bruckner.ElementaryRealAnalysis.Chapter07.DenjoySaks
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivedNumbersExamples
import Mathlib.Analysis.Convex.Measure

/-! Exercise 7.13.11(a–d), PDF 495–496. The examples are pointwise;
only the conclusions about exceptional sets use Denjoy–Young–Saks. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter MeasureTheory Set
open scoped Real Topology

private theorem rootSineRight :
    let f := fun x : ℝ => Real.sqrt |x| * Real.sin (1 / x)
    UpperRightDini f 0 = ⊤ ∧ LowerRightDini f 0 = ⊥ := by
  intro f
  have phase (θ : ℝ) : ∃ᶠ y in 𝓝[>] (0 : ℝ), Real.sin (1 / y) = Real.sin θ := by
    have hn : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => θ + n * (2 * π)) atTop atTop :=
      tendsto_atTop_add_const_left _ θ (hn.atTop_mul_const (mul_pos zero_lt_two Real.pi_pos))
    apply (tendsto_inv_atTop_nhdsGT_zero.comp ht).frequently
    exact Frequently.of_forall fun n => by
      simp only [Function.comp_apply, one_div, inv_inv, Real.sin_add_nat_mul_two_pi]
  have hp : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  have htop : MapClusterPt ⊤ (𝓝[>] (0 : ℝ)) (fun y => (slope f 0 y : EReal)) := by
    refine Chapter05.LimitExtremes.cluster_of_frequent_equality DerivedNumbers.sqrt_right ?_
    apply ((phase (π / 2)).and_eventually hp).mono
    intro y hy
    simp only [slope_def_field, f, abs_of_pos hy.2, hy.1, Real.sin_pi_div_two, mul_one,
      abs_zero, Real.sqrt_zero, zero_mul, sub_zero]
  have hn : Tendsto (fun y => (↑(-slope Real.sqrt 0 y) : EReal)) (𝓝[>] 0) (𝓝 ⊥) :=
    EReal.tendsto_coe_nhds_bot_iff.mpr
      (tendsto_neg_atTop_atBot.comp (EReal.tendsto_coe_nhds_top_iff.mp DerivedNumbers.sqrt_right))
  have hbot : MapClusterPt ⊥ (𝓝[>] (0 : ℝ)) (fun y => (slope f 0 y : EReal)) := by
    refine Chapter05.LimitExtremes.cluster_of_frequent_equality hn ?_
    apply ((phase (-(π / 2))).and_eventually hp).mono
    intro y hy
    simp only [slope_def_field, f, abs_of_pos hy.2, hy.1, Real.sin_neg, Real.sin_pi_div_two,
      mul_neg, mul_one, abs_zero, Real.sqrt_zero, zero_mul, sub_zero, neg_div]
  exact ⟨top_le_iff.mp htop.le_limsup, le_bot_iff.mp hbot.liminf_le⟩

private theorem clipSlopeLimits {L : Filter ℝ} [L.NeBot] {q u : ℝ → EReal}
    (hq : limsup q L = ⊤ ∧ liminf q L = ⊥) {p : EReal → EReal}
    (hm : Monotone p) (hc : Continuous p) (he : u =ᶠ[L] p ∘ q) :
    limsup u L = p ⊤ ∧ liminf u L = p ⊥ := by
  rw [limsup_congr he, liminf_congr he,
    ← hm.map_limsup_of_continuousAt (F := L) q hc.continuousAt,
    ← hm.map_liminf_of_continuousAt (F := L) q hc.continuousAt, hq.1, hq.2]
  exact ⟨rfl, rfl⟩

/-- Draw the wave between the two square-root envelopes. Flatten the positive
lobes onto the axis for A₂, the negative lobes for A₃, and neither for A₄.
On the left, division by a negative abscissa reverses each clipping operation. -/
theorem exercise_7_13_11_a :
    let f := fun x : ℝ => Real.sqrt |x| * Real.sin (1 / x)
    let g := fun x => min (f x) 0
    let h := fun x => max (f x) 0
    f 0 = 0 ∧ Continuous f ∧
      (UpperRightDini g 0 = 0 ∧ LowerLeftDini g 0 = 0 ∧
        UpperLeftDini g 0 = ⊤ ∧ LowerRightDini g 0 = ⊥) ∧
      (UpperLeftDini h 0 = 0 ∧ LowerRightDini h 0 = 0 ∧
        UpperRightDini h 0 = ⊤ ∧ LowerLeftDini h 0 = ⊥) ∧
      (UpperLeftDini f 0 = ⊤ ∧ UpperRightDini f 0 = ⊤ ∧
        LowerLeftDini f 0 = ⊥ ∧ LowerRightDini f 0 = ⊥) ∧
      {d | IsDerivedNumber f 0 d} = univ := by
  intro f g h
  have hf₀ : f 0 = 0 := by simp [f]
  have hf : Continuous f := by
    have hs : Continuous (fun x : ℝ => Real.sqrt |x|) := continuous_id.abs.sqrt
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine Chapter05.exercise_5_4_25 (f := fun y => Real.sqrt |y|)
        (g := fun y => Real.sin (1 / y)) (by simp) hs.continuousAt ?_
      exact ⟨univ, univ_mem, 1, fun _ _ => Real.abs_sin_le_one _⟩
    · have hi : ContinuousAt (fun y : ℝ => 1 / y) x := continuousAt_const.div continuousAt_id hx
      exact hs.continuousAt.mul (Real.continuous_sin.continuousAt.comp' hi)
  let q := fun y => (slope f 0 y : EReal)
  have hr : limsup q (𝓝[>] 0) = ⊤ ∧ liminf q (𝓝[>] 0) = ⊥ := rootSineRight
  have hl : limsup q (𝓝[<] 0) = ⊤ ∧ liminf q (𝓝[<] 0) = ⊥ := by
    have hodd (y : ℝ) : f (-y) = -f y := by
      simp only [f, abs_neg, div_neg, Real.sin_neg, mul_neg]
    have he : q = q ∘ (fun y : ℝ => -y) := by
      funext y
      simp only [Function.comp_apply, q, slope_def_field, hf₀, sub_zero, hodd, neg_div_neg_eq]
    have hm : map (fun y : ℝ => -y) (𝓝[<] 0) = 𝓝[>] 0 := by
      have hn : map (fun y : ℝ => -y) (𝓝[<] 0) = 𝓝[>] (-(0 : ℝ)) := Filter.neg_nhdsLT
      rwa [neg_zero] at hn
    rw [he, limsup_comp, liminf_comp, hm]
    exact hr
  have hmin : Monotone (fun d : EReal => min d 0) := fun _ _ h => min_le_min h le_rfl
  have hmax : Monotone (fun d : EReal => max d 0) := fun _ _ h => max_le_max h le_rfl
  have gr : UpperRightDini g 0 = 0 ∧ LowerRightDini g 0 = ⊥ := by
    have he : (fun y => (slope g 0 y : EReal)) =ᶠ[𝓝[>] 0] (fun d => min d 0) ∘ q := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply, q, slope_def_field, g, hf₀, min_self, sub_zero,
        ← min_div_div_right (mem_Ioi.mp hy).le, zero_div, EReal.coe_strictMono.monotone.map_min,
        EReal.coe_zero]
    simpa only [min_top_left, min_bot_left] using
      clipSlopeLimits hr hmin (continuous_id.min continuous_const) he
  have gl : UpperLeftDini g 0 = ⊤ ∧ LowerLeftDini g 0 = 0 := by
    have he : (fun y => (slope g 0 y : EReal)) =ᶠ[𝓝[<] 0] (fun d => max d 0) ∘ q := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply, q, slope_def_field, g, hf₀, min_self, sub_zero,
        ← max_div_div_right_of_nonpos (mem_Iio.mp hy).le, zero_div,
        EReal.coe_strictMono.monotone.map_max, EReal.coe_zero]
    simpa only [max_top_left, max_bot_left] using
      clipSlopeLimits hl hmax (continuous_id.max continuous_const) he
  have hr' : UpperRightDini h 0 = ⊤ ∧ LowerRightDini h 0 = 0 := by
    have he : (fun y => (slope h 0 y : EReal)) =ᶠ[𝓝[>] 0] (fun d => max d 0) ∘ q := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply, q, slope_def_field, h, hf₀, max_self, sub_zero,
        ← max_div_div_right (mem_Ioi.mp hy).le, zero_div, EReal.coe_strictMono.monotone.map_max,
        EReal.coe_zero]
    simpa only [max_top_left, max_bot_left] using
      clipSlopeLimits hr hmax (continuous_id.max continuous_const) he
  have hl' : UpperLeftDini h 0 = 0 ∧ LowerLeftDini h 0 = ⊥ := by
    have he : (fun y => (slope h 0 y : EReal)) =ᶠ[𝓝[<] 0] (fun d => min d 0) ∘ q := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply, q, slope_def_field, h, hf₀, max_self, sub_zero,
        ← min_div_div_right_of_nonpos (mem_Iio.mp hy).le, zero_div,
        EReal.coe_strictMono.monotone.map_min, EReal.coe_zero]
    simpa only [min_top_left, min_bot_left] using
      clipSlopeLimits hl hmin (continuous_id.min continuous_const) he
  refine ⟨hf₀, hf, ⟨gr.1, gl.2, gl.1, gr.2⟩, ⟨hl'.1, hr'.2, hr'.1, hl'.2⟩,
    ⟨hl.1, hr.1, hl.2, hr.2⟩, ?_⟩
  rw [exercise_7_8_3_c hf]
  change Icc (liminf q (𝓝[>] 0)) (limsup q (𝓝[>] 0)) ∪
    Icc (liminf q (𝓝[<] 0)) (limsup q (𝓝[<] 0)) = univ
  rw [hr.1, hr.2, hl.1, hl.2, Icc_bot_top, union_self]

abbrev ClippedSquareRootSineAndTheThreeExceptionalSlopePatterns := exercise_7_13_11_a

private theorem lowerDiniAlternative (f : ℝ → ℝ) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x ∨ LowerRightDini f x = ⊥ ∨ LowerLeftDini f x = ⊥ := by
  filter_upwards [p495_l28 f] with x hx
  unfold DenjoyCases at hx
  rcases hx with hd | ⟨_, _, _, _, hr⟩ | ⟨_, _, _, _, hl⟩ | ⟨_, _, _, hr⟩
  · exact Or.inl hd
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hl)
  · exact Or.inr (Or.inl hr)

private theorem aeInteriorOfInterval {I : Set ℝ} (hI : I.OrdConnected) :
    ∀ᵐ x ∂volume, x ∈ I → x ∈ interior I := by
  have hc : Convex ℝ I := hI.convex
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hc.addHaar_frontier volume)] with x hx
  intro hxI
  by_contra hn
  exact hx ⟨subset_closure hxI, hn⟩

theorem exercise_7_13_11_b {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : StrictMonoOn f I) :
    Chapter06.IsNullSet {x ∈ I | ¬ DifferentiableAt ℝ f x} := by
  rw [Chapter06.p408_l15, measure_eq_zero_iff_ae_notMem]
  filter_upwards [lowerDiniAlternative f, aeInteriorOfInterval hI] with x hx hi
  rintro ⟨hxI, hn⟩
  have hs : ∀ᶠ y in 𝓝 x, 0 ≤ (slope f x y : EReal) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hi hxI)] with y hy
    exact EReal.coe_nonneg.mpr (hf.monotoneOn.slope_nonneg hxI hy)
  rcases hx with hd | hr | hl
  · exact hn hd
  · have hb : 0 ≤ LowerRightDini f x :=
      le_liminf_of_le (h := hs.filter_mono nhdsWithin_le_nhds)
    exact (EReal.bot_lt_zero.trans_le hb).ne' hr
  · have hb : 0 ≤ LowerLeftDini f x :=
      le_liminf_of_le (h := hs.filter_mono nhdsWithin_le_nhds)
    exact (EReal.bot_lt_zero.trans_le hb).ne' hl

abbrev IncreasingFunctionHasFiniteDerivativeOffANullSet := @exercise_7_13_11_b

theorem exercise_7_13_11_c (f : ℝ → ℝ) {I N : Set ℝ} (hN : Chapter06.IsNullSet N)
    (hfin : ∀ x ∈ I \ N, ∀ d : EReal, IsDerivedNumber f x d → ∃ r : ℝ, d = (r : EReal)) :
    Chapter06.IsNullSet {x ∈ I | ¬ DifferentiableAt ℝ f x} := by
  rw [Chapter06.p408_l15, measure_eq_zero_iff_ae_notMem] at hN ⊢
  filter_upwards [lowerDiniAlternative f, hN] with x hx hxN
  rintro ⟨hxI, hn⟩
  have hb (d : EReal) (hd : IsDerivedNumber f x d) : d ≠ ⊥ := by
    obtain ⟨r, rfl⟩ := hfin x ⟨hxI, hxN⟩ d hd
    exact EReal.coe_ne_bot r
  obtain ⟨hr, _, hl, _⟩ := exercise_7_8_3_extremes f x
  exact hx.elim hn (fun h => h.elim (hb _ hr) (hb _ hl))

abbrev AlmostEverywhereFiniteDerivedNumbersImplyDifferentiabilityAlmostEverywhere :=
  @exercise_7_13_11_c

theorem exercise_7_13_11_d (f : ℝ → ℝ) {I : Set ℝ} (hI : I.OrdConnected) :
    Chapter06.IsNullSet {x | HasExtendedDerivativeWithin f ⊤ I x} := by
  rw [Chapter06.p408_l15, measure_eq_zero_iff_ae_notMem]
  filter_upwards [lowerDiniAlternative f, aeInteriorOfInterval hI] with x hx hi
  intro hd
  change HasExtendedDerivativeWithin f ⊤ I x at hd
  obtain ⟨hR, hr, _, hl⟩ := (exercise_7_8_2_value (hi hd.1) f ⊤).mp hd
  rcases hx with h | h | h
  · have he := ((exercise_7_8_2_finite f x (deriv f x)).mp h.hasDerivAt).1
    exact EReal.coe_ne_top _ (he.symm.trans hR)
  · exact bot_ne_top (h.symm.trans hr)
  · exact bot_ne_top (h.symm.trans hl)

abbrev PositiveInfiniteDerivativeOccursOnlyOnANullSet := @exercise_7_13_11_d

end Bruckner.ElementaryRealAnalysis.Chapter07
