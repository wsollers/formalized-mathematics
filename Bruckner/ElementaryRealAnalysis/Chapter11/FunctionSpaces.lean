import Bruckner.ElementaryRealAnalysis.Chapter05.DigitIVP
import Bruckner.ElementaryRealAnalysis.Chapter10.FourierOrthogonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith

/-! §11.1. The vector operations are pointwise. For the intermediate
value property, transport the two endpoints witnessing failure of
addition in Chapter 5 to the endpoints of any nontrivial interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Real Chapter05 Chapter08

theorem exercise_11_1_4 (a b : ℝ) :
    Nonempty (Module ℝ C(Icc a b, ℝ)) ∧
    ∀ (f g : C(Icc a b, ℝ)) (r : ℝ) (t : Icc a b),
      (f + g) t = f t + g t ∧ (r • f) t = r * f t :=
  ⟨⟨inferInstance⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

abbrev ContinuousFunctionsFormAPointwiseVectorSpace := exercise_11_1_4

theorem note_262 :
    ∃ (f g : ℝ → ℝ) (u v d : ℝ), u < v ∧
      IntermediateValueOn f (Icc u v) ∧ IntermediateValueOn g (Icc u v) ∧
      d ∈ uIoo (f u + g u) (f v + g v) ∧
      ∀ x ∈ Ioo u v, f x + g x ≠ d := by
  obtain ⟨hf, hg, h⟩ := Chapter05.exercise_5_4_6_f
  unfold IntermediateValueOn definition_5_27 at h
  push Not at h
  obtain ⟨u, hu, v, hv, huv, d, hd, hmiss⟩ := h
  have sub : Icc u v ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hx => ⟨hu.1.trans_le hx.1, hx.2.trans_lt hv.2⟩
  exact ⟨fun x => -ModifiedDigitMean x, id, u, v, d, huv, fun x hx y hy => hf x (sub hx) y (sub hy),
    fun x hx y hy => hg x (sub hx) y (sub hy), hd, hmiss⟩

abbrev RestrictTheDigitMeanCounterexampleToItsWitnessInterval := note_262

private theorem pullbackIVP {u v a b : ℝ} {f s : ℝ → ℝ}
    (hf : IntermediateValueOn f (Icc u v)) (hs : StrictMono s)
    (hc : Continuous s) (ha : s a = u) (hb : s b = v) :
    IntermediateValueOn (f ∘ s) (Icc a b) := by
  have hm (x : ℝ) (hx : x ∈ Icc a b) : s x ∈ Icc u v :=
    ⟨ha ▸ hs.monotone hx.1, hb ▸ hs.monotone hx.2⟩
  intro x hx y hy hxy d hd
  obtain ⟨t, ht, hft⟩ := hf _ (hm x hx) _ (hm y hy) (hs hxy) d hd
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hxy.le hc.continuousOn (Ioo_subset_Icc_self ht)
  exact ⟨z, ⟨hs.lt_iff_lt.mp (ht.1.trans_eq hz.symm), hs.lt_iff_lt.mp (hz.trans_lt ht.2)⟩,
    by rw [Function.comp_apply, hz, hft]⟩

theorem exercise_11_1_5 {a b : ℝ} (hab : a < b) :
    ∃ f g : ℝ → ℝ, IntermediateValueOn f (Icc a b) ∧ IntermediateValueOn g (Icc a b) ∧
      ¬ IntermediateValueOn (f + g) (Icc a b) := by
  obtain ⟨f, g, u, v, d, huv, hf, hg, hd, hmiss⟩ := note_262
  let s (x : ℝ) := u + (v - u) / (b - a) * (x - a)
  have hs : StrictMono s := by
    intro x y h
    unfold s
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (sub_lt_sub_right h a)
      (div_pos (sub_pos.mpr huv) (sub_pos.mpr hab)))
  have hc : Continuous s := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have ha : s a = u := by simp [s]
  have hb : s b = v := by
    unfold s
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
  refine ⟨f ∘ s, g ∘ s, pullbackIVP hf hs hc ha hb, pullbackIVP hg hs hc ha hb, fun h => ?_⟩
  obtain ⟨x, hx, he⟩ := h a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) hab d
    (by simpa only [Pi.add_apply, Function.comp_apply, ha, hb] using hd)
  exact hmiss (s x) ⟨ha ▸ hs hx.1, hb ▸ hs hx.2⟩ he

abbrev IntermediateValueFunctionsAreNotClosedUnderAddition := @exercise_11_1_5

theorem exercise_11_1_5_degenerate {a b : ℝ} (hab : b ≤ a) (f : ℝ → ℝ) :
    IntermediateValueOn f (Icc a b) :=
  fun _ hx _ hy h => (h.not_ge (hy.2.trans (hab.trans hx.1))).elim

abbrev EveryFunctionHasIntermediateValuesOnADegenerateInterval := @exercise_11_1_5_degenerate

abbrev p668_l30 (f g : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..2 * π, f t * g t

abbrev IntegralPairing := p668_l30

theorem exercise_11_1_6_a {f g h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (2 * π))) (hg : ContinuousOn g (Icc 0 (2 * π)))
    (hh : ContinuousOn h (Icc 0 (2 * π))) (r : ℝ) :
    HasRiemannIntegral (fun t => f t * g t) 0 (2 * π) (IntegralPairing f g) ∧
    IntegralPairing f g = IntegralPairing g f ∧
    IntegralPairing f (g + h) = IntegralPairing f g + IntegralPairing f h ∧
    IntegralPairing (r • f) g = r * IntegralPairing f g := by
  have hp : 0 < 2 * π := by positivity
  have hfg := (riemannIntegral_iff (p533_l42 hp (hf.mul hg))).mpr rfl
  have hfh := (riemannIntegral_iff (p533_l42 hp (hf.mul hh))).mpr rfl
  refine ⟨hfg, ?_, ?_, ?_⟩
  · exact intervalIntegral.integral_congr fun t _ => mul_comm (f t) (g t)
  · simp only [IntegralPairing, p668_l30, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add (theorem_8_17_value hfg).1 (theorem_8_17_value hfh).1
  · simp only [IntegralPairing, p668_l30, Pi.smul_apply, smul_eq_mul, mul_assoc,
      intervalIntegral.integral_const_mul]

abbrev IntegralPairingIsSymmetricAndBilinear := @exercise_11_1_6_a

theorem note_263 {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (hg : Function.Periodic g (2 * π))
    (hz : HasRiemannIntegral (fun t => f t * g t) (-π) π 0) :
    IntegralPairing f g = 0 := by
  have hp : Function.Periodic (fun t => f t * g t) (2 * π) := hf.mul hg
  have hi := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hi
  exact hi.trans (theorem_8_17_value hz).2.symm

abbrev MoveOrthogonalityToThePositivePeriod := @note_263

abbrev p669_l05 : Set (ℝ → ℝ) :=
  {f | ∃ n : ℕ, 0 < n ∧ (f = (fun t => sin (n * t)) ∨ f = (fun t => cos (n * t)))}

abbrev PositiveTrigonometricModes := p669_l05

theorem exercise_11_1_6_b {f g : ℝ → ℝ} (hf : f ∈ PositiveTrigonometricModes)
    (hg : g ∈ PositiveTrigonometricModes) (hne : f ≠ g) :
    Continuous f ∧ Continuous g ∧ IntegralPairing f g = 0 := by
  have hm {v : ℝ → ℝ} (hv : v ∈ PositiveTrigonometricModes) :
      Continuous v ∧ Function.Periodic v (2 * π) := by
    obtain ⟨n, _, rfl | rfl⟩ := hv
    · refine ⟨Real.continuous_sin.comp (continuous_const.mul continuous_id), fun t => ?_⟩
      dsimp only
      rw [mul_add, sin_add_nat_mul_two_pi]
    · refine ⟨Real.continuous_cos.comp (continuous_const.mul continuous_id), fun t => ?_⟩
      dsimp only
      rw [mul_add, cos_add_nat_mul_two_pi]
  refine ⟨(hm hf).1, (hm hg).1, note_263 (hm hf).2 (hm hg).2 ?_⟩
  obtain ⟨n, hn, rfl | rfl⟩ := hf <;> obtain ⟨m, hm', rfl | rfl⟩ := hg
  · have h : n ≠ m := fun he => hne (by rw [he])
    simpa only [Int.cast_natCast] using (Chapter10.exercise_10_8_3_corrected
      (k := n) (j := m) (by omega) (by omega) 0).1
  · simpa only [Int.cast_natCast, mul_comm] using Chapter10.exercise_10_8_3_mixed m n
  · simpa only [Int.cast_natCast] using Chapter10.exercise_10_8_3_mixed n m
  · have h : n ≠ m := fun he => hne (by rw [he])
    simpa only [Int.cast_natCast] using (Chapter10.exercise_10_8_3_corrected
      (k := n) (j := m) (by omega) (by omega) 0).2.2

abbrev DistinctPositiveTrigonometricModesAreOrthogonal := @exercise_11_1_6_b

end Bruckner.ElementaryRealAnalysis.Chapter11
