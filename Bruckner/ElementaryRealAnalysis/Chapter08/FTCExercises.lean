import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties

/-! §8.7, Exercises 1–3(a), 7–8 and Note 236. The integral witnesses
refer to ordinary tagged sums, including when the change of variable
reverses the limits or brings them together. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open MeasureTheory Set

variable {a b : ℝ} {f g φ φ' f' g' : ℝ → ℝ}

private theorem riemannIntervalData (hf : RiemannIntegrable f a b) :
    a < b ∧ IntervalIntegrable f volume a b := by
  obtain ⟨_, hI⟩ := hf
  exact ⟨hI.1, (theorem_8_17_value hI).1⟩

theorem FTCExercises.orientedValue
    (hf : a < b → RiemannIntegrable f a b) (hr : b < a → RiemannIntegrable f b a) :
    IntervalIntegrable f volume a b ∧ OrientedRiemannIntegral f a b (∫ x in a..b, f x) := by
  unfold OrientedRiemannIntegral p492_l15
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h]
    have hi : HasRiemannIntegral f a b (∫ x in a..b, f x) := (riemannIntegral_iff (hf h)).mpr rfl
    exact ⟨(theorem_8_17_value hi).1, hi⟩
  · subst b
    simp
  · rw [if_neg h.not_gt, if_pos h]
    have hi : HasRiemannIntegral f b a (-(∫ x in a..b, f x)) :=
      (riemannIntegral_iff (hr h)).mpr (intervalIntegral.integral_symm a b).symm
    exact ⟨(theorem_8_17_value hi).1.symm, hi⟩

theorem note_236 (dφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : RiemannIntegrable φ' a b) (hf : ∀ t ∈ Icc a b, ContinuousAt f (φ t)) :
    ContinuousOn f (φ '' Icc a b) ∧
      RiemannIntegrable (fun t => f (φ t) * φ' t) a b ∧
      OrientedRiemannIntegral f (φ a) (φ b) (∫ x in φ a..φ b, f x) := by
  have hab := (riemannIntervalData hφ').1
  have hc : ContinuousOn φ (Icc a b) := fun t ht => (dφ t ht).continuousWithinAt
  have hi : ContinuousOn f (φ '' Icc a b) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hf t ht).continuousWithinAt
  refine ⟨hi, exercise_8_6_2 (p533_l42 hab (hi.comp' hc (mapsTo_image φ _))) hφ', ?_⟩
  exact (FTCExercises.orientedValue
    (fun h => p533_l42 h (hi.mono (intermediate_value_Icc hab.le hc)))
    (fun h => p533_l42 h (hi.mono (intermediate_value_Icc' hab.le hc)))).2

abbrev SubstitutionHypothesesGiveBothRiemannIntegrals := @note_236

theorem exercise_8_7_1 (dφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : RiemannIntegrable φ' a b) (hf : ∀ t ∈ Icc a b, ContinuousAt f (φ t)) :
    ∃ I, HasRiemannIntegral (fun t => f (φ t) * φ' t) a b I ∧
      OrientedRiemannIntegral f (φ a) (φ b) I := by
  obtain ⟨hi, hp, hv⟩ := note_236 dφ hφ' hf
  have hab := (riemannIntervalData hφ').1
  have hc : ContinuousOn φ (Icc a b) := fun t ht => (dφ t ht).continuousWithinAt
  have hd : ∀ t ∈ Ioo a b, HasDerivWithinAt φ (φ' t) (Ioi t) t := fun t ht =>
    ((dφ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  refine ⟨_, (riemannIntegral_iff hp).mpr ?_, hv⟩
  symm
  apply intervalIntegral.integral_comp_mul_deriv''' (a := a) (b := b) (f := φ) (f' := φ') (g := f)
  · rwa [uIcc_of_le hab.le]
  · rwa [min_eq_left hab.le, max_eq_right hab.le]
  · rw [min_eq_left hab.le, max_eq_right hab.le]
    exact hi.mono (image_mono Ioo_subset_Icc_self)
  · rw [uIcc_of_le hab.le]
    exact hi.integrableOn_compact (isCompact_Icc.image_of_continuousOn hc)
  · rw [uIcc_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
      (riemannIntervalData hp).2

abbrev RiemannSubstitutionWithoutMonotonicity := @exercise_8_7_1

-- Only interior derivatives are needed; continuity at the two endpoints
-- must then be supplied separately.
theorem exercise_8_7_8 (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (dg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hf' : RiemannIntegrable f' a b) (hg' : RiemannIntegrable g' a b) :
    ∃ J, HasRiemannIntegral (fun t => f' t * g t) a b J ∧
      HasRiemannIntegral (fun t => f t * g' t) a b (f b * g b - f a * g a - J) := by
  have hab := (riemannIntervalData hf').1
  have hp := exercise_8_6_2 hf' (p533_l42 hab hg)
  have hq := exercise_8_6_2 (p533_l42 hab hf) hg'
  refine ⟨∫ t in a..b, f' t * g t, (riemannIntegral_iff hp).mpr rfl,
    (riemannIntegral_iff hq).mpr ?_⟩
  symm
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := f) (v := g) (u' := f') (v' := g')
    (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le])
    (by rwa [min_eq_left hab.le, max_eq_right hab.le])
    (by rwa [min_eq_left hab.le, max_eq_right hab.le])
    (riemannIntervalData hf').2 (riemannIntervalData hg').2

abbrev IntegrationByPartsWithRiemannIntegrableInteriorDerivatives := @exercise_8_7_8

theorem exercise_8_7_2 (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (dg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hf' : RiemannIntegrable f' a b) (hg' : RiemannIntegrable g' a b) :
    ∃ J, HasRiemannIntegral (fun t => f' t * g t) a b J ∧
      HasRiemannIntegral (fun t => f t * g' t) a b (f b * g b - f a * g a - J) :=
  exercise_8_7_8 (fun t ht => (df t ht).continuousWithinAt)
    (fun t ht => (dg t ht).continuousWithinAt)
    (fun t ht => (df t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => (dg t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hf' hg'

abbrev SufficientConditionsForRiemannIntegrationByParts := @exercise_8_7_2

theorem exercise_8_7_3_a (hf : RiemannIntegrable f a b) :
    let F := IndefiniteIntegral f a
    (∀ x ∈ Icc a b, OrientedRiemannIntegral f a x (F x)) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F y - F x| ≤ M * |y - x| := by
  intro F
  have hab := (riemannIntervalData hf).1
  obtain ⟨K, hK⟩ := ((theorem_8_17 hab).mp hf).1
  have hprefix (x : ℝ) (hx : x ∈ Icc a b) :
      IntervalIntegrable f volume a x ∧ OrientedRiemannIntegral f a x (F x) := by
    exact FTCExercises.orientedValue (fun h => ⟨_, (p547_l48 hf).2 x ⟨h, hx.2⟩⟩)
      (fun h => (hx.1.not_gt h).elim)
  refine ⟨fun x hx => (hprefix x hx).2, max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx y hy
  dsimp only [F, IndefiniteIntegral, p521_l44]
  rw [intervalIntegral.integral_interval_sub_left (hprefix y hy).1 (hprefix x hx).1,
    ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact (hK t (uIcc_subset_Icc hx hy (uIoc_subset_uIcc ht))).trans (le_max_right _ _)

abbrev IndefiniteRiemannIntegralIsLipschitz := @exercise_8_7_3_a

theorem exercise_8_7_7 (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b) :
    ∃ P Q R, HasRiemannIntegral (fun x => f x * g x) a b P ∧
      HasRiemannIntegral (fun x => f x ^ 2) a b Q ∧
      HasRiemannIntegral (fun x => g x ^ 2) a b R ∧ P ^ 2 ≤ Q * R := by
  obtain ⟨P, hp⟩ := exercise_8_6_2 hf hg
  have hfSq : RiemannIntegrable (fun x => f x ^ 2) a b := by
    simpa only [sq] using exercise_8_6_2 hf hf
  have hgSq : RiemannIntegrable (fun x => g x ^ 2) a b := by
    simpa only [sq] using exercise_8_6_2 hg hg
  obtain ⟨Q, hq⟩ := hfSq
  obtain ⟨R, hr⟩ := hgSq
  refine ⟨P, Q, R, hp, hq, hr, le_of_tendsto_of_tendsto' ((equalRightEndpointSums hp).pow 2)
    ((equalRightEndpointSums hq).mul (equalRightEndpointSums hr)) ?_⟩
  intro n
  let x (k : ℕ) := a + (k : ℝ) / n * (b - a)
  rw [mul_pow, mul_mul_mul_comm ((b - a) / n) _ ((b - a) / n), ← sq ((b - a) / n)]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n) (f ∘ x) (g ∘ x)) (sq_nonneg _)

abbrev CauchySchwarzForOrdinaryRiemannIntegrals := @exercise_8_7_7

end Bruckner.ElementaryRealAnalysis.Chapter08
