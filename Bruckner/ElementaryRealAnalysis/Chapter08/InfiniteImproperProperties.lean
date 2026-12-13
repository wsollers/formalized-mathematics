import Bruckner.ElementaryRealAnalysis.Chapter08.InfiniteImproper
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Order.IntermediateValue

/-! Exercise 8.5.13. Properties 8.4–8.9 on a ray, and the corresponding
extensions of the exercises in §8.3. Boundary terms are limits, not values
at an extra point of the domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {f g F G : ℝ → ℝ} {a b I J K L : ℝ}

theorem exercise_8_5_13 (hf : ContinuousOn f (Ici a)) (hab : a ≤ b) :
    HasCauchyTailIntegral f b J ↔
      HasCauchyTailIntegral f a ((∫ x in a..b, f x) + J) := by
  constructor
  · intro h
    refine ⟨hf, (h.2.const_add (∫ x in a..b, f x)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop b] with t ht
    exact intervalIntegral.integral_add_adjacent_intervals
      (Tail.compact hf le_rfl hab) (Tail.compact hf hab ht)
  · intro h
    have hh := h.2.sub_const (∫ x in a..b, f x)
    rw [add_sub_cancel_left] at hh
    refine ⟨hf.mono (Ici_subset_Ici.mpr hab), hh.congr' ?_⟩
    filter_upwards [eventually_ge_atTop b] with t ht
    exact Tail.prefixDifference hf hab ht

abbrev InfiniteIntervalAdditivity := @exercise_8_5_13

namespace Tail

lemma scale (hi : HasCauchyTailIntegral f a I) (k : ℝ) :
    HasCauchyTailIntegral (fun x => k * f x) a (k * I) := by
  refine ⟨continuousOn_const.mul hi.1, (hi.2.const_mul k).congr ?_⟩
  intro t
  rw [intervalIntegral.integral_const_mul]

lemma add (hi : HasCauchyTailIntegral f a I) (hj : HasCauchyTailIntegral g a J) :
    HasCauchyTailIntegral (fun x => f x + g x) a (I + J) := by
  refine ⟨hi.1.add hj.1, (hi.2.add hj.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  exact (intervalIntegral.integral_add (compact hi.1 le_rfl ht) (compact hj.1 le_rfl ht)).symm

lemma sub (hi : HasCauchyTailIntegral f a I) (hj : HasCauchyTailIntegral g a J) :
    HasCauchyTailIntegral (fun x => f x - g x) a (I - J) := by
  refine ⟨hi.1.sub hj.1, (hi.2.sub hj.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  exact (intervalIntegral.integral_sub (compact hi.1 le_rfl ht) (compact hj.1 le_rfl ht)).symm

lemma nonneg (hi : HasCauchyTailIntegral f a I) (hp : ∀ x ∈ Ici a, 0 ≤ f x) : 0 ≤ I := by
  apply ge_of_tendsto hi.2
  filter_upwards [eventually_ge_atTop a] with t ht
  exact intervalIntegral.integral_nonneg ht (fun x hx => hp x hx.1)

lemma pos (hi : HasCauchyTailIntegral f a I) (hp : ∀ x ∈ Ioi a, 0 ≤ f x)
    (hb : a ≤ b) (h : 0 < f b) : 0 < I := by
  obtain ⟨c, hc⟩ := exists_gt b
  have hac := hb.trans_lt hc
  refine (intervalIntegral.integral_pos hac (hi.1.mono Icc_subset_Ici_self)
    (fun x hx => hp x hx.1) ⟨b, ⟨hb, hc.le⟩, h⟩).trans_le ?_
  apply ge_of_tendsto hi.2
  filter_upwards [eventually_ge_atTop c] with t ht
  rw [← sub_nonneg, prefixDifference hi.1 hac.le ht]
  exact intervalIntegral.integral_nonneg ht (fun x hx => hp x (hac.trans_le hx.1))

end Tail

theorem exercise_8_5_13_linear (hi : HasCauchyTailIntegral f a I)
    (hj : HasCauchyTailIntegral g a J) (α β : ℝ) :
    HasCauchyTailIntegral (fun x => α * f x + β * g x) a (α * I + β * J) :=
  Tail.add (Tail.scale hi α) (Tail.scale hj β)

abbrev InfiniteIntervalLinearity := @exercise_8_5_13_linear

theorem exercise_8_5_13_mono (hi : HasCauchyTailIntegral f a I)
    (hj : HasCauchyTailIntegral g a J) (h : ∀ x ∈ Ici a, f x ≤ g x) : I ≤ J :=
  sub_nonneg.mp (Tail.nonneg (Tail.sub hj hi) (fun x hx => sub_nonneg.mpr (h x hx)))

abbrev InfiniteIntervalOrder := @exercise_8_5_13_mono

theorem exercise_8_5_13_absolute (hi : HasCauchyTailIntegral f a I)
    (hj : HasCauchyTailIntegral (fun x => |f x|) a J) : |I| ≤ J := by
  apply le_of_tendsto_of_tendsto hi.2.abs hj.2
  filter_upwards [eventually_ge_atTop a] with t ht
  exact intervalIntegral.abs_integral_le_integral_abs ht

abbrev InfiniteIntervalAbsoluteBound := @exercise_8_5_13_absolute

theorem exercise_8_5_13_primitive (hf : ContinuousOn f (Ici a)) (hb : a ≤ b) :
    HasDerivWithinAt (fun t => ∫ x in a..t, f x) (f b) (Ici a) b := by
  let g := fun x => f (max a x)
  have hg : Continuous g :=
    hf.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left a x)
  have hd := (hg.integral_hasStrictDerivAt a b).hasDerivAt
  rw [show g b = f b by simp [g, max_eq_right hb]] at hd
  refine hd.hasDerivWithinAt.congr_of_mem ?_ hb
  intro t ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro x hx
  simp only [g, max_eq_right hx.1]

abbrev DifferentiateFinitePrefixesOnARay := @exercise_8_5_13_primitive

theorem exercise_8_5_13_ftc (hf : ContinuousOn f (Ici a))
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt F (f x) (Ici a) x) :
    HasCauchyTailIntegral f a I ↔ Tendsto F atTop (𝓝 (I + F a)) := by
  have he : (fun t => ∫ x in a..t, f x) =ᶠ[atTop] (fun t => F t - F a) := by
    filter_upwards [eventually_ge_atTop a] with t ht
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (fun x hx => (hd x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun x hx => (hd x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
      (Tail.compact hf le_rfl ht)
  constructor
  · intro h
    simpa only [sub_add_cancel] using (h.2.congr' he).add_const (F a)
  · intro h
    have hh := h.sub_const (F a)
    rw [add_sub_cancel_right] at hh
    exact ⟨hf, hh.congr' he.symm⟩

abbrev InfiniteIntervalFundamentalTheorem := @exercise_8_5_13_ftc

lemma Tail.ofPrimitive (hf : ContinuousOn f (Ici a))
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt F (f x) (Ici a) x)
    (hL : Tendsto F atTop (𝓝 L)) :
    HasCauchyTailIntegral f a (L - F a) := by
  rw [exercise_8_5_13_ftc hf hd, sub_add_cancel]
  exact hL

theorem exercise_8_5_13_zero (hi : HasCauchyTailIntegral f a 0)
    (hp : ∀ x ∈ Ici a, 0 ≤ f x) : ∀ x ∈ Ici a, f x = 0 := by
  intro x hx
  refine le_antisymm (le_of_not_gt ?_) (hp x hx)
  intro h
  exact (lt_irrefl (0 : ℝ)) (Tail.pos hi (fun t ht => hp t (Ioi_subset_Ici_self ht)) hx h)

abbrev NonnegativeZeroTailVanishes := @exercise_8_5_13_zero

theorem exercise_8_5_13_test (hf : ContinuousOn f (Ici a))
    (h : ∀ g : ℝ → ℝ, ContinuousOn g (Ici a) →
      HasCauchyTailIntegral (fun x => f x * g x) a 0) :
    ∀ x ∈ Ici a, f x = 0 := by
  intro x hx
  have he := exercise_8_5_13_zero (h f hf) (fun _ _ => mul_self_nonneg _) x hx
  exact mul_self_eq_zero.mp he

abbrev OrthogonalityToEveryContinuousTailTest := @exercise_8_5_13_test

theorem exercise_8_5_13_weighted_bounds (hf : ContinuousOn f (Ici a))
    (hg : HasCauchyTailIntegral g a J) (hp : ∀ x ∈ Ici a, 0 ≤ g x)
    {m M : ℝ} (h : ∀ x ∈ Ici a, m ≤ f x ∧ f x ≤ M) :
    ∃ I, HasCauchyTailIntegral (fun x => f x * g x) a I ∧ m * J ≤ I ∧ I ≤ M * J := by
  obtain ⟨I, hi⟩ := (p530_l32_comparison (hf.mul hg.1)
    ⟨_, Tail.scale hg (max |m| |M|)⟩ (by
      intro x hx
      rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hp x hx)]
      refine mul_le_mul_of_nonneg_right ?_ (hp x hx)
      exact abs_le.mpr ⟨(neg_le.mp ((neg_le_abs m).trans (le_max_left _ _))).trans (h x hx).1,
        (h x hx).2.trans ((le_abs_self M).trans (le_max_right _ _))⟩)).1
  exact ⟨I, hi, exercise_8_5_13_mono (Tail.scale hg m) hi
    (fun x hx => mul_le_mul_of_nonneg_right (h x hx).1 (hp x hx)),
    exercise_8_5_13_mono hi (Tail.scale hg M)
      (fun x hx => mul_le_mul_of_nonneg_right (h x hx).2 (hp x hx))⟩

abbrev InfiniteWeightedIntegralBounds := @exercise_8_5_13_weighted_bounds

theorem exercise_8_5_13_weighted_mean (hf : ContinuousOn f (Ici a))
    (hg : HasCauchyTailIntegral g a J) (hp : ∀ x ∈ Ici a, 0 ≤ g x)
    (hi : HasCauchyTailIntegral (fun x => f x * g x) a I) :
    ∃ ξ ∈ Ioi a, I = f ξ * J := by
  by_cases hz : ∀ x ∈ Ioi a, g x = 0
  · have zero (u : ℝ → ℝ) (h : ∀ x ∈ Ioi a, u x = 0) {K : ℝ}
        (hk : HasCauchyTailIntegral u a K) : K = 0 := by
      refine tendsto_nhds_unique hk.2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop a] with t ht
      rw [intervalIntegral.integral_congr_Ioo_of_le (f := u) (g := fun _ => (0 : ℝ))
        ht (fun x hx => h x hx.1)]
      simp
    obtain ⟨ξ, hξ⟩ := exists_gt a
    have hI := zero (fun y => f y * g y) (fun y hy => by rw [hz y hy, mul_zero]) hi
    exact ⟨ξ, hξ, by rw [zero g hz hg, mul_zero, hI]⟩
  push Not at hz
  obtain ⟨x, hx, hx'⟩ := hz
  have hax : a ≤ x := Ioi_subset_Ici_self hx
  have hpos := (hp x hax).lt_of_ne (Ne.symm hx')
  have hpn (y : ℝ) (hy : y ∈ Ioi a) : 0 ≤ g y := hp y (Ioi_subset_Ici_self hy)
  have hj := Tail.pos hg hpn hax hpos
  let r := I / J
  have hr : r * J = I := div_mul_cancel₀ _ hj.ne'
  suffices r ∈ f '' Ioi a by
    obtain ⟨ξ, hξ, he⟩ := this
    exact ⟨ξ, hξ, by rw [he, hr]⟩
  by_contra hn
  have cross {y z : ℝ} (hy : y ∈ Ioi a) (hz : z ∈ Ioi a) (h₁ : f y ≤ r) (h₂ : r ≤ f z) :
      False := hn (isPreconnected_Ioi.intermediate_value hy hz
        (hf.mono Ioi_subset_Ici_self) ⟨h₁, h₂⟩)
  rcases le_total (f x) r with h | h
  · have hs (y : ℝ) (hy : y ∈ Ioi a) : f y < r := lt_of_not_ge (cross hx hy h)
    have hh := Tail.pos (Tail.sub (Tail.scale hg r) hi)
      (fun y hy => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hs y hy).le (hpn y hy)))
      hax (sub_pos.mpr (mul_lt_mul_of_pos_right (hs x hx) hpos))
    rw [hr, sub_self] at hh
    exact lt_irrefl _ hh
  · have hs (y : ℝ) (hy : y ∈ Ioi a) : r < f y :=
      lt_of_not_ge (fun he => cross hy hx he h)
    have hh := Tail.pos (Tail.sub hi (Tail.scale hg r))
      (fun y hy => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hs y hy).le (hpn y hy)))
      hax (sub_pos.mpr (mul_lt_mul_of_pos_right (hs x hx) hpos))
    rw [hr, sub_self] at hh
    exact lt_irrefl _ hh

abbrev InfiniteWeightedMeanValue := @exercise_8_5_13_weighted_mean

theorem exercise_8_5_13_parts (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt F (f x) (Ici a) x)
    (he : ∀ x ∈ Ici a, HasDerivWithinAt G (g x) (Ici a) x)
    (hb : Tendsto (fun t => F t * G t) atTop (𝓝 L))
    (hi : HasCauchyTailIntegral (fun x => f x * G x) a I) :
    HasCauchyTailIntegral (fun x => F x * g x) a (L - F a * G a - I) := by
  have hF : ContinuousOn F (Ici a) := fun x hx => (hd x hx).continuousWithinAt
  have hG : ContinuousOn G (Ici a) := fun x hx => (he x hx).continuousWithinAt
  have h := Tail.ofPrimitive (F := fun x => F x * G x) ((hf.mul hG).add (hF.mul hg))
    (fun x hx => (hd x hx).fun_mul (he x hx)) hb
  exact Tail.congr (Tail.sub h hi) (fun x _ => (add_sub_cancel_left _ _).symm)

abbrev InfiniteIntervalIntegrationByParts := @exercise_8_5_13_parts

theorem exercise_8_5_13_substitution (hf : HasCauchyTailIntegral f (G a) I)
    (hg : ContinuousOn g (Ici a)) (hd : ∀ x ∈ Ici a, HasDerivWithinAt G (g x) (Ici a) x)
    (hm : MapsTo G (Ici a) (Ici (G a))) (ht : Tendsto G atTop atTop) :
    HasCauchyTailIntegral (fun x => f (G x) * g x) a I := by
  have hc : ContinuousOn G (Ici a) := fun x hx => (hd x hx).continuousWithinAt
  have h := Tail.ofPrimitive (F := fun t => ∫ x in G a..G t, f x) ((hf.1.comp hc hm).mul hg)
    (fun x hx => (exercise_8_5_13_primitive hf.1 (hm hx)).comp x (hd x hx) hm)
    (hf.2.comp ht)
  simpa only [Pi.mul_def, Function.comp_def, intervalIntegral.integral_same, sub_zero] using h

abbrev InfiniteIntervalSubstitution := @exercise_8_5_13_substitution

theorem exercise_8_5_13_double_substitution {H h : ℝ → ℝ}
    (hf : HasCauchyTailIntegral f (G (H a)) I)
    (hg : ContinuousOn g (Ici (H a)))
    (hd : ∀ x ∈ Ici (H a), HasDerivWithinAt G (g x) (Ici (H a)) x)
    (hm : MapsTo G (Ici (H a)) (Ici (G (H a)))) (ht : Tendsto G atTop atTop)
    (hh : ContinuousOn h (Ici a)) (he : ∀ x ∈ Ici a, HasDerivWithinAt H (h x) (Ici a) x)
    (hn : MapsTo H (Ici a) (Ici (H a))) (hu : Tendsto H atTop atTop) :
    HasCauchyTailIntegral (fun x => f (G (H x)) * g (H x) * h x) a I :=
  exercise_8_5_13_substitution (exercise_8_5_13_substitution hf hg hd hm ht) hh he hn hu

abbrev InfiniteIntervalRepeatedSubstitution := @exercise_8_5_13_double_substitution

theorem exercise_8_5_13_schwarz (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (hi : HasCauchyTailIntegral (fun x => f x ^ 2) a I)
    (hj : HasCauchyTailIntegral (fun x => g x ^ 2) a J) :
    ∃ K, HasCauchyTailIntegral (fun x => f x * g x) a K ∧ K ^ 2 ≤ I * J := by
  obtain ⟨K, hk⟩ := (p530_l32_comparison (hf.mul hg) ⟨_, Tail.add hi hj⟩ (by
    intro x _
    rw [Pi.mul_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x + g x)])).1
  refine ⟨K, hk, ?_⟩
  have h (t : ℝ) : 0 ≤ I * (t * t) + 2 * K * t + J := by
    have hh := Tail.nonneg (Tail.add (exercise_8_5_13_linear hi hk (t * t) (2 * t)) hj)
      (fun x _ => by simp only [Pi.mul_apply]; nlinarith only [sq_nonneg (t * f x + g x)])
    nlinarith only [hh]
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith only [hd]

abbrev InfiniteIntervalCauchySchwarz := @exercise_8_5_13_schwarz

end
end Bruckner.ElementaryRealAnalysis.Chapter08
