import Bruckner.ElementaryRealAnalysis.Chapter07.InversePower
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! §7.3.3. Principal branches and the geometry of the inverse, Notes 175–176. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Real Topology

theorem note_175 :
    ¬ Function.Injective Real.sin ∧
      InvOn Real.arcsin Real.sin (Icc (-(π / 2)) (π / 2)) (Icc (-1) 1) ∧
      BijOn Real.sin (Icc (-(π / 2)) (π / 2)) (Icc (-1) 1) ∧
      BijOn Real.arcsin (Icc (-1) 1) (Icc (-(π / 2)) (π / 2)) := by
  have hi : InvOn Real.arcsin Real.sin (Icc (-(π / 2)) (π / 2)) (Icc (-1) 1) :=
    ⟨fun _ ht => Real.arcsin_sin' ht, fun _ hx => Real.sin_arcsin' hx⟩
  have hm : MapsTo Real.arcsin (Icc (-1) 1) (Icc (-(π / 2)) (π / 2)) :=
    fun x _ => Real.arcsin_mem_Icc x
  exact ⟨fun h => Real.pi_pos.ne (h (Real.sin_zero.trans Real.sin_pi.symm)), hi,
    hi.bijOn (Real.mapsTo_sin _) hm, hi.symm.bijOn hm (Real.mapsTo_sin _)⟩

abbrev SineNeedsItsPrincipalBranch := note_175

theorem note_175_slope {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    deriv Real.arcsin (Real.sin t) * Real.cos t = 1 ∧
      HasDerivAt Real.arcsin (1 / Real.cos t) (Real.sin t) ∧
      HasDerivAt Real.arcsin (1 / √(1 - Real.sin t ^ 2)) (Real.sin t) := by
  have hπ := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  have hl := Real.strictMonoOn_sin (left_mem_Icc.mpr hπ.le) ht' ht.1
  have hr := Real.strictMonoOn_sin ht' (right_mem_Icc.mpr hπ.le) ht.2
  rw [Real.sin_neg, Real.sin_pi_div_two] at hl
  rw [Real.sin_pi_div_two] at hr
  obtain ⟨_, hi, hs, ha⟩ := note_175
  have hf : HasDerivWithinAt Real.sin (Real.cos t) (Icc (-(π / 2)) (π / 2))
      (Real.arcsin (Real.sin t)) := by
    rw [hi.1 ht']
    exact (Real.hasDerivAt_sin t).hasDerivWithinAt
  have hg := p438_l54_corrected (hs.mapsTo ht') ha.mapsTo hi.2
    Real.continuousAt_arcsin.continuousWithinAt hf (Real.cos_pos_of_mem_Ioo ht).ne'
  have hd := hg.hasDerivAt (Icc_mem_nhds hl hr)
  have he := p439_l08 ht' (uniqueDiffOn_Icc hπ t ht') hs.mapsTo hi.1
    (Real.hasDerivAt_sin t).hasDerivWithinAt hg
  refine ⟨by rw [hd.deriv]; exact he.1, hd, ?_⟩
  rw [← Real.cos_eq_sqrt_one_sub_sin_sq ht.1.le ht.2.le]
  exact hd

abbrev PrincipalSineChainRuleAndCosineSign := @note_175_slope

theorem exercise_7_3_17 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.arcsin (1 / √(1 - x ^ 2)) x := by
  have ht : Real.arcsin x ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr hx.1, Real.arcsin_lt_pi_div_two.mpr hx.2⟩
  simpa only [Real.sin_arcsin hx.1.le hx.2.le] using (note_175_slope ht).2.2

abbrev ArcsineDerivativeOnOpenUnitInterval := @exercise_7_3_17

/-- At either endpoint the punctured domain supplies only the inward side. -/
theorem exercise_7_3_17_endpoints {x : ℝ} (hx : x = -1 ∨ x = 1) :
    ¬ DifferentiableWithinAt ℝ Real.arcsin (Icc (-1) 1) x ∧
      Tendsto (fun z => (Real.arcsin z - Real.arcsin x) / (z - x))
        (𝓝[Icc (-1) 1 \ {x}] x) atTop := by
  have hm : x ∈ Icc (-1 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
  have hc : Real.cos (Real.arcsin x) = 0 := by
    rw [Real.cos_arcsin]
    rcases hx with rfl | rfl <;> norm_num
  have hd := (Real.hasDerivAt_sin _).congr_deriv hc
  obtain ⟨_, hi, _, ha⟩ := note_175
  have hv := exercise_7_3_19_vertical hm (uniqueDiffOn_Icc (by norm_num) x hm)
    ha.mapsTo hi.2 Real.continuousAt_arcsin.continuousWithinAt hd.hasDerivWithinAt
  exact ⟨hv.1, hv.2.1 Real.strictMonoOn_arcsin⟩

abbrev ArcsineHasInfiniteInwardSlopes := @exercise_7_3_17_endpoints

theorem exercise_7_3_18 (x : ℝ) :
    InvOn Real.arctan Real.tan (Ioo (-(π / 2)) (π / 2)) univ ∧
      Real.arctan x ∈ Ioo (-(π / 2)) (π / 2) ∧
      HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by
  have hc := (Real.cos_arctan_pos x).ne'
  have hd := HasDerivAt.of_local_left_inverse Real.continuous_arctan.continuousAt
    (Real.hasDerivAt_tan hc) (one_div_ne_zero (pow_ne_zero 2 hc))
    (Eventually.of_forall Real.tan_arctan)
  refine ⟨⟨fun _ ht => Real.arctan_tan ht.1 ht.2, fun y _ => Real.tan_arctan y⟩,
    Real.arctan_mem_Ioo x, ?_⟩
  simpa only [one_div, inv_inv, Real.cos_sq_arctan] using hd

abbrev ArctangentByInvertingSecantSquared := exercise_7_3_18

variable {I J : Set ℝ} {f g : ℝ → ℝ} {x d : ℝ}

/-- Swapping coordinates fixes precisely the diagonal, and exchanges the two graphs. -/
theorem note_176 (hf : MapsTo f I J) (hg : MapsTo g J I) (hi : InvOn g f I J) :
    (∀ p : ℝ × ℝ, p.swap = p ↔ p.1 = p.2) ∧
      Prod.swap '' ((fun t => (t, f t)) '' I) = (fun z => (z, g z)) '' J ∧
      (∀ y : ℝ, Prod.swap '' {p : ℝ × ℝ | p.2 = y} = {p : ℝ × ℝ | p.1 = y}) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    constructor
    · exact fun h => congrArg Prod.snd h
    · change a = b → (b, a) = (a, b)
      rintro rfl
      rfl
  · ext p
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨f t, hf ht, Prod.ext rfl (hi.1 ht)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨g z, hg hz, rfl⟩, Prod.ext (hi.2 hz) rfl⟩
  · intro y
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨p.swap, hp, Prod.swap_swap p⟩

abbrev DiagonalReflectionExchangesGraphsAndTurnsHorizontalVertical := @note_176

theorem exercise_7_3_19 (hx : x ∈ I) (hf : MapsTo f I J) (hg : MapsTo g J I)
    (hi : InvOn g f I J) (hc : ContinuousWithinAt g J (f x))
    (hs : HasDerivWithinAt f d I x) (hd : d ≠ 0) :
    HasDerivWithinAt g (1 / d) J (f x) ∧
      ∀ u v : ℝ, v - f x = d * (u - x) ↔ u - g (f x) = (1 / d) * (v - f x) := by
  have ht : HasDerivWithinAt f d I (g (f x)) := by rwa [hi.1 hx]
  refine ⟨p438_l54_corrected (hf hx) hg hi.2 hc ht hd, ?_⟩
  intro u v
  rw [hi.1 hx, one_div, ← div_eq_inv_mul, eq_div_iff hd, mul_comm, eq_comm]

abbrev ReflectedTangentHasReciprocalSlope := @exercise_7_3_19

end Bruckner.ElementaryRealAnalysis.Chapter07
